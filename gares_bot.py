"""
Gares — bot Telegram SNCF.

    gare (nom ou 📍 position) → tableau des départs (ou des arrivées) → train → 🔔 suivi

L'unité du produit est un TRAIN. L'alerte est la seule chose qu'une application
ne fait pas : venir à toi. Tout le reste est du chemin vers elle.

API SNCF (instance Navitia) :
    /places                           gares par nom
    /coord/{lon;lat}/places_nearby    gares autour d'une position
    /stop_areas/{id}/departures       tableau des départs, et état d'un train précis
    /stop_areas/{id}/arrivals         la même chose, côté arrivées
    /journeys                         trains directs entre deux gares

L'API ne donne pas la voie : elle vient du panneau public de Gares & Connexions,
sans clé mais non documenté. S'il tombe, le reste du suivi continue.
"""

import json
import logging
import os
import re
import uuid
from base64 import urlsafe_b64decode, urlsafe_b64encode
from collections import defaultdict, deque
from datetime import date, datetime, time, timedelta
from html import escape
from pathlib import Path
from time import monotonic
from zoneinfo import ZoneInfo

import httpx
from telegram import (
    BotCommand, BotCommandScopeChat, ForceReply, InlineKeyboardButton, InlineKeyboardMarkup,
    KeyboardButton, ReplyKeyboardMarkup, Update, User,
)
from telegram.constants import ChatType, KeyboardButtonStyle, ParseMode
from telegram.error import BadRequest, TelegramError
from telegram.ext import (
    Application, ApplicationHandlerStop, CallbackQueryHandler, CommandHandler,
    ContextTypes, Defaults, JobQueue, MessageHandler, TypeHandler, filters,
)

# ── Réglages ──────────────────────────────────────────────────────────────────

TZ          = ZoneInfo(os.getenv("TZ") or "Europe/Paris")
STATE_FILE  = Path(os.getenv("STATE_FILE", "/app/data/state.json"))
ALLOWED_IDS = {int(u) for u in os.getenv("ALLOWED_USER_IDS", "").replace(",", " ").split()}
ADMIN_ID    = int(os.getenv("ADMIN_ID") or 0)       # prévenu des nouveaux venus ; 0 = personne

PAGE          = 6           # départs par tableau
RECENTS       = 3           # gares récentes proposées
FAVORITES_MAX = 10          # au-delà, la plus ancienne cède la place
RATE_LIMIT    = 25          # actions par minute et par personne
MORNING       = time(5)     # début du tableau pour un autre jour

MAX_WATCHES = 5                         # trains suivis en même temps par personne
ALERT_MIN   = 3                         # retard, en minutes, à partir duquel on alerte
WATCH_FROM  = timedelta(minutes=90)     # avant le passage du train : première vérification
WATCH_EVERY = 3                         # minutes entre deux vérifications
WATCH_CLOSE = timedelta(minutes=30)     # avant le passage : on vérifie chaque minute, et on lit la voie
WATCH_UNTIL = timedelta(minutes=20)     # après le passage prévu : abandon si rien n'a pu le confirmer

# Les gares d'Île-de-France regroupent aussi les transports urbains : sans ce
# filtre, le métro remplit le tableau et masque les trains.
URBAN = ["physical_mode:Metro", "physical_mode:Bus", "physical_mode:Tramway"]
RAIL  = ["physical_mode:LongDistanceTrain", "physical_mode:LocalTrain",
         "physical_mode:RapidTransit", "physical_mode:Train"]

Context = ContextTypes.DEFAULT_TYPE

logging.basicConfig(format="%(asctime)s - %(levelname)s - %(message)s", level=logging.INFO)
logging.getLogger("httpx").setLevel(logging.WARNING)            # ses URL portent le token Telegram
logging.getLogger("apscheduler").setLevel(logging.WARNING)      # deux lignes par vérification
logger = logging.getLogger("gares")


# ── État ──────────────────────────────────────────────────────────────────────
# {"<utilisateur>": {"favorites": [{id, name}], "recents": [{id, name}], "watches": {ref: {…}},
#                    "who": "Prénom (@pseudo)", "seen": "2026-12-25", "days": 3}}

STATE: dict[str, dict] = json.loads(STATE_FILE.read_text()) if STATE_FILE.exists() else {}
NAMES: dict[str, str] = {s["id"]: s["name"] for me in STATE.values()
                         for key in ("favorites", "recents") for s in me.get(key, [])}


def profile(uid: int) -> dict:
    me = STATE.setdefault(str(uid), {})
    for key, empty in (("favorites", []), ("recents", []), ("watches", {})):
        me.setdefault(key, empty)
    return me


def save():
    """Remplacement atomique du fichier.

    Un bot qui promet « je te préviens » ne doit pas perdre sa promesse en
    silence : une écriture impossible lève une erreur, qu'on_error annonce.
    """
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(STATE, indent=2, ensure_ascii=False))
    tmp.replace(STATE_FILE)


# ── Temps et identifiants ─────────────────────────────────────────────────────

def now() -> datetime:
    """Heure locale sans fuseau, comme les horaires de l'API."""
    return datetime.now(TZ).replace(tzinfo=None)


def stamp(dt: datetime) -> str:
    return f"{dt:%y%m%d%H%M}"


def unstamp(text: str) -> datetime:
    return datetime.strptime(text, "%y%m%d%H%M")


def day_label(d: date) -> str:
    days = (d - now().date()).days
    if days in (0, 1):
        return ("aujourd'hui", "demain")[days]
    return f"{('lun.', 'mar.', 'mer.', 'jeu.', 'ven.', 'sam.', 'dim.')[d.weekday()]} {d:%d/%m}"


def pack(sid: str) -> str:
    """Raccourcit un identifiant de gare : Telegram limite un bouton à 64 octets.

    « stop_area:SNC:FR::LMU:<uuid>: » (59 octets) → « LMU~<uuid en base64> » (26).
    """
    short = sid.removeprefix("stop_area:")
    if m := re.fullmatch(r"SNC:FR::(\w+):([0-9a-f-]{36}):", short):
        return f"{m[1]}~{urlsafe_b64encode(uuid.UUID(m[2]).bytes).decode().rstrip('=')}"
    return short


def is_arrival(ref: str) -> bool:
    """« -LMU~… » : la même gare, côté arrivées. Vaut pour un tableau comme pour un train."""
    return ref.rpartition("|")[2].startswith("-")


def unpack(short: str) -> str:
    short = short.removeprefix("-")
    kind, packed, code = short.partition("~")
    if packed:
        short = f"SNC:FR::{kind}:{uuid.UUID(bytes=urlsafe_b64decode(code + '=='))}:"
    return f"stop_area:{short}"


def train_ref(code: str, train: dict) -> str:
    """Ce qui désigne un train partout : heure théorique, numéro, gare."""
    return f"{stamp(train['sched'])}|{train['num']}|{code}"


def page_data(target: str, start: datetime, before: bool = False) -> str:
    """Bouton vers un tableau, ou vers la page qui le précède.

    `target` est une gare (« code ») ou un trajet (« code|code »). Un trajet
    remplit les 64 octets autorisés, d'où l'absence de séparateurs.
    """
    if "|" in target:
        return f"{'q' if before else 'r'}{stamp(start)}{target}"
    return f"{'p' if before else 'b'}|{stamp(start)}|{target}"


# ── API SNCF ──────────────────────────────────────────────────────────────────

sncf = httpx.AsyncClient(
    base_url="https://api.sncf.com/v1/coverage/sncf",
    headers={"Authorization": os.environ["SNCF_TOKEN"]},    # en en-tête, jamais dans l'URL
    timeout=10,                                             # un bouton attend souvent la réponse
)
panel = httpx.AsyncClient(base_url="https://www.garesetconnexions.sncf", timeout=5)


async def api(path: str, params: dict) -> dict:
    r = await sncf.get(path, params={"disable_geojson": "true", **params})
    r.raise_for_status()
    return r.json()


def remember(area: dict) -> str:
    """Retient le nom d'une gare et renvoie son identifiant.

    « Rennes (Rennes) » → « Rennes », mais « Gare de Lyon (Paris) » reste entier.
    """
    label = area["label"]
    name, _, city = label.removesuffix(")").rpartition(" (")
    redundant = name and (city.lower() in name.lower() or name.lower() in city.lower())
    NAMES[area["id"]] = name if redundant else label
    return area["id"]


async def search(query: str) -> list[str]:
    data = await api("/places", {"q": query, "type[]": "stop_area"})
    areas = [p["stop_area"] for p in data.get("places", [])]
    # Une station desservie par le seul métro (« Rennes », à Paris) n'est pas une gare.
    return [remember(a) for a in areas
            if {m["id"] for m in a.get("physical_modes", [])}.difference(URBAN)][:5]


async def nearby(lat: float, lon: float) -> list[tuple[str, int]]:
    """Gares à moins de 20 km. La position est arrondie à une centaine de mètres."""
    data = await api(f"/coord/{lon:.3f};{lat:.3f}/places_nearby", {
        "type[]": "stop_area", "distance": 20_000, "count": 5,
        "filter": " or ".join(f"physical_mode.id={mode}" for mode in RAIL),
    })
    return [(remember(p["stop_area"]), int(p["distance"])) for p in data.get("places_nearby", [])]


async def board(code: str, start: datetime, count: int = PAGE,
                freshness: str = "realtime", span: timedelta = timedelta(days=1)) -> list[dict]:
    """Départs d'une gare, ou ses arrivées selon `code`."""
    side = "arrival" if is_arrival(code) else "departure"
    data = await api(f"/stop_areas/{unpack(code)}/{side}s", {
        "from_datetime": f"{start:%Y%m%dT%H%M%S}", "count": count,
        "duration": int(span.total_seconds()), "data_freshness": freshness, "forbidden_uris[]": URBAN,
    })
    disruptions = {d["id"]: d for d in data.get("disruptions", [])}
    for area in data.get("origins", []):
        remember(area)
    trains = [read_train(d, disruptions, side) for d in data.get(f"{side}s", [])]
    return sorted(trains, key=lambda t: t["real"])


async def direct_trains(origin: str, dest: str, start: datetime, count: int) -> list[dict]:
    """Trains sans correspondance, avec en plus leur heure (`arr`) et leur gare d'arrivée (`to`)."""
    data = await api("/journeys", {
        "from": origin, "to": dest, "datetime": f"{start:%Y%m%dT%H%M%S}", "count": count,
        "max_nb_transfers": 0, "data_freshness": "realtime", "forbidden_uris[]": URBAN,
    })
    disruptions = {d["id"]: d for d in data.get("disruptions", [])}
    trains = []
    for journey in data.get("journeys", []):
        rides = [s for s in journey["sections"] if s["type"] == "public_transport"]
        # L'API propose parfois de marcher jusqu'à une gare voisine : ce n'est plus la question.
        if len(rides) != 1 or rides[0]["from"]["stop_point"]["stop_area"]["id"] != origin:
            continue
        ride = rides[0]
        train = read_train({**ride, "stop_date_time": ride["stop_date_times"][0],
                            "stop_point": ride["from"]["stop_point"]}, disruptions)
        train["arr"] = datetime.strptime(ride["arrival_date_time"], "%Y%m%dT%H%M%S")
        train["to"] = remember(ride["to"]["stop_point"]["stop_area"])
        trains.append(train)
    return sorted(trains, key=lambda t: t["real"])


async def page_before(target: str, start: datetime) -> datetime | None:
    """Début de la page qui précède `start`, sans remonter avant maintenant.

    L'API ne sait lire que vers l'avant : on élargit jusqu'à remplir une page.
    """
    codes, found = target.split("|"), []
    for hours in (1, 4, 24):
        since = max(start - timedelta(hours=hours), now())
        if since >= start:
            break
        trains = (await direct_trains(*map(unpack, codes), since, 40) if len(codes) == 2
                  else await board(target, since, 300, span=start - since))
        found = [t["real"] for t in trains if t["real"] < start]
        if len(found) >= PAGE:
            break
    # Ne pas couper une minute en deux : le tableau repart toujours d'une minute entière.
    whole = [t for i, t in enumerate(found)
             if i >= len(found) - PAGE and (i == 0 or stamp(found[i - 1]) != stamp(t))]
    return (whole or found[-1:] or [None])[0]


def read_train(passage: dict, disruptions: dict, side: str = "departure") -> dict:
    """Un train à une gare. `side` choisit l'heure lue : « departure » ou « arrival »."""
    info, times, stop = (passage[k] for k in
                         ("display_informations", "stop_date_time", "stop_point"))
    real = datetime.strptime(times[f"{side}_date_time"], "%Y%m%dT%H%M%S")
    # Un train ajouté le jour même n'a pas d'horaire théorique.
    sched = datetime.strptime(times.get(f"base_{side}_date_time")
                              or times[f"{side}_date_time"], "%Y%m%dT%H%M%S")
    cancelled = False

    # À l'horaire théorique, retards et suppressions ne sont que dans les perturbations.
    for d in (disruptions[link["id"]] for link in info.get("links", []) if link["id"] in disruptions):
        cancelled |= d["severity"]["effect"] == "NO_SERVICE"
        for s in (s for o in d["impacted_objects"] for s in o.get("impacted_stops", [])):
            if s["stop_point"]["id"] != stop["id"]:
                continue
            cancelled |= s.get(f"{side}_status") == "deleted"
            base, amended = s.get(f"base_{side}_time"), s.get(f"amended_{side}_time")
            if real == sched and base and amended:
                gap = datetime.strptime(amended, "%H%M%S") - datetime.strptime(base, "%H%M%S")
                # Passage de minuit : 23:55 → 00:10 fait +15 min, pas −23 h 45.
                real += (gap + timedelta(hours=12)) % timedelta(days=1) - timedelta(hours=12)

    # L'autre bout du trajet : la destination, ou la provenance d'un train à l'arrivée.
    end = info.get("direction", "").split(" (")[0]
    if side == "arrival":
        end = next((NAMES.get(link["id"], "?") for link in info.get("links", [])
                    if link.get("rel") == "origins"), "?")
    num = info.get("trip_short_name", "")
    return {
        "num": num,
        "label": f"{info.get('commercial_mode') or 'Train'} {num}".strip(),
        "dir": end,
        "station": NAMES[remember(stop["stop_area"])],
        "uic": next((c["value"] for c in stop.get("codes", []) if c["type"] == "UIC"), None),
        "sched": sched, "real": real, "cancelled": cancelled, "track": "",
    }


async def find_train(ref: str) -> tuple[dict | None, dict | None]:
    """Un train précis, et le suivant dans la même direction.

    L'horaire théorique est lu à la minute du départ : même très en retard, même
    dans une grande gare, le train est dans les premières lignes. Un train ajouté
    le jour même n'existe qu'en temps réel, d'où le second essai.

    Peu avant son passage, le train est complété par le panneau de sa gare, sauf
    s'il n'a pas de code UIC : RER et Transilien des grandes gares parisiennes.
    """
    when, num, code = ref.split("|")
    planned = unstamp(when)
    for freshness in ("base_schedule", "realtime"):
        trains = await board(code, planned, 20, freshness)
        for t in trains:
            # Le même numéro repasse le lendemain.
            if t["num"] == num and t["sched"] < planned + timedelta(hours=12):
                if t["uic"] and not t["cancelled"] and now() > t["real"] - WATCH_CLOSE:
                    await read_panel(ref, t)
                return t, next((n for n in trains if n["dir"] == t["dir"]
                                and n["real"] > t["real"] and not n["cancelled"]), None)
    return None, None


LINES: dict[str, tuple] = {}        # dernière ligne lue au panneau pour chaque train


async def read_panel(ref: str, train: dict):
    """Ajoute à un train ce qu'affiche sa gare : la voie, parfois un retard que l'API ignore encore.

    Le panneau efface un train juste avant son passage : sa dernière ligne reste valable.
    La voie est un plus : une panne ici ne doit pas bloquer les autres alertes.
    """
    try:
        side = "Arrivals" if is_arrival(ref) else "Departures"
        r = await panel.get(f"/schedule-table/{side}/00{train['uic']}")
        r.raise_for_status()
        for line in r.json():
            sched, real = (datetime.fromisoformat(line[key]).astimezone(TZ).replace(tzinfo=None)
                           for key in ("scheduledTime", "actualTime"))
            # Une ligne réunit parfois deux rames (« 155926-155927 ») ; le même numéro repasse le lendemain.
            if (line["trainMode"] == "TRAIN" and {*train["num"].split("-")} & {*line["trainNumber"].split("-")}
                    and abs(sched - train["sched"]) < timedelta(hours=12)):
                LINES[ref] = (line["platform"]["track"] or "", real,
                              line["informationStatus"]["trainStatus"] == "SUPPRESSION_TOTALE")
                break
    except Exception as e:                      # source non documentée : elle peut changer sans prévenir
        logger.warning("Panneau de gare illisible : %s", type(e).__name__)
    if ref in LINES:
        track, real, cancelled = LINES[ref]
        train.update(track=track, real=max(real, train["real"]), cancelled=cancelled)


def status(train: dict | None, planned: datetime) -> str:
    if not train:
        return "absent du tableau"
    if train["cancelled"]:
        return "supprimé"
    late = (train["real"] - planned) // timedelta(minutes=1)
    return f"+{late} min" if late >= ALERT_MIN else "à l'heure"


# ── Affichage ─────────────────────────────────────────────────────────────────

ICONS = {"à l'heure": "🟢", "supprimé": "❌", "absent du tableau": "❓"}    # sinon, un retard : ⚠️

LOCATION_KEYBOARD = ReplyKeyboardMarkup(
    [[KeyboardButton("📍 Gares autour de moi", request_location=True)]],
    resize_keyboard=True, is_persistent=True, input_field_placeholder="Nom d'une gare…",
)


def button(text: str, *data: str, style: str | None = None) -> InlineKeyboardButton:
    return InlineKeyboardButton(text, callback_data="|".join(data), style=style)


HOME = [button("🏠 Accueil", "h")]


def live(dt: datetime, text: str) -> str:
    """Durée relative que Telegram tient à jour (« dans 12 minutes »).

    `text` ne s'affiche que dans les applications trop anciennes pour la calculer.
    """
    return f'<tg-time unix="{dt.replace(tzinfo=TZ).timestamp():.0f}" format="r">{text}</tg-time>'


def countdown(dt: datetime) -> str:
    """« · dans 12 min » à moins d'une heure du départ, rien au-delà."""
    minutes = round((dt - now()) / timedelta(minutes=1))
    if abs(minutes) > 60:
        return ""
    return " · " + live(dt, f"dans {minutes} min" if minutes >= 0 else f"il y a {-minutes} min")


def stations_keyboard(stations: list[tuple[str, str]]) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([*([button(text[:60], "b", stamp(now()), pack(sid))]
                                   for sid, text in stations), HOME])


def day_keyboard(target: str) -> InlineKeyboardMarkup:
    today = now().date()
    days = [button(day_label(d).capitalize(), page_data(target, datetime.combine(d, MORNING)))
            for d in (today + timedelta(days=n) for n in range(7))]
    return InlineKeyboardMarkup([days[:2], days[2:5], [*days[5:], button("Autre date…", "a", target)], HOME])


def departure_time(t: dict, start: datetime) -> str:
    text = f"<b>{t['real']:%H:%M}</b>"
    if late := max((t["real"] - t["sched"]) // timedelta(minutes=1), 0):
        text += f" ⚠️ +{late} min <s>{t['sched']:%H:%M}</s>"
    if t["real"].date() != start.date():
        text += f" · {day_label(t['real'].date())}"
    return text


def navigation(target: str, start: datetime, trains: list[dict]) -> list[InlineKeyboardButton]:
    nav = [button("🔄 Actualiser", page_data(target, start))]
    if start > now():
        nav.insert(0, button("▴ Plus tôt", page_data(target, start, before=True)))
    if trains:
        first, last = trains[0]["real"], trains[-1]["real"]
        # On repart de la dernière minute affichée : deux trains peuvent la partager.
        nav.append(button("▾ Plus tard", page_data(
            target, last if stamp(last) > stamp(first) else last + timedelta(minutes=1))))
    return nav


def updated() -> str:
    return (f"<i>Mis à jour {live(now(), f'à {now():%H:%M}')}</i>\n"
            "💡 Touche un train pour le suivre.")


def trip(station: str, end: str, arrival: bool) -> str:
    """« gare → destination », ou « provenance → gare » à l'arrivée."""
    if arrival:
        return f"{escape(end)} → <b>{escape(station)}</b>"
    return f"{escape(station)} → <b>{escape(end)}</b>"


def board_view(code: str, start: datetime, trains: list[dict],
               favorite: bool) -> tuple[str, InlineKeyboardMarkup]:
    sid, arrival = unpack(code), is_arrival(code)
    blocks = [f"🚉 <b>{escape(NAMES.get(sid, 'Gare'))}</b> · "
              f"{'arrivées' if arrival else 'départs'} {day_label(start.date())}"]
    blocks += [f"{departure_time(t, start)}{countdown(t['real'])}\n"
               f"{'de ' if arrival else ''}<b>{escape(t['dir'])}</b> · <i>{escape(t['label'])}</i>"
               for t in trains]
    blocks.append(updated() if trains else
                  "Aucun train sur cette plage horaire.\n<i>Essaie un autre jour.</i>")

    keys = [button(f"{t['real']:%H:%M} · {t['dir']}"[:26], "t", train_ref(code, t)) for t in trains]
    return "\n\n".join(blocks), InlineKeyboardMarkup([
        *(keys[i:i + 2] for i in range(0, len(keys), 2)),
        [button("← Voir les départs", page_data(pack(sid), start))] if arrival else
        [button("🎯 Destination", "g", code, style=KeyboardButtonStyle.PRIMARY),
         button("🏁 Arrivées", page_data(f"-{code}", start))],
        navigation(code, start, trains),
        [button("★ Retirer des favoris" if favorite else "☆ Favori", "f", stamp(start), code),
         button("📅 Autre jour", "d", code)],
        HOME,
    ])


def route_view(origin: str, dest: str, start: datetime,
               trains: list[dict]) -> tuple[str, InlineKeyboardMarkup]:
    a, b = pack(origin), pack(dest)
    blocks = [f"🎯 <b>{escape(NAMES.get(origin, 'Gare'))} → {escape(NAMES.get(dest, 'Gare'))}</b>"
              f" · {day_label(start.date())}"]
    for t in trains:
        minutes = (t["arr"] - t["real"]) // timedelta(minutes=1)
        length = f"{minutes // 60} h {minutes % 60:02}" if minutes >= 60 else f"{minutes} min"
        other = f" ({escape(NAMES[t['to']])})" if t["to"] != dest else ""
        blocks.append(f"{departure_time(t, start)} → <b>{t['arr']:%H:%M}</b>{other}{countdown(t['real'])}\n"
                      f"<i>{escape(t['label'])} · {length}</i>")
    blocks.append(updated() if trains else
                  "Aucun train direct trouvé.\n<i>Essaie un autre jour, ou une autre gare de la même ville.</i>")

    keys = [button(f"{t['real']:%H:%M} · {t['label']}"[:26], "t", train_ref(a, t)) for t in trains]
    return "\n\n".join(blocks), InlineKeyboardMarkup([
        *(keys[i:i + 2] for i in range(0, len(keys), 2)),
        navigation(f"{a}|{b}", start, trains),
        [button(f"← Départs de {NAMES.get(origin, 'la gare')}"[:40], page_data(a, start)),
         button("📅 Autre jour", "d", f"{a}|{b}")],
        HOME,
    ])


def train_view(uid: int, ref: str, train: dict | None,
               following: dict | None, back: str = "") -> tuple[str, InlineKeyboardMarkup]:
    """Fiche d'un train. L'alerte est la même fiche, envoyée d'elle-même.

    `back` est le dernier tableau affiché : on y revient s'il part de la même gare.
    """
    when, num, code = ref.split("|")
    planned = unstamp(when)
    state = status(train, planned)
    watch = profile(uid)["watches"].get(ref)
    info = train or watch or {"label": f"Train {num}", "dir": "?",
                              "station": NAMES.get(unpack(code), "Gare")}
    arrival = is_arrival(code)
    real = train["real"] if train else planned

    text = (f"{ICONS.get(state, '⚠️')} <b>{escape(info['label'])} · {state}</b>\n"
            f"{trip(info['station'], info['dir'], arrival)}\n"
            f"{'Arrivée' if arrival else 'Départ'} {day_label(planned.date())} à ")
    if state == "supprimé":
        text += f"<s>{planned:%H:%M}</s>"
    elif state.startswith("+"):
        text += f"<b>{real:%H:%M}</b> au lieu de <s>{planned:%H:%M}</s>{countdown(real)}"
    else:
        text += f"<b>{real:%H:%M}</b>{countdown(real)}"
    if train and train["track"] and state != "supprimé":
        text += f"\n🛤️ <b>Voie {escape(train['track'])}</b>"
    if not train:
        text += "\n<i>Peut-être supprimé : à confirmer en gare.</i>"
    if watch:
        text += ("\n\n🔔 <i>Train suivi : je t'écris si quelque chose change, quand la voie s'affiche et "
                 f"{'à l’arrivée' if arrival else 'au départ'}.</i>")

    keys = []
    if watch:
        keys.append([button("🔕 Ne plus suivre", "u", ref, style=KeyboardButtonStyle.DANGER)])
    elif train and real > now():
        keys.append([button("🔔 Suivre ce train", "w", ref, style=KeyboardButtonStyle.SUCCESS)])
    if following and state != "à l'heure":
        keys.append([button(f"➡️ Suivant : {following['real']:%H:%M} · {following['label']}",
                            "t", train_ref(code, following))])
    target = back if back.split("|")[0] == code else code
    keys.append([button("🔄 Actualiser", "t", ref), button("← Retour à la liste", page_data(target, planned))])
    keys.append(HOME)
    return text, InlineKeyboardMarkup(keys)


async def show(update: Update, text: str, keyboard: InlineKeyboardMarkup | None = None):
    """Un bouton modifie son propre message ; un message reçoit une réponse."""
    if update.callback_query:
        await update.callback_query.edit_message_text(text, reply_markup=keyboard)
    else:
        await update.message.reply_text(text, reply_markup=keyboard)


# ── Gares ─────────────────────────────────────────────────────────────────────

async def start(update: Update, ctx: Context):
    ctx.user_data.pop("origin", None)
    private = update.effective_chat.type == ChatType.PRIVATE    # la position ne se demande qu'en privé
    await update.message.reply_text(
        "🚆 Envoie-moi le nom d'une gare, ou ta position.\n\n"
        "<i>Rennes · Paris Montparnasse · Lille Flandres</i>",
        reply_markup=LOCATION_KEYBOARD if private else None)
    if any(profile(update.effective_user.id)[key] for key in ("favorites", "recents", "watches")):
        await home(update, ctx)


async def home(update: Update, ctx: Context):
    """Tout ce qui est à soi, sur un écran : trains suivis, favoris, gares récentes."""
    ctx.user_data.pop("origin", None)
    me, when = profile(update.effective_user.id), stamp(now())
    favorites = {s["id"] for s in me["favorites"]}
    keys = watch_buttons(me["watches"])
    keys += [[button(f"★ {s['name']}"[:40], "b", when, pack(s["id"]))] for s in me["favorites"]]
    keys += [[button(s["name"][:40], "b", when, pack(s["id"]))] for s in me["recents"] if s["id"] not in favorites]
    if favorites:
        keys.append([button("✏️ Gérer mes favoris", "m")])
    await show(update, "🏠 <b>Accueil</b>\nEnvoie le nom d'une gare"
                       + (", ou choisis :" if keys else "."), InlineKeyboardMarkup(keys))


async def on_home(update: Update, ctx: Context):
    """h : accueil ; m : gérer les favoris."""
    await (home if ctx.match[1] == "h" else my_stations)(update, ctx)
    await update.callback_query.answer()


async def my_stations(update: Update, ctx: Context):
    me = profile(update.effective_user.id)
    favorites = {s["id"]: s["name"] for s in me["favorites"]}
    recents = {s["id"]: s["name"] for s in me["recents"] if s["id"] not in favorites}
    if not favorites and not recents:
        await show(update, "Aucune gare pour l'instant.\nEnvoie-moi un nom, puis touche ☆ Favori.",
                   InlineKeyboardMarkup([HOME]))
        return
    when = stamp(now())
    await show(update, "⭐ <b>Mes gares</b>\n<i>🗑 retire une gare des favoris.</i>", InlineKeyboardMarkup(
        [[button(f"★ {name}"[:34], "b", when, pack(sid)), button("🗑", "x", pack(sid))]
         for sid, name in favorites.items()]
        + [[button(name[:40], "b", when, pack(sid))] for sid, name in recents.items()] + [HOME]))


async def on_remove_favorite(update: Update, ctx: Context):
    me, sid = profile(update.effective_user.id), unpack(ctx.match[1])
    me["favorites"] = [s for s in me["favorites"] if s["id"] != sid]
    await my_stations(update, ctx)
    save()
    await update.callback_query.answer("Retirée des favoris")


async def on_text(update: Update, ctx: Context):
    """Une gare ; ou l'arrivée, si 🎯 vient de la demander."""
    query = update.message.text[:100]
    origin = ctx.user_data.get("origin")        # oublié une fois un tableau affiché : on peut réécrire
    found = [sid for sid in await search(query) if sid != origin]
    if origin:
        # « Rennes » désigne la gare de ce nom, pas « Rennes Beaulieu Chimie ».
        found = [sid for sid in found if NAMES[sid].lower() == query.strip().lower()][:1] or found
    if not found:
        await show(update, f"Aucune gare pour « {escape(query)} ».\n<i>Essaie la ville seule.</i>")
    elif len(found) == 1:
        await (open_route(update, ctx, origin, found[0], now()) if origin
               else open_board(update, ctx, pack(found[0]), now()))
    elif origin:
        await show(update, f"{escape(NAMES.get(origin, 'Gare'))} → quelle gare ?", InlineKeyboardMarkup([
            [button(NAMES[sid][:60], page_data(f"{pack(origin)}|{pack(sid)}", now()))] for sid in found]
            + [HOME]))
    else:
        await show(update, "Quelle gare ?", stations_keyboard([(sid, NAMES[sid]) for sid in found]))


async def on_location(update: Update, ctx: Context):
    here = update.message.location
    found = await nearby(here.latitude, here.longitude)
    if not found:
        await show(update, "Aucune gare à moins de 20 km.")
        return
    await show(update, "📍 Gares les plus proches", stations_keyboard([
        (sid, f"{NAMES[sid]} · " + (f"{m} m" if m < 1000 else f"{m / 1000:.1f} km".replace(".", ",")))
        for sid, m in found]))


# ── Tableau ───────────────────────────────────────────────────────────────────

async def open_board(update: Update, ctx: Context, code: str, start: datetime, star: bool = False):
    sid = unpack(code)
    start = max(start, now())               # actualiser ne ramène pas les trains déjà partis
    trains = await board(code, start)
    me = profile(update.effective_user.id)
    this = {"id": sid, "name": NAMES.get(sid, "Gare")}

    favorite = any(s["id"] == sid for s in me["favorites"])
    if star:
        favorite = not favorite
        others = [s for s in me["favorites"] if s["id"] != sid]
        me["favorites"] = [this, *others][:FAVORITES_MAX] if favorite else others
    if not favorite:
        me["recents"] = [this, *(s for s in me["recents"] if s["id"] != sid)][:RECENTS]

    ctx.user_data["target"] = code          # une date tapée ensuite s'appliquera à cette gare
    ctx.user_data.pop("origin", None)
    await show(update, *board_view(code, start, trains, favorite))
    save()


async def open_route(update: Update, ctx: Context, origin: str, dest: str, start: datetime):
    start = max(start, now())
    # En fin de réponse, l'API omet un train lent doublé par un rapide : on demande plus large.
    trains = (await direct_trains(origin, dest, start, 2 * PAGE))[:PAGE]
    ctx.user_data["target"] = f"{pack(origin)}|{pack(dest)}"
    ctx.user_data.pop("origin", None)
    await show(update, *route_view(origin, dest, start, trains))


async def on_board(update: Update, ctx: Context):
    """b : afficher le tableau ; p : la page d'avant ; f : basculer le favori."""
    action, when, code = ctx.match.groups()
    start = unstamp(when)
    if action == "p" and not (start := await page_before(code, start)):
        await update.callback_query.answer("Aucun train plus tôt.")
        return
    await open_board(update, ctx, code, start, star=action == "f")
    await update.callback_query.answer()


async def on_route(update: Update, ctx: Context):
    """r : afficher les trains directs ; q : la page d'avant."""
    action, when, a, b = ctx.match.groups()
    start = unstamp(when)
    if action == "q" and not (start := await page_before(f"{a}|{b}", start)):
        await update.callback_query.answer("Aucun train plus tôt.")
        return
    await open_route(update, ctx, unpack(a), unpack(b), start)
    await update.callback_query.answer()


async def on_destination(update: Update, ctx: Context):
    """Ouvre le clavier pour écrire la gare d'arrivée ; on_text prend la suite."""
    origin = ctx.user_data["origin"] = unpack(ctx.match[1])
    await update.effective_chat.send_message(
        f"🎯 <b>{escape(NAMES.get(origin, 'Gare'))}</b> → quelle gare d'arrivée ?",
        reply_markup=ForceReply(input_field_placeholder="Gare d'arrivée…"))
    await update.callback_query.answer()


async def on_day(update: Update, ctx: Context):
    """d : proposer les prochains jours ; a : inviter à taper une autre date."""
    action, target = ctx.match.groups()
    ctx.user_data["target"] = target
    if action == "a":
        await update.callback_query.answer("Envoie-moi la date au format JJ/MM, par exemple 14/02.",
                                           show_alert=True)
        return
    await update.callback_query.edit_message_reply_markup(day_keyboard(target))
    await update.callback_query.answer()


async def on_date(update: Update, ctx: Context):
    """JJ/MM ou JJ/MM/AAAA, pour le dernier tableau affiché. Sans année, la prochaine occurrence."""
    if not (target := ctx.user_data.get("target")):
        await show(update, "Envoie d'abord le nom d'une gare.")
        return
    day, month, year = ctx.match.groups()
    today = now().date()
    try:
        d = date(int(year) % 2000 + 2000 if year else today.year, int(month), int(day))
        if d < today and not year:
            d = d.replace(year=d.year + 1)
    except ValueError:
        await show(update, "Cette date n'existe pas. Format attendu : <b>JJ/MM</b>.")
        return
    start = datetime.combine(d, MORNING)
    if "|" in target:
        await open_route(update, ctx, *map(unpack, target.split("|")), start)
    else:
        await open_board(update, ctx, target, start)


# ── Train et suivi ────────────────────────────────────────────────────────────

def watch_buttons(watches: dict) -> list[list[InlineKeyboardButton]]:
    return [[button(f"{ICONS.get(w['status'], '⚠️')} {day_label(unstamp(ref[:10]).date())} "
                    f"{'arr. ' if is_arrival(ref) else ''}"
                    f"{unstamp(ref[:10]):%H:%M} · {w['label']} · {w['station']}"[:60], "t", ref)]
            for ref, w in sorted(watches.items())]


async def my_trains(update: Update, ctx: Context):
    watches = profile(update.effective_user.id)["watches"]
    await show(update, "🔔 <b>Trains suivis</b>" if watches else
               "Aucun train suivi.\nOuvre une gare, touche un train, puis 🔔.",
               InlineKeyboardMarkup([*watch_buttons(watches), HOME]))


async def on_train(update: Update, ctx: Context):
    """t : afficher la fiche ; w : suivre ; u : ne plus suivre."""
    action, ref = ctx.match.groups()
    query, uid = update.callback_query, update.effective_user.id
    watches, notice = profile(uid)["watches"], None

    if action == "u":
        # Avant tout appel à l'API : on doit toujours pouvoir faire taire une alerte.
        # La tâche, elle, s'arrête d'elle-même à son prochain passage.
        watches.pop(ref, None)
        save()
        notice = "Suivi arrêté 🔕"
    elif action == "w" and ref not in watches and len(watches) >= MAX_WATCHES:
        await query.answer(f"Maximum {MAX_WATCHES} trains suivis. Retires-en un avec /suivis.",
                           show_alert=True)
        return

    train, following = await find_train(ref)
    if action == "w" and train and train["real"] <= now():
        notice = "Trop tard : ce train est déjà passé."
    elif action == "w" and train:
        watches[ref] = {
            "chat_id": update.effective_chat.id, "station": train["station"],
            "label": train["label"], "dir": train["dir"],
            "status": status(train, unstamp(ref[:10])), "track": train["track"], "real": stamp(train["real"]),
        }
        schedule(ctx.job_queue, uid, ref)
        save()
        notice = (f"Suivi activé 🔔 dès {WATCH_FROM // timedelta(minutes=1)} min avant "
                  f"{'l’arrivée' if is_arrival(ref) else 'le départ'}")

    await show(update, *train_view(uid, ref, train, following, ctx.user_data.get("target", "")))
    await query.answer(notice)


def schedule(jobs: JobQueue, uid: int, ref: str):
    """Un train suivi la veille ne coûte aucun appel à l'API jusqu'à WATCH_FROM."""
    first = max(unstamp(ref[:10]) - WATCH_FROM, now() + timedelta(seconds=5))
    jobs.run_repeating(tick, timedelta(minutes=1), first=first, data=(uid, ref),
                       job_kwargs={"id": f"{uid}|{ref}", "replace_existing": True})


async def tick(ctx: Context):
    """Vérifie un train suivi ; écrit si son statut ou sa voie change, puis à son passage.

    Rien n'est retenu avant que l'alerte soit partie : en cas de panne, elle
    est simplement retentée au passage suivant.
    """
    uid, ref = ctx.job.data
    watches = profile(uid)["watches"]
    watch = watches.get(ref)
    if not watch or now() > unstamp(watch["real"]) + WATCH_UNTIL:
        ctx.job.schedule_removal()
        if watch:
            del watches[ref]
            save()
        return
    if now() < unstamp(watch["real"]) - WATCH_CLOSE and now().minute % WATCH_EVERY:
        return

    train, following = await find_train(ref)
    if watches.get(ref) is not watch:           # suivi arrêté pendant l'appel
        return
    state = status(train, unstamp(ref[:10]))
    before = track = watch.get("track", "")
    if train:
        # Après un redémarrage, le panneau a pu effacer le train : sa voie reste celle annoncée.
        track = train["track"] = train["track"] or before

    if train and not train["cancelled"] and now() >= train["real"]:
        done, bye = ("arrivé", "") if is_arrival(ref) else ("parti", " Bon voyage !")
        text = (f"🚄 <b>{escape(train['label'])} · {done} à {train['real']:%H:%M}</b>\n"
                f"{trip(train['station'], train['dir'], is_arrival(ref))}"
                + (f"\n🛤️ Voie {escape(track)}" if track else "") + f"\n\n<i>Suivi terminé.{bye}</i>")
        await ctx.bot.send_message(watch["chat_id"], text, reply_markup=InlineKeyboardMarkup([HOME]))
        watches.pop(ref, None)                  # la tâche s'arrête d'elle-même à son prochain passage
        save()
        return

    if state != watch["status"] or track != before:
        text, keyboard = train_view(uid, ref, train, following)
        if track != before:
            news = f"Changement de voie : {before} → {track}" if before else f"Voie {track} annoncée"
            text = f"🛤️ <b>{escape(news)}</b>\n\n{text}"
        await ctx.bot.send_message(watch["chat_id"], text, reply_markup=keyboard)
    watch.update(status=state, track=track, real=stamp(train["real"]) if train else watch["real"])
    save()


# ── Garde-fous ────────────────────────────────────────────────────────────────

HITS: dict[int, deque] = defaultdict(lambda: deque(maxlen=RATE_LIMIT))


async def guard(update: Update, ctx: Context):
    """Passe avant tous les autres : accès réservé, puis débit limité."""
    user = update.effective_user
    if not user or (ALLOWED_IDS and user.id not in ALLOWED_IDS):
        raise ApplicationHandlerStop
    hits = HITS[user.id]
    if len(hits) == RATE_LIMIT and monotonic() - hits[0] < 60:
        await tell(update, "Doucement 🙂 Réessaie dans une minute.")
        raise ApplicationHandlerStop
    hits.append(monotonic())
    await note_visit(user, ctx)


async def note_visit(user: User, ctx: Context):
    """Retient qui utilise le bot, une fois par jour, et annonce les nouveaux à l'admin."""
    me, today = profile(user.id), now().date().isoformat()
    if me.get("seen") == today:
        return
    new = "seen" not in me
    me.update(who=user.full_name + (f" (@{user.username})" if user.username else ""),
              seen=today, days=me.get("days", 0) + 1)
    save()
    if new and ADMIN_ID and user.id != ADMIN_ID:
        try:
            await ctx.bot.send_message(ADMIN_ID, f"👤 Nouvel utilisateur : {escape(me['who'])}")
        except TelegramError as e:              # ne doit pas gêner le nouveau venu
            logger.warning("Admin non prévenu : %s", e)


async def users(update: Update, ctx: Context):
    """Réservé à l'admin : les 30 derniers utilisateurs, du plus récent au plus ancien."""
    seen = sorted((me for me in STATE.values() if "seen" in me), key=lambda me: me["seen"], reverse=True)
    lines = [f"{date.fromisoformat(me['seen']):%d/%m/%y} · {escape(me['who'])} · {me['days']} j" for me in seen[:30]]
    await update.message.reply_text(
        f"<b>{len(seen)} utilisateur(s)</b>\nDernier passage · nom · jours d'utilisation\n\n" + "\n".join(lines))


async def tell(update: Update, text: str):
    """Fenêtre d'alerte pour un bouton, ce qui laisse son message intact ; réponse sinon."""
    if update.callback_query:
        await update.callback_query.answer(text, show_alert=True)
    elif update.message:
        await update.message.reply_text(text)


async def on_stale(update: Update, ctx: Context):
    await tell(update, "Ce bouton date d'une ancienne version. Renvoie-moi le nom de la gare.")


async def on_error(update: object, ctx: Context):
    e = ctx.error
    if isinstance(e, BadRequest) and "not modified" in str(e):
        await update.callback_query.answer("Déjà à jour")
        return

    detail = e
    if isinstance(e, httpx.HTTPStatusError):
        code = e.response.status_code
        if code == 404 and "out of bound" in e.response.text:
            text = "Les horaires ne sont pas encore publiés pour cette date."
        elif code == 404:
            text = "Gare introuvable : son identifiant a changé. Renvoie-moi son nom."
        elif code == 429:
            text = "Quota SNCF atteint. Réessaie dans quelques minutes."
        else:
            text = f"L'API SNCF a répondu {code}. Réessaie plus tard."
        detail = text                       # l'erreur d'origine contient l'URL, donc la position
    elif isinstance(e, httpx.HTTPError):
        text = "L'API SNCF est injoignable pour le moment."
    elif isinstance(e, OSError):
        text = "⚠️ Enregistrement impossible : ce changement sera perdu au prochain redémarrage."
    else:
        text = "Une erreur est survenue. Réessaie."

    expected = isinstance(e, (httpx.HTTPError, TelegramError, OSError))
    logger.error("%s : %s", type(e).__name__, detail, exc_info=None if expected else e)
    if isinstance(update, Update):
        await tell(update, text)


# ── Démarrage ─────────────────────────────────────────────────────────────────

async def on_start(app: Application):
    """Une alerte promise survit au redémarrage."""
    for uid, me in STATE.items():
        for ref, w in list(me.get("watches", {}).items()):
            if "status" not in w:           # format d'avant le 24/12/2026, à retirer après mars 2027
                del me["watches"][ref]
                when = stamp(datetime.strptime(w["sched"], "%Y%m%dT%H%M%S"))
                ref = f"{when}|{w['num']}|{pack(w['sid'])}"
                me["watches"][ref] = {
                    "chat_id": w["chat_id"], "station": w["station"], "dir": w["dir"],
                    "label": f"{w['mode']} {w['num']}", "status": "à l'heure", "real": when,
                }
            schedule(app.job_queue, int(uid), ref)
    logger.info("Accès : %s — suivis repris : %d",
                f"{len(ALLOWED_IDS)} personne(s)" if ALLOWED_IDS else "ouvert à tous",
                len(app.job_queue.jobs()))
    menu = [BotCommand("gares", "Mes gares"), BotCommand("suivis", "Trains que je surveille")]
    await app.bot.set_my_commands(menu)
    if ADMIN_ID:
        try:
            await app.bot.set_my_commands([*menu, BotCommand("utilisateurs", "Qui utilise le bot")],
                                          scope=BotCommandScopeChat(ADMIN_ID))
        except TelegramError as e:              # l'admin n'a pas encore écrit au bot
            logger.warning("Menu admin non installé : %s", e)


def main():
    app = (Application.builder()
           .token(os.environ["TELEGRAM_TOKEN"])
           .defaults(Defaults(parse_mode=ParseMode.HTML, tzinfo=TZ))
           .post_init(on_start)
           .build())
    app.add_handler(TypeHandler(Update, guard), group=-1)
    app.add_handlers([
        CommandHandler(["start", "help"], start),
        CommandHandler("gares", my_stations),
        CommandHandler("suivis", my_trains),
        # Pas un CommandHandler : une commande collée avec sa mise en forme n'en est plus une pour Telegram.
        MessageHandler(filters.Regex(r"^/utilisateurs\b") & filters.User(ADMIN_ID), users),
        CallbackQueryHandler(on_board, r"^([bfp])\|(\d{10})\|([\w:~-]+)$"),
        CallbackQueryHandler(on_train, r"^([twu])\|(\d{10}\|[^|]*\|[\w:~-]+)$"),
        CallbackQueryHandler(on_route, r"^([rq])(\d{10})([\w:~-]+)\|([\w:~-]+)$"),
        CallbackQueryHandler(on_destination, r"^g\|([\w:~-]+)$"),
        CallbackQueryHandler(on_day, r"^([da])\|([\w:~|-]+)$"),
        CallbackQueryHandler(on_remove_favorite, r"^x\|([\w:~-]+)$"),
        CallbackQueryHandler(on_home, r"^([hm])$"),
        CallbackQueryHandler(on_stale),
        MessageHandler(filters.LOCATION, on_location),
        MessageHandler(filters.Regex(r"^\s*(\d{1,2})[/.-](\d{1,2})(?:[/.-](\d{4}|\d{2}))?\s*$"), on_date),
        MessageHandler(filters.TEXT & ~filters.COMMAND, on_text),
    ])
    app.add_error_handler(on_error)
    app.run_polling(allowed_updates=[Update.MESSAGE, Update.CALLBACK_QUERY], drop_pending_updates=True)


if __name__ == "__main__":
    main()
