# 🚂 Gares — Bot Telegram SNCF

Ce bot Telegram open source permet de consulter facilement les horaires des trains SNCF et de recevoir des alertes de retard en temps réel.

## 🌟 Fonctionnalités

* **Recherche** d'une gare par son nom ou autour de votre position, avec gares favorites et récentes.
* **Tableau des départs** en temps réel, pour aujourd'hui, la semaine à venir ou une date précise.
* **Tableau des arrivées** : le bouton 🏁 *Arrivées* montre les trains attendus en gare et leur provenance, pour suivre un train déjà parti.
* **Trajet direct** entre deux gares, avec heure d'arrivée et durée (sans correspondance).
* **Suivi d'un train** : jusqu'à 5 trains simultanément par utilisateur.
* **Alertes automatiques** dès 3 minutes de retard, en cas de suppression ou de retour à l'heure, avec le train suivant dans la même direction.
* **Voie et départ** : un message dès que la voie est affichée en gare (ou si elle change), puis un autre à l'heure de départ réelle (ou d'arrivée, pour un train suivi à l'arrivée), qui termine le suivi. La voie vient du panneau public de Gares & Connexions, non documenté ; elle manque pour les autocars et pour beaucoup de RER et de Transilien.

## 🚀 Déploiement

1. **Prérequis** : un token API SNCF (Navitia) et un token Telegram fourni par BotFather.
2. **Configuration** : copiez `.env.example` vers `.env` et renseignez `TELEGRAM_TOKEN`, `SNCF_TOKEN`, `ALLOWED_USER_IDS`, `ADMIN_ID` et `TZ`.
   Le bot retient le nom, le pseudo, le dernier jour et le nombre de jours d'utilisation de chaque personne ; `ADMIN_ID` est prévenu des nouveaux et peut les lister avec `/utilisateurs`.
3. **Lancement** : `docker compose up -d`.
4. **Mise à jour** : `docker compose pull && docker compose up -d`. L'image est construite par GitHub Actions à chaque push sur `main`.

## 💻 Utilisation

| Envoi | Action |
| :--- | :--- |
| *Nom d'une gare* | Affiche ses prochains départs. |
| 🎯 *Destination* | Sur le tableau d'une gare : écrivez la gare d'arrivée pour voir les trains directs. |
| 🏁 *Arrivées* | Sur le tableau d'une gare : affiche les trains à l'arrivée ; touchez-en un pour le suivre. |
| 📍 *Position* | Propose les gares les plus proches. |
| *JJ/MM* | Affiche le dernier tableau consulté (gare ou trajet) à cette date. |
| `/gares` | Liste les gares favorites et récentes. |
| `/suivis` | Liste les trains surveillés. |

## 🔒 Sécurité et Technique

* **Quotas** : chaque utilisateur est limité à 25 actions par minute.
* **Confidentialité** : les clés d'authentification n'apparaissent jamais dans les journaux. La position est arrondie à une centaine de mètres, transmise à la seule API SNCF et jamais enregistrée.
* **Sécurité Docker** : le conteneur limite ses privilèges (`cap_drop`, `no-new-privileges`).
* **Technologies** : Python 3.11, `python-telegram-bot` et `httpx`.
