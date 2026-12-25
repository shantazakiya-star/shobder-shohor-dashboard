# -*- coding: utf-8 -*-
"""
শব্দের শহর — ড্যাশবোর্ড

এক ফাইলের Flask অ্যাপ। গল্প লেখা, পর্ব যোগ করা, গল্পের তালিকা, লাইক-পরিসংখ্যান
দেখা যায়। কমেন্টের আলাদা পাতা নেই — কমেন্ট আর রিপ্লাই গল্পের পেজেই থাকে,
সোশ্যাল মিডিয়ার মতো থ্রেড হিসেবে; গল্পের লেখকের নামের পাশে ব্যাজ দেখায়।
ডেটা থাকে Turso-তে (libSQL) — TURSO_DATABASE_URL আর TURSO_AUTH_TOKEN env var
দেওয়া থাকলে; না থাকলে আগের মতো পাশের stories.json ফাইলে থাকে।

চালানো:  python main.py
Render:  Build: pip install -r requirements.txt | Start: python main.py
"""
import copy
import hashlib
import json
import os
import secrets
import threading
import time
import unicodedata
from datetime import datetime, timedelta
from decimal import Decimal, ROUND_HALF_UP
from functools import wraps

import requests
from flask import (Flask, flash, get_flashed_messages, jsonify, redirect,
                   request, send_from_directory, session, url_for)
from markupsafe import escape
from urllib.parse import quote
from werkzeug.security import check_password_hash, generate_password_hash
from werkzeug.utils import secure_filename

app = Flask(__name__)
app.secret_key = os.environ.get("FLASK_SECRET_KEY", "shobder-shohor-local")

# সেশন কুকি — লগইন যেন নেভিগেশনে আর ব্রাউজার বন্ধ-খোলায় না ছোটে:
# HttpOnly + SameSite=Lax + Secure (সাইট HTTPS-এই চলে), আর লগইনে
# permanent সেশন (৩০ দিন) — ব্রাউজার বন্ধ করলেও লগইন থাকে। গোপন
# চাবি বদলায় না (env var নইলে একই ডিফল্ট), তাই রিস্টার্ট/রিডিপ্লয়েও
# পুরনো সেশন বাতিল হয় না।
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=True,
    PERMANENT_SESSION_LIFETIME=timedelta(days=30),
)

# অ্যাডমিন লগইন — ইমেইল ডিফল্ট admin@gmail.com (মালিকের দেওয়া কাস্টম
# ডিফল্ট, সবসময় ডিফল্ট হিসেবেই থাকে; প্যানেল থেকে বা env var দিয়ে
# বদলানো যায়)। পাসওয়ার্ডের ডিফল্টও মালিকের দেওয়া — কোডে এটাই একমাত্র
# জায়গা যেখানে ডিফল্টটি থাকে; প্যানেল থেকে বদলালে বদলানো হ্যাশটিই
# (settings) আগে যাচাই হয়, তারপর ADMIN_PASSWORD env var, তারপর ডিফল্ট।
# ডিফল্ট পাসওয়ার্ডটি প্রথম লগইনের পরেই /admin/settings থেকে বদলে নিন।
ADMIN_EMAIL_DEFAULT = "admin@gmail.com"
ADMIN_USERNAME = os.environ.get("ADMIN_USERNAME", ADMIN_EMAIL_DEFAULT).strip() or ADMIN_EMAIL_DEFAULT
ADMIN_PASSWORD_ENV = os.environ.get("ADMIN_PASSWORD", "").strip()
_DEFAULT_ADMIN_PASSWORD = "admin2024"

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_FILE = os.path.join(BASE_DIR, "stories.json")

# ছবি আপলোড — সব ছবি সরাসরি Cloudinary-তে যায় (upload_to_cloudinary)।
# UPLOAD_DIR শুধু আগের /uploads/ লিংকগুলো পড়ার জন্য থাকে — নতুন ছবি
# এখানে আর রাখা হয় না (Render ফ্রি প্ল্যানে রিস্টার্টে মুছে যেত)।
UPLOAD_DIR = os.path.join(BASE_DIR, "uploads")
ALLOWED_EXT = {"png", "jpg", "jpeg", "gif", "webp", "mp4", "webm", "mov"}
VIDEO_EXT = {"mp4", "webm", "mov"}

app.config["MAX_CONTENT_LENGTH"] = 16 * 1024 * 1024  # সর্বোচ্চ ১৬ MB

# --- আয়ের হিসাব (মালিকের সিদ্ধান্ত ২০২৬-১২-০৫; সংশোধন ২০২৬-১২-১০) ---
# মোট আয় = চালু হওয়া বিজ্ঞাপনের আসল টাকা (অনুমোদিত বুকিং থেকে তৈরি
# বিজ্ঞাপনগুলোর amount-এর যোগফল) — ভিউ × হার / ১০০০-এর পুরোনো হিসাব
# মৃত; হার আর আয়ে কোনো ভূমিকা রাখে না। তারপর ভ্যাট ১৫% আর ওয়েবসাইটের
# ভাগ ২০% বাদ দিয়ে বাকি ৬৫% সব লেখকের ভালোবাসা অনুযায়ী ভাগ হয় —
# ১ ভিউ ১, ১ প্রতিক্রিয়া ৩, ১ কমেন্ট ৪ ভালোবাসা (শেয়ার পরে ৫ হবে)।
# হারগুলো settings-এ বসে — /admin/settings থেকে বদলানো যায়।
EARNINGS_VAT_RATE = 0.15  # মোট আয়ের ১৫% — মালিকের সিদ্ধান্ত ২০২৬-১২-০৫
EARNINGS_SITE_SHARE_RATE = 0.20  # মোট আয়ের ২০% — মালিকের সিদ্ধান্ত ২০২৬-১২-০৫ (৩% বা ১০% নয়)

# বিজ্ঞাপনের দাম — হাউস স্লটেরই দাম: ৳১০/দিন (৩০ দিন ৳৩০০)।
# বুকিংয়ে টাকা = দিন × এই হার; বিকাশ Send Money-তে যায় এই নম্বরে।
AD_RATE_PER_DAY = 10.0  # ৳ প্রতি দিন — মালিকের সিদ্ধান্ত (হাউস বিজ্ঞাপন)
BKASH_NUMBER = "01840385567"  # বিকাশ Send Money — মালিকের নম্বর

# বিজ্ঞাপন বুকিং ফর্মের ঠিকানা — হাউস স্লট আর /api/ads এখানেই দেখায়।
ADVERTISE_URL = "https://shobder-shohor-dashboard.onrender.com/advertise"

# প্রোফাইলের ছবি — সরাসরি Cloudinary-তে যায় (cloud brvurzjg), ডেটাবেজে
# শুধু Cloudinary URL-টাই জমা থাকে। সাইন করা আপলোডের জন্য Render-এ
# CLOUDINARY_API_KEY আর CLOUDINARY_API_SECRET env var বসাতে হয়; না
# বসালে কোনো ছবি আপলোড কাজ করবে না (চাবি ছাড়া Cloudinary নেয় না)।
CLOUDINARY_CLOUD = os.environ.get("CLOUDINARY_CLOUD_NAME", "brvurzjg").strip() or "brvurzjg"
CLOUDINARY_API_KEY = os.environ.get("CLOUDINARY_API_KEY", "").strip()
CLOUDINARY_API_SECRET = os.environ.get("CLOUDINARY_API_SECRET", "").strip()


def upload_to_cloudinary(file_storage):
    """ছবি সরাসরি Cloudinary-তে তোলে।
    ফেরত: (secure_url, None) সফল হলে; (None, কারণ) ব্যর্থ হলে।
    কারণ: 'no_file' (কোনো ফাইল দেওয়া হয়নি — ভুল নয়), 'no_credentials'
    (Render-এ CLOUDINARY_API_KEY / CLOUDINARY_API_SECRET বসানো হয়নি),
    'network' (যোগাযোগের সমস্যা), 'bad_response' (Cloudinary নেয়নি)।
    আগের মতো চুপচাপ None ফেরানো হয় না — কলারকে কারণটা জানানো হয়,
    যাতে ব্যবহারকারীকে পরিষ্কার ভুল দেখানো যায়।"""
    import hashlib
    if not file_storage or not getattr(file_storage, "filename", ""):
        return None, "no_file"
    if not (CLOUDINARY_API_KEY and CLOUDINARY_API_SECRET):
        return None, "no_credentials"
    ts = str(int(datetime.now().timestamp()))
    sig_src = "timestamp=" + ts + CLOUDINARY_API_SECRET
    signature = hashlib.sha1(sig_src.encode("utf-8")).hexdigest()
    try:
        resp = requests.post(
            "https://api.cloudinary.com/v1_1/%s/image/upload" % CLOUDINARY_CLOUD,
            data={"api_key": CLOUDINARY_API_KEY, "timestamp": ts,
                  "signature": signature},
            files={"file": (secure_filename(file_storage.filename),
                            file_storage.stream,
                            file_storage.mimetype or "image/jpeg")},
            timeout=30)
    except requests.RequestException:
        return None, "network"
    if resp.status_code != 200:
        return None, "bad_response"
    try:
        url = resp.json().get("secure_url") or None
    except ValueError:
        return None, "bad_response"
    if not url:
        return None, "bad_response"
    return url, None


def _upload_error_message(err):
    """ছবি আপলোড ব্যর্থ হলে ব্যবহারকারীকে দেখানোর বার্তা — ছোট, নরম,
    ভদ্র বাংলা। সার্ভার / চাবি / Render / Cloudinary / API — এসব কথা
    এখানে কখনো আসে না; ভেতরের কারণ-কোড ('no_credentials' ইত্যাদি)
    শুধু কোডের ভেতরে থাকে, পর্দায় যায় না।"""
    if err == "no_credentials":
        return "ছবিটি ওঠেনি, আবার চেষ্টা করো"
    if err == "network":
        return "ছবিটি ওঠেনি, একটু পরে আবার চেষ্টা করো"
    return "ছবিটি ওঠেনি, অন্য ছবি দিয়ে চেষ্টা করো"


def save_media(file_storage, ad_id):
    """বিজ্ঞাপনের ছবি সরাসরি Cloudinary-তে তোলে। (image_url, video_url, err)
    ফেরত দেয়। ভিডিও নয় — বিজ্ঞাপন ছবি-মাত্র, তাই ভিডিও এলে কিছুই জমা
    হয় না। Render-এর uploads/ ফোল্ডারে আর কিছু রাখা হয় না (রিস্টার্টে
    মুছে যেত); পুরনো /uploads/ লিংক শুধু পড়ার জন্য থাকে।"""
    if not file_storage or not file_storage.filename:
        return None, None, None
    name = secure_filename(file_storage.filename)
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    if ext not in ALLOWED_EXT:
        return None, None, None
    if ext in VIDEO_EXT:
        return None, None, None
    url, err = upload_to_cloudinary(file_storage)
    return (url, None, err) if url else (None, None, err)


COVER_IMG_EXT = {"png", "jpg", "jpeg", "gif", "webp"}


def save_cover(file_storage, story_id):
    """গল্পের কভার ছবি সরাসরি Cloudinary-তে তোলে। (ছবির URL, err) ফেরত
    দেয়; ছবি না থাকলে (None, None)। Render-এর uploads/ ফোল্ডারে আর
    কিছু রাখা হয় না (রিস্টার্টে মুছে যেত)।"""
    if not file_storage or not file_storage.filename:
        return None, None
    name = secure_filename(file_storage.filename)
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    if ext not in COVER_IMG_EXT:
        return None, None
    url, err = upload_to_cloudinary(file_storage)
    return (url, err) if url else (None, err)


def resolve_cover_url(url):
    """কভার লিংক শুধু http(s) বা /uploads/ হলেই নেওয়া হয়।"""
    url = (url or "").strip()
    if url.startswith(("http://", "https://", "/uploads/")):
        return url
    return ""


# ---------------------------------------------------------------------------
# বিজ্ঞাপনের বোতাম — লিংক অনুযায়ী ধরন: WhatsApp / Facebook / ওয়েবসাইট / কল।
# আইকন আসল লোগোর আকৃতি, কিন্তু রং সবসময় আমাদের গোলাপি (#DD2D4A) —
# ব্র্যান্ডের নিজের রং (WhatsApp সবুজ, Facebook নীল) কখনো নয়। আইকনগুলো
# fill="currentColor" দিয়ে আঁকা, তাই যেখানে বসে সেখানকার গোলাপি রং নেয়।
# ---------------------------------------------------------------------------
ICON_WHATSAPP = ('<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M17.472 14.382c-.297-.149-1.758-.867-2.03-.967-.273-.099-.471-.148-.67.15-.197.297-.767.966-.94 1.164-.173.199-.347.223-.644.075-.297-.15-1.255-.463-2.39-1.475-.883-.788-1.48-1.761-1.653-2.059-.173-.297-.018-.458.13-.606.134-.133.298-.347.446-.52.149-.174.198-.298.298-.497.099-.198.05-.371-.025-.52-.075-.149-.669-1.612-.916-2.207-.242-.579-.487-.5-.669-.51-.173-.008-.371-.01-.57-.01-.198 0-.52.074-.792.372-.272.297-1.04 1.016-1.04 2.479 0 1.462 1.065 2.875 1.213 3.074.149.198 2.096 3.2 5.077 4.487.709.306 1.262.489 1.694.625.712.227 1.36.195 1.871.118.571-.085 1.758-.719 2.006-1.413.248-.694.248-1.289.173-1.413-.074-.124-.272-.198-.57-.347m-5.421 7.403h-.004a9.87 9.87 0 01-5.031-1.378l-.361-.214-3.741.982.998-3.648-.235-.374a9.86 9.86 0 01-1.51-5.26c.001-5.45 4.436-9.884 9.888-9.884 2.64 0 5.122 1.03 6.988 2.898a9.825 9.825 0 012.893 6.994c-.003 5.45-4.437 9.884-9.885 9.884m8.413-18.297A11.815 11.815 0 0012.05 0C5.495 0 .16 5.335.157 11.892c0 2.096.547 4.142 1.588 5.945L.057 24l6.305-1.654a11.882 11.882 0 005.683 1.448h.005c6.554 0 11.89-5.335 11.893-11.893a11.821 11.821 0 00-3.48-8.413Z"/></svg>')
ICON_FACEBOOK = ('<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M24 12.073c0-6.627-5.373-12-12-12s-12 5.373-12 12c0 5.99 4.388 10.954 10.125 11.854v-8.385H7.078v-3.47h3.047V9.43c0-3.007 1.792-4.669 4.533-4.669 1.312 0 2.686.235 2.686.235v2.953H15.83c-1.491 0-1.956.925-1.956 1.874v2.25h3.328l-.532 3.47h-2.796v8.385C19.612 23.027 24 18.062 24 12.073z"/></svg>')
ICON_CALL = ('<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M6.62 10.79c1.44 2.83 3.76 5.14 6.59 6.59l2.2-2.2c.27-.27.67-.36 1.02-.24 1.12.37 2.33.57 3.57.57.55 0 1 .45 1 1V20c0 .55-.45 1-1 1-9.39 0-17-7.61-17-17 0-.55.45-1 1-1h3.5c.55 0 1 .45 1 1 0 1.25.2 2.45.57 3.57.11.35.03.74-.25 1.02l-2.2 2.2z"/></svg>')
ICON_WEB = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" '
            'stroke-linecap="round" aria-hidden="true"><circle cx="12" cy="12" r="9"/>'
            '<path d="M3 12h18M12 3c2.5 2.6 3.9 5.7 3.9 9s-1.4 6.4-3.9 9c-2.5-2.6-3.9-5.7-3.9-9S9.5 5.6 12 3z"/></svg>')
BUTTON_ICONS = {"whatsapp": ICON_WHATSAPP, "facebook": ICON_FACEBOOK,
                "call": ICON_CALL, "website": ICON_WEB}
BUTTON_LABELS = {"whatsapp": "WhatsApp", "facebook": "Facebook",
                 "call": "Call Now", "website": "Visit Website"}
BUTTON_LINK_HINTS = {"whatsapp": "01XXXXXXXXX বা wa.me/…",
                     "facebook": "https://facebook.com/…",
                     "call": "01XXXXXXXXX", "website": "https://…"}


def ad_button_type(link):
    """লিংক দেখে বোতামের ধরন: WhatsApp / Facebook / কল / ওয়েবসাইট।"""
    l = (link or "").strip().lower()
    if "wa.me" in l or "api.whatsapp.com" in l:
        return "whatsapp"
    if l.startswith("tel:"):
        return "call"
    if "facebook.com" in l or "fb.com" in l or "fb.watch" in l:
        return "facebook"
    return "website"


def ad_button_label(link):
    return BUTTON_LABELS[ad_button_type(link)]


def ad_button_icon(link):
    return BUTTON_ICONS[ad_button_type(link)]


def _digits_only(s):
    d = (s or "").replace("+", "").replace(" ", "").replace("-", "")
    d = d.replace("(", "").replace(")", "")
    return d if d.isdigit() and len(d) >= 7 else ""


def normalize_ad_link(link, btype):
    """বোতামের ধরন অনুযায়ী লিংক সাজানো: নম্বর দিলে wa.me / tel: হয়।"""
    link = (link or "").strip()
    if not link:
        return ""
    if btype == "whatsapp":
        d = _digits_only(link)
        if d:
            return "https://wa.me/" + d
        if "://" not in link:
            return "https://" + link
        return link
    if btype == "call":
        d = _digits_only(link)
        if d:
            return "tel:+" + d if link.startswith("+") else "tel:" + d
        return link
    if "://" not in link and not link.startswith("/"):
        return "https://" + link
    return link


# ---------------------------------------------------------------------------
# ডেটা স্টোর — Turso (libSQL) অথবা JSON ফাইল
# ---------------------------------------------------------------------------
# Render ফ্রি প্ল্যানে রিডিপ্লয়ে stories.json মুছে যায়, তাই লেখা/তথ্য
# রাখতে Turso ব্যবহার করা হয়। TURSO_DATABASE_URL আর TURSO_AUTH_TOKEN —
# দুটো env var-ই দেওয়া থাকলে Turso চলবে; না থাকলে আগের মতো stories.json
# চলবে (লোকালে চালানো + Render — যতদিন env var না বসে)। টোকেন/URL কোডে
# কখনো লেখা হয় না; শুধু env var থেকে পড়া হয়।
# ব্যাকআপ — তিন স্তর (মালিকের সিদ্ধান্ত ২০২৬-১২-০৫): (১) প্রতিবার জমা
# দেওয়ার সময় stories.json আর Turso — দুটোতেই একসাথে লেখা হয়
# (save_data); (২) ৫ মিনিট পর পর ব্যাকগ্রাউন্ড থ্রেড stories.json-এর
# কপি Turso-তে ঠেলে দেয় (backup_sync_to_turso); (৩) ডিপ্লয়ের আগে
# /admin/backup-now ডেকে একই সিংক হাতে চালানো হয়। সিংক কখনো খালি JSON
# দিয়ে Turso মোছে না, আর Turso-তে বেশি ডেটা থাকলে ঠেলেও না।
TURSO_DATABASE_URL = os.environ.get("TURSO_DATABASE_URL", "").strip()
TURSO_AUTH_TOKEN = os.environ.get("TURSO_AUTH_TOKEN", "").strip()
USE_TURSO = bool(TURSO_DATABASE_URL and TURSO_AUTH_TOKEN)


class TursoError(Exception):
    """Turso-র সঙ্গে কথা বলতে গিয়ে কোনো সমস্যা হলে।"""


def _empty_data():
    return {"stories": [], "next_id": 1, "ads": [], "next_ad_id": 1,
            "ad_bookings": [], "next_booking_id": 1,
            "users": [], "next_user_id": 1,
            "writer_applications": [], "next_application_id": 1,
            "letters": [], "next_letter_id": 1,
            "writer_notices": [], "next_notice_id": 1,
            "donations": [], "next_donation_id": 1,
            "withdrawals": [], "next_withdrawal_id": 1,
            "settings": {}}


# --- JSON ফাইল (আগের আচরণ, অপরিবর্তিত) --------------------------------------
def _load_json():
    if not os.path.exists(DATA_FILE):
        return _empty_data()
    try:
        with open(DATA_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        data.setdefault("stories", [])
        data.setdefault("next_id", 1)
        data.setdefault("ads", [])
        data.setdefault("next_ad_id", 1)
        data.setdefault("ad_bookings", [])
        data.setdefault("next_booking_id", 1)
        data.setdefault("users", [])
        data.setdefault("next_user_id", 1)
        data.setdefault("writer_applications", [])
        data.setdefault("next_application_id", 1)
        data.setdefault("letters", [])
        data.setdefault("next_letter_id", 1)
        data.setdefault("writer_notices", [])
        data.setdefault("next_notice_id", 1)
        data.setdefault("donations", [])
        data.setdefault("next_donation_id", 1)
        data.setdefault("settings", {})
        for u in data["users"]:
            u.setdefault("address", "")
            u.setdefault("gender", "")
            if not isinstance(u.get("samples"), list):
                try:
                    u["samples"] = json.loads(u.get("samples") or "[]")
                except (TypeError, ValueError):
                    u["samples"] = []
                if not isinstance(u["samples"], list):
                    u["samples"] = []
            u.setdefault("photo", "")
            u.setdefault("mobile", "")
            u.setdefault("nid", "")
        return data
    except (json.JSONDecodeError, OSError) as exc:
        # নষ্ট stories.json চুপচাপ খালি ডেটা হয়ে গেলে পরের সেভে সব
        # মুছে যেত — তাই লগে লেখা হয়, যাতে চোখে পড়ে।
        try:
            app.logger.error("stories.json পড়া যায়নি (%s) — খালি ডেটা দিয়ে চলছে", exc)
        except Exception:
            pass
        return _empty_data()


def _save_json(data):
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    os.replace(tmp, DATA_FILE)


# --- Turso (libSQL) — stateless HTTP pipeline API ---------------------------
# Turso-র /v2/pipeline এন্ডপয়েন্টে JSON পাঠানো হয়; নেটিভ ক্লায়েন্ট লাগে
# না, তাই Render ফ্রি প্ল্যানেও বিল্ড-ঝামেলা ছাড়াই চলে। একটাই HTTP কলে
# একাধিক স্টেটমেন্ট চালানো যায় (BEGIN … COMMIT সহ)।
_TURSO_SCHEMA = [
    "CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL)",
    "CREATE TABLE IF NOT EXISTS stories (id INTEGER PRIMARY KEY, title TEXT NOT NULL DEFAULT '', author TEXT NOT NULL DEFAULT '', genre TEXT NOT NULL DEFAULT '', cover TEXT NOT NULL DEFAULT '', pinned INTEGER NOT NULL DEFAULT 0, created TEXT NOT NULL DEFAULT '', likes INTEGER NOT NULL DEFAULT 0, views INTEGER NOT NULL DEFAULT 0, views_by_date TEXT NOT NULL DEFAULT '{}', reactions TEXT NOT NULL DEFAULT '{}', reaction_names TEXT NOT NULL DEFAULT '{}', status TEXT NOT NULL DEFAULT 'approved')",
    "CREATE TABLE IF NOT EXISTS letters (id INTEGER PRIMARY KEY, story_id INTEGER NOT NULL DEFAULT 0, writer_name TEXT NOT NULL DEFAULT '', reader_name TEXT NOT NULL DEFAULT '', text TEXT NOT NULL DEFAULT '', created TEXT NOT NULL DEFAULT '', reply TEXT NOT NULL DEFAULT '', reply_created TEXT NOT NULL DEFAULT '', reply_by TEXT NOT NULL DEFAULT '')",
    "CREATE TABLE IF NOT EXISTS writer_notices (id INTEGER PRIMARY KEY, writer_name TEXT NOT NULL DEFAULT '', type TEXT NOT NULL DEFAULT '', story_id INTEGER NOT NULL DEFAULT 0, text TEXT NOT NULL DEFAULT '', created TEXT NOT NULL DEFAULT '', read INTEGER NOT NULL DEFAULT 0)",
    "CREATE TABLE IF NOT EXISTS donations (id INTEGER PRIMARY KEY, writer_id INTEGER NOT NULL DEFAULT 0, writer_name TEXT NOT NULL DEFAULT '', donor_name TEXT NOT NULL DEFAULT '', sender_mobile TEXT NOT NULL DEFAULT '', amount REAL NOT NULL DEFAULT 0, trxid TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'pending', created TEXT NOT NULL DEFAULT '', confirmed_at TEXT NOT NULL DEFAULT '', confirmed_by TEXT NOT NULL DEFAULT '', proof_url TEXT NOT NULL DEFAULT '', proof_expires TEXT NOT NULL DEFAULT '')",
    "CREATE TABLE IF NOT EXISTS withdrawals (id INTEGER PRIMARY KEY, writer_id INTEGER NOT NULL DEFAULT 0, writer_name TEXT NOT NULL DEFAULT '', bkash TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'pending', created TEXT NOT NULL DEFAULT '', paid_at TEXT NOT NULL DEFAULT '', paid_by TEXT NOT NULL DEFAULT '', trxid TEXT NOT NULL DEFAULT '', amount REAL NOT NULL DEFAULT 0)",
    "CREATE TABLE IF NOT EXISTS chapters (story_id INTEGER NOT NULL, cid INTEGER NOT NULL, title TEXT NOT NULL DEFAULT '', text TEXT NOT NULL DEFAULT '', created TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'approved', PRIMARY KEY (story_id, cid))",
    "CREATE TABLE IF NOT EXISTS comments (story_id INTEGER NOT NULL, pos INTEGER NOT NULL, name TEXT NOT NULL DEFAULT '', text TEXT NOT NULL DEFAULT '', created TEXT NOT NULL DEFAULT '', likes INTEGER NOT NULL DEFAULT 0, role TEXT NOT NULL DEFAULT '', PRIMARY KEY (story_id, pos))",
    "CREATE TABLE IF NOT EXISTS comment_replies (story_id INTEGER NOT NULL, comment_pos INTEGER NOT NULL, pos INTEGER NOT NULL, name TEXT NOT NULL DEFAULT '', text TEXT NOT NULL DEFAULT '', created TEXT NOT NULL DEFAULT '', likes INTEGER NOT NULL DEFAULT 0, role TEXT NOT NULL DEFAULT '', PRIMARY KEY (story_id, comment_pos, pos))",
    "CREATE TABLE IF NOT EXISTS ads (id INTEGER PRIMARY KEY, title TEXT NOT NULL DEFAULT '', text TEXT NOT NULL DEFAULT '', image_url TEXT NOT NULL DEFAULT '', video_url TEXT NOT NULL DEFAULT '', link TEXT NOT NULL DEFAULT '', active INTEGER NOT NULL DEFAULT 0, created TEXT NOT NULL DEFAULT '', amount REAL NOT NULL DEFAULT 0, trxid TEXT NOT NULL DEFAULT '', days INTEGER NOT NULL DEFAULT 0, start_date TEXT NOT NULL DEFAULT '', end_date TEXT NOT NULL DEFAULT '', payer TEXT NOT NULL DEFAULT '', demo INTEGER NOT NULL DEFAULT 0)",
    "CREATE TABLE IF NOT EXISTS ad_bookings (id INTEGER PRIMARY KEY, name TEXT NOT NULL DEFAULT '', mobile TEXT NOT NULL DEFAULT '', title TEXT NOT NULL DEFAULT '', text TEXT NOT NULL DEFAULT '', image_url TEXT NOT NULL DEFAULT '', video_url TEXT NOT NULL DEFAULT '', link TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'pending', created TEXT NOT NULL DEFAULT '', amount REAL NOT NULL DEFAULT 0, trxid TEXT NOT NULL DEFAULT '', days INTEGER NOT NULL DEFAULT 0, demo INTEGER NOT NULL DEFAULT 0)",
    "CREATE TABLE IF NOT EXISTS users (id INTEGER PRIMARY KEY, username TEXT NOT NULL DEFAULT '', name TEXT NOT NULL DEFAULT '', photo TEXT NOT NULL DEFAULT '', password_hash TEXT NOT NULL DEFAULT '', mobile TEXT NOT NULL DEFAULT '', nid TEXT NOT NULL DEFAULT '', address TEXT NOT NULL DEFAULT '', samples TEXT NOT NULL DEFAULT '[]', active INTEGER NOT NULL DEFAULT 1, gender TEXT NOT NULL DEFAULT '')",
    "CREATE TABLE IF NOT EXISTS writer_applications (id INTEGER PRIMARY KEY, username TEXT NOT NULL DEFAULT '', name TEXT NOT NULL DEFAULT '', gender TEXT NOT NULL DEFAULT '', photo TEXT NOT NULL DEFAULT '', password_hash TEXT NOT NULL DEFAULT '', mobile TEXT NOT NULL DEFAULT '', nid TEXT NOT NULL DEFAULT '', address TEXT NOT NULL DEFAULT '', samples TEXT NOT NULL DEFAULT '[]', created TEXT NOT NULL DEFAULT '')",
]
_TURSO_READY = False
_TURSO_USER_GENDER = False  # users-এ gender কলাম আছে কি না (পুরনো টেবিলে ALTER-এ যোগ হয়)
_TURSO_STORY_REACTIONS = False  # stories-এ reactions কলাম আছে কি না
_TURSO_STORY_REACTION_NAMES = False  # stories-এ reaction_names কলাম আছে কি না
_TURSO_ADS_PAY = False  # ads-এ টাকার কলাম (amount/trxid/days/তারিখ/দাতা) আছে কি না
_TURSO_ADS_DEMO = False  # ads-এ demo কলাম আছে কি না
_TURSO_BOOKING_PAY = False  # ad_bookings-এ টাকার কলাম (amount/trxid/days) আছে কি না
_TURSO_BOOKING_DEMO = False  # ad_bookings-এ demo কলাম আছে কি না
_TURSO_COMMENT_ROLE = False  # comments-এ role কলাম আছে কি না
_TURSO_REPLY_ROLE = False  # comment_replies-এ role কলাম আছে কি না
_TURSO_LETTER_REPLY_BY = False  # letters-এ reply_by কলাম আছে কি না
_TURSO_STORY_STATUS = False  # stories-এ status (প্রকাশের অনুমোদন) কলাম আছে কি না
_TURSO_CHAPTER_STATUS = False  # chapters-এ status কলাম আছে কি না


def _turso_endpoint():
    """libsql:// হোস্ট → https://হোস্ট/v2/pipeline (http(s):// ও চলবে)।"""
    url = TURSO_DATABASE_URL.strip().rstrip("/")
    for scheme in ("libsql://", "https://", "http://"):
        if url.startswith(scheme):
            host = url[len(scheme):]
            proto = "http" if scheme == "http://" else "https"
            return "%s://%s/v2/pipeline" % (proto, host)
    return "https://" + url + "/v2/pipeline"


def _turso_from_value(v):
    t = v.get("type")
    if t == "null":
        return None
    if t == "integer":
        return int(v["value"])
    if t == "float":
        return float(v["value"])
    if t == "blob":
        return v["value"]
    return v.get("value")


def _turso_to_arg(v):
    if v is None:
        return {"type": "null"}
    if isinstance(v, bool):
        return {"type": "integer", "value": "1" if v else "0"}
    if isinstance(v, int):
        return {"type": "integer", "value": str(v)}
    if isinstance(v, float):
        return {"type": "float", "value": v}
    return {"type": "text", "value": str(v)}


def _turso_pipeline(requests_list, timeout=20):
    """একটাই HTTP কলে একাধিক স্টেটমেন্ট চালায়; execute-র ফল ফেরত দেয়।"""
    payload = {"requests": list(requests_list) + [{"type": "close"}]}
    try:
        resp = requests.post(
            _turso_endpoint(), json=payload, timeout=timeout,
            headers={"Authorization": "Bearer " + TURSO_AUTH_TOKEN,
                     "Content-Type": "application/json"},
        )
    except requests.RequestException as exc:
        raise TursoError("Turso-তে পৌঁছানো যায়নি: " + str(exc))
    if resp.status_code != 200:
        raise TursoError("Turso HTTP %s: %s" % (resp.status_code, resp.text[:200]))
    try:
        body = resp.json()
    except ValueError:
        raise TursoError("Turso থেকে অচেনা জবাব এসেছে")
    if body.get("error"):
        err = body["error"]
        raise TursoError("Turso: " + str(err.get("message", err) if isinstance(err, dict) else err))
    out = []
    for item in body.get("results", [])[:-1]:  # শেষটা close-র জবাব
        if item.get("type") == "error":
            err = item.get("error", {})
            raise TursoError("Turso: " + str(err.get("message", err) if isinstance(err, dict) else err))
        res = item.get("response", {})
        if res.get("type") == "execute":
            result = res.get("result", {})
            cols = [c["name"] for c in result.get("cols", [])]
            rows = [[_turso_from_value(v) for v in row] for row in result.get("rows", [])]
            out.append({"cols": cols, "rows": rows,
                        "affected": result.get("affected_row_count", 0)})
        else:
            out.append(None)
    return out


def _turso_exec(sql, args=()):
    req = {"type": "execute",
           "stmt": {"sql": sql, "args": [_turso_to_arg(a) for a in args]}}
    return _turso_pipeline([req])[0]


def _turso_query(sql, args=()):
    res = _turso_exec(sql, args)
    return [dict(zip(res["cols"], row)) for row in res["rows"]]


def _reactions_of(s):
    """গল্পের প্রতিক্রিয়া — love/like/sad/haha সংখ্যা। পুরনো গল্পে শুধু likes
    আছে, সেটাই like-এ ধরা হয়; মোট likes = সবগুলোর যোগফল।"""
    r = s.get("reactions") or {}
    if not isinstance(r, dict):
        r = {}
    try:
        like = int(r.get("like", 0) or 0)
        love = int(r.get("love", 0) or 0)
        sad = int(r.get("sad", 0) or 0)
        haha = int(r.get("haha", 0) or 0)
        angry = int(r.get("angry", 0) or 0)
    except (TypeError, ValueError):
        like, love, sad, haha, angry = 0, 0, 0, 0, 0
    if like == 0 and love == 0 and sad == 0 and haha == 0 and angry == 0:
        like = int(s.get("likes", 0) or 0)
    return {"like": like, "love": love, "sad": sad, "haha": haha, "angry": angry}


def _total_reactions(s):
    """একটা গল্পের মোট প্রতিক্রিয়া — Love+Like+Sad+Haha-এর যোগফল।
    পুরনো গল্পে শুধু likes থাকলে সেটাই। গেটওয়ে, ড্যাশবোর্ড, আয়ের
    হিসাব — সব জায়গায় এই একটাই সংখ্যা দেখায়, যাতে কোনো পাতায়
    সংখ্যা না মেলে না (likes ঘরে পুরনো যোগফল থাকতে পারে)।"""
    return sum(_reactions_of(s).values())


def _reaction_names_of(s):
    """কে কোন প্রতিক্রিয়া দিয়েছে — নামের তালিকা, ধরন অনুযায়ী।
    আগে শুধু সংখ্যা জমত, নাম জমত না — তাই পুরনো প্রতিক্রিয়ার
    নাম নেই, শুধু সংখ্যাই দেখায়; নতুন প্রতিক্রিয়া থেকে নাম জমে।
    নাম কখনো বানানো হয় না — যা জমা আছে, শুধু তাই দেখায়।"""
    r = s.get("reaction_names") or {}
    if not isinstance(r, dict):
        r = {}
    out = {}
    for _k in ("love", "like", "sad", "haha", "angry"):
        _v = r.get(_k) or []
        if not isinstance(_v, list):
            _v = []
        out[_k] = [_rn_display(x) for x in _v if _rn_display(x)]
    return out


def _rn_key(entry):
    """reaction_names-এর এন্ট্রি থেকে ডিডুপ চাবি — পুরনো সাদা নামও চলে।"""
    e = str(entry or "").strip()
    if e.startswith("n:") or e.startswith("r:"):
        return e
    return "n:" + e if e else ""


def _rn_display(entry):
    """কে কী দিয়েছে — দেখানোর নাম। বেনামে পাঠকের চাবি (r:…) দেখায় না।"""
    e = str(entry or "").strip()
    if e.startswith("n:"):
        return e[2:]
    if e.startswith("r:"):
        return ""
    return e


def _reaction_key_present(s, kind, key):
    rn = s.get("reaction_names") or {}
    if not isinstance(rn, dict):
        return False
    v = rn.get(kind) or []
    if not isinstance(v, list):
        return False
    return key in [_rn_key(x) for x in v if str(x).strip()]


def _apply_reaction(s, kind, key):
    """প্রতিক্রিয়া বসানো (set) — একই চাবি এক গল্পে একটাই প্রতিক্রিয়া
    রাখতে পারে; আগের ধরন থাকলে সরে নতুনটায় যায়; kind খালি হলে শুধু
    সরিয়ে নেওয়া হয়। ফেরত: নতুন reactions dict।"""
    kinds = ("love", "like", "sad", "haha", "angry")  # পুরনো লাভ সংখ্যা মোটে থাকে
    new_kinds = ("like", "sad", "haha", "angry")  # ব্যাচ ১৮: নতুন লাভ দেওয়া যায় না
    r = _reactions_of(s)
    rn = s.get("reaction_names") or {}
    if not isinstance(rn, dict):
        rn = {}
    for _k in kinds:
        _v = rn.get(_k) or []
        rn[_k] = [_rn_key(x) for x in _v if str(x).strip()] if isinstance(_v, list) else []
    for _k in kinds:
        while key in rn[_k]:
            rn[_k].remove(key)
            r[_k] = max(0, int(r.get(_k, 0) or 0) - 1)
    if kind in new_kinds:
        rn[kind].append(key)
        r[kind] = int(r.get(kind, 0) or 0) + 1
    s["reactions"] = {k: int(r.get(k, 0) or 0) for k in kinds}
    s["reaction_names"] = rn
    s["likes"] = sum(s["reactions"].values())
    return s["reactions"]


def _reactor_name():
    """প্রতিক্রিয়া যে দিল তার নাম — লগইন থাকলে সেশনের নাম
    (অ্যাডমিনের "অ্যাডমিন"), না থাকলে বেনামে।"""
    u = session_user()
    name = (u.get("name", "") or "").strip() if u else ""
    return name or "বেনামে"


def _turso_ensure_ready():
    """টেবিল বানানো + প্রথমবার stories.json থেকে মাইগ্রেশন — প্রসেসে একবার।"""
    global _TURSO_READY, _TURSO_USER_GENDER, _TURSO_STORY_REACTIONS, _TURSO_STORY_REACTION_NAMES, _TURSO_ADS_PAY, _TURSO_ADS_DEMO, _TURSO_BOOKING_PAY, _TURSO_BOOKING_DEMO, _TURSO_COMMENT_ROLE, _TURSO_REPLY_ROLE, _TURSO_LETTER_REPLY_BY, _TURSO_STORY_STATUS, _TURSO_CHAPTER_STATUS
    if _TURSO_READY:
        return
    reqs = [{"type": "execute", "stmt": {"sql": sql}} for sql in _TURSO_SCHEMA]
    _turso_pipeline(reqs)
    # gender কলাম: নতুন টেবিলে স্কিমাতেই আছে; পুরনো টেবিলে ALTER করে যোগ করি।
    # কলাম আগেই থাকলে ALTER ভুল দেবে — সেটা ধরা হয়, তারপর PRAGMA দিয়ে
    # আসল অবস্থা দেখে নেওয়া হয়।
    try:
        _turso_exec("ALTER TABLE users ADD COLUMN gender TEXT NOT NULL DEFAULT ''")
    except TursoError:
        pass
    for _sql in ("ALTER TABLE stories ADD COLUMN views INTEGER NOT NULL DEFAULT 0",
                "ALTER TABLE stories ADD COLUMN views_by_date TEXT NOT NULL DEFAULT '{}'",
                "ALTER TABLE stories ADD COLUMN reactions TEXT NOT NULL DEFAULT '{}'",
                "ALTER TABLE stories ADD COLUMN reaction_names TEXT NOT NULL DEFAULT '{}'",
                "ALTER TABLE ads ADD COLUMN amount REAL NOT NULL DEFAULT 0",
                "ALTER TABLE ads ADD COLUMN trxid TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE ads ADD COLUMN days INTEGER NOT NULL DEFAULT 0",
                "ALTER TABLE ads ADD COLUMN start_date TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE ads ADD COLUMN end_date TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE ads ADD COLUMN payer TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE ads ADD COLUMN demo INTEGER NOT NULL DEFAULT 0",
                "ALTER TABLE ad_bookings ADD COLUMN amount REAL NOT NULL DEFAULT 0",
                "ALTER TABLE ad_bookings ADD COLUMN trxid TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE ad_bookings ADD COLUMN days INTEGER NOT NULL DEFAULT 0",
                "ALTER TABLE ad_bookings ADD COLUMN demo INTEGER NOT NULL DEFAULT 0",
                "ALTER TABLE comments ADD COLUMN role TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE comment_replies ADD COLUMN role TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE letters ADD COLUMN reply_by TEXT NOT NULL DEFAULT ''",
                "ALTER TABLE stories ADD COLUMN status TEXT NOT NULL DEFAULT 'approved'",
                "ALTER TABLE chapters ADD COLUMN status TEXT NOT NULL DEFAULT 'approved'"):
        try:
            _turso_exec(_sql)
        except TursoError:
            pass
    try:
        cols = _turso_query("PRAGMA table_info(users)")
        _TURSO_USER_GENDER = any(c.get("name") == "gender" for c in cols)
        cols = _turso_query("PRAGMA table_info(stories)")
        _TURSO_STORY_REACTIONS = any(c.get("name") == "reactions" for c in cols)
        _TURSO_STORY_REACTION_NAMES = any(c.get("name") == "reaction_names" for c in cols)
        _TURSO_STORY_STATUS = any(c.get("name") == "status" for c in cols)
        cols = _turso_query("PRAGMA table_info(chapters)")
        _TURSO_CHAPTER_STATUS = any(c.get("name") == "status" for c in cols)
        cols = _turso_query("PRAGMA table_info(ads)")
        _TURSO_ADS_PAY = any(c.get("name") == "trxid" for c in cols)
        _TURSO_ADS_DEMO = any(c.get("name") == "demo" for c in cols)
        cols = _turso_query("PRAGMA table_info(ad_bookings)")
        _TURSO_BOOKING_PAY = any(c.get("name") == "trxid" for c in cols)
        _TURSO_BOOKING_DEMO = any(c.get("name") == "demo" for c in cols)
        cols = _turso_query("PRAGMA table_info(comments)")
        _TURSO_COMMENT_ROLE = any(c.get("name") == "role" for c in cols)
        cols = _turso_query("PRAGMA table_info(comment_replies)")
        _TURSO_REPLY_ROLE = any(c.get("name") == "role" for c in cols)
        cols = _turso_query("PRAGMA table_info(letters)")
        _TURSO_LETTER_REPLY_BY = any(c.get("name") == "reply_by" for c in cols)
    except TursoError:
        _TURSO_USER_GENDER = False
    _TURSO_READY = True
    _turso_maybe_migrate()


def _turso_maybe_migrate():
    """প্রথমবার Turso ব্যবহারের সময় stories.json-এর লেখা Turso-তে তোলা।"""
    rows = _turso_query("SELECT value FROM meta WHERE key = 'migrated_from_json'")
    if rows:
        return
    data = _load_json()
    if data.get("stories") or data.get("ads"):
        _turso_save(data)
    _turso_exec("INSERT OR REPLACE INTO meta (key, value) VALUES ('migrated_from_json', '1')")


def _turso_load():
    _turso_ensure_ready()
    results = _turso_pipeline([
        {"type": "execute", "stmt": {"sql": "SELECT id, title, author, genre, cover, pinned, created, likes, views, views_by_date" + (", reactions" if _TURSO_STORY_REACTIONS else "") + (", reaction_names" if _TURSO_STORY_REACTION_NAMES else "") + (", status" if _TURSO_STORY_STATUS else "") + " FROM stories ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT story_id, cid, title, text, created" + (", status" if _TURSO_CHAPTER_STATUS else "") + " FROM chapters ORDER BY story_id, cid"}},
        {"type": "execute", "stmt": {"sql": "SELECT story_id, pos, name, text, created, likes" + (", role" if _TURSO_COMMENT_ROLE else "") + " FROM comments ORDER BY story_id, pos"}},
        {"type": "execute", "stmt": {"sql": "SELECT story_id, comment_pos, pos, name, text, created, likes" + (", role" if _TURSO_REPLY_ROLE else "") + " FROM comment_replies ORDER BY story_id, comment_pos, pos"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, title, text, image_url, video_url, link, active, created" + (", amount, trxid, days, start_date, end_date, payer" if _TURSO_ADS_PAY else "") + (", demo" if _TURSO_ADS_DEMO else "") + " FROM ads ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, name, mobile, title, text, image_url, video_url, link, status, created" + (", amount, trxid, days" if _TURSO_BOOKING_PAY else "") + (", demo" if _TURSO_BOOKING_DEMO else "") + " FROM ad_bookings ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, username, name, photo, password_hash, mobile, nid, address, samples, active" + (", gender" if _TURSO_USER_GENDER else "") + " FROM users ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, username, name, gender, photo, password_hash, mobile, nid, address, samples, created FROM writer_applications ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, story_id, writer_name, reader_name, text, created, reply, reply_created" + (", reply_by" if _TURSO_LETTER_REPLY_BY else "") + " FROM letters ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT key, value FROM meta"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, writer_name, type, story_id, text, created, read FROM writer_notices ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, writer_id, writer_name, donor_name, sender_mobile, amount, trxid, status, created, confirmed_at, confirmed_by, proof_url, proof_expires FROM donations ORDER BY id"}},
        {"type": "execute", "stmt": {"sql": "SELECT id, writer_id, writer_name, bkash, status, created, paid_at, paid_by, trxid, amount FROM withdrawals ORDER BY id"}},
    ])
    data = _empty_data()
    by_story = {}
    for row in results[0]["rows"]:
        story = {
            "id": row[0], "title": row[1] or "", "author": row[2] or "",
            "genre": row[3] or "", "cover": row[4] or "",
            "pinned": bool(row[5]), "created": row[6] or "",
            "likes": row[7] or 0, "views": row[8] or 0,
            "views_by_date": json.loads(row[9] or "{}") if isinstance(row[9], str) else {},
            "chapters": [], "comments": [],
        }
        data["stories"].append(story)
        by_story[story["id"]] = story
        if _TURSO_STORY_REACTIONS and len(row) > 10 and row[10]:
            try:
                _r = json.loads(row[10])
                if isinstance(_r, dict):
                    story["reactions"] = _r
            except (TypeError, ValueError):
                pass
        story["reactions"] = _reactions_of(story)
        if _TURSO_STORY_REACTION_NAMES and len(row) > 11 and row[11]:
            try:
                _rn = json.loads(row[11])
                if isinstance(_rn, dict):
                    story["reaction_names"] = _rn
            except (TypeError, ValueError):
                pass
        story["reaction_names"] = _reaction_names_of(story)
        _si = 10 + (1 if _TURSO_STORY_REACTIONS else 0) + (1 if _TURSO_STORY_REACTION_NAMES else 0)
        story["status"] = (row[_si] or "approved") if (_TURSO_STORY_STATUS and len(row) > _si) else "approved"
    for row in results[1]["rows"]:
        s = by_story.get(row[0])
        if s is not None:
            s["chapters"].append({"id": row[1], "title": row[2] or "",
                                  "text": row[3] or "", "created": row[4] or "",
                                  "status": (row[5] or "approved") if len(row) > 5 else "approved"})
    for row in results[2]["rows"]:
        s = by_story.get(row[0])
        if s is not None:
            s["comments"].append({"name": row[2] or "", "text": row[3] or "",
                                  "created": row[4] or "", "likes": row[5] or 0,
                                  "role": (row[6] or "") if len(row) > 6 else "",
                                  "replies": []})
    for row in results[3]["rows"]:
        s = by_story.get(row[0])
        if s is not None and 0 <= row[1] < len(s["comments"]):
            s["comments"][row[1]].setdefault("replies", []).append(
                {"name": row[3] or "", "text": row[4] or "",
                 "created": row[5] or "", "likes": row[6] or 0,
                 "role": (row[7] or "") if len(row) > 7 else ""})
    for row in results[4]["rows"]:
        data["ads"].append({
            "id": row[0], "title": row[1] or "", "text": row[2] or "",
            "image_url": row[3] or "", "video_url": row[4] or "",
            "link": row[5] or "", "active": bool(row[6]),
            "created": row[7] or "",
            "amount": float(row[8] or 0) if len(row) > 8 else 0.0,
            "trxid": (row[9] or "") if len(row) > 9 else "",
            "days": int(row[10] or 0) if len(row) > 10 else 0,
            "start_date": (row[11] or "") if len(row) > 11 else "",
            "end_date": (row[12] or "") if len(row) > 12 else "",
            "payer": (row[13] or "") if len(row) > 13 else "",
            "demo": bool(row[8 + (6 if _TURSO_ADS_PAY else 0)])
                    if len(row) > 8 + (6 if _TURSO_ADS_PAY else 0) else False,
        })
    for row in results[5]["rows"]:
        data["ad_bookings"].append({
            "id": row[0], "name": row[1] or "", "mobile": row[2] or "",
            "title": row[3] or "", "text": row[4] or "",
            "image_url": row[5] or "", "video_url": row[6] or "",
            "link": row[7] or "", "status": row[8] or "pending",
            "created": row[9] or "",
            "amount": float(row[10] or 0) if len(row) > 10 else 0.0,
            "trxid": (row[11] or "") if len(row) > 11 else "",
            "days": int(row[12] or 0) if len(row) > 12 else 0,
            "demo": bool(row[10 + (3 if _TURSO_BOOKING_PAY else 0)])
                    if len(row) > 10 + (3 if _TURSO_BOOKING_PAY else 0) else False,
        })
    for row in results[6]["rows"]:
        try:
            samples = json.loads(row[8] or "[]")
            if not isinstance(samples, list):
                samples = []
        except (TypeError, ValueError):
            samples = []
        data["users"].append({
            "id": row[0], "username": row[1] or "", "name": row[2] or "",
            "photo": row[3] or "", "password_hash": row[4] or "",
            "mobile": row[5] or "", "nid": row[6] or "",
            "address": row[7] or "", "samples": samples,
            "active": bool(row[9]),
            "gender": (row[10] or "") if len(row) > 10 else "",
        })
        if data["users"][-1]["id"] >= data["next_user_id"]:
            data["next_user_id"] = data["users"][-1]["id"] + 1
    for row in results[7]["rows"]:
        try:
            samples = json.loads(row[9] or "[]")
            if not isinstance(samples, list):
                samples = []
        except (TypeError, ValueError):
            samples = []
        data["writer_applications"].append({
            "id": row[0], "username": row[1] or "", "name": row[2] or "",
            "gender": row[3] or "", "photo": row[4] or "",
            "password_hash": row[5] or "", "mobile": row[6] or "",
            "nid": row[7] or "", "address": row[8] or "",
            "samples": samples, "created": row[10] or "",
        })
        if data["writer_applications"][-1]["id"] >= data["next_application_id"]:
            data["next_application_id"] = data["writer_applications"][-1]["id"] + 1
    for row in results[8]["rows"]:
        data["letters"].append({
            "id": row[0], "story_id": row[1], "writer_name": row[2] or "",
            "reader_name": row[3] or "", "text": row[4] or "",
            "created": row[5] or "", "reply": row[6] or "",
            "reply_created": row[7] or "",
            "reply_by": (row[8] or "") if _TURSO_LETTER_REPLY_BY else "",
        })
        if data["letters"][-1]["id"] >= data["next_letter_id"]:
            data["next_letter_id"] = data["letters"][-1]["id"] + 1
    for row in results[10]["rows"]:
        data["writer_notices"].append({
            "id": row[0], "writer_name": row[1] or "", "type": row[2] or "",
            "story_id": row[3] or 0, "text": row[4] or "",
            "created": row[5] or "", "read": bool(row[6]),
        })
        if data["writer_notices"][-1]["id"] >= data["next_notice_id"]:
            data["next_notice_id"] = data["writer_notices"][-1]["id"] + 1
    for row in results[11]["rows"]:
        data["donations"].append({
            "id": row[0], "writer_id": row[1] or 0, "writer_name": row[2] or "",
            "donor_name": row[3] or "", "sender_mobile": row[4] or "",
            "amount": float(row[5] or 0), "trxid": row[6] or "",
            "status": row[7] or "pending", "created": row[8] or "",
            "confirmed_at": row[9] or "", "confirmed_by": row[10] or "",
            "proof_url": row[11] or "", "proof_expires": row[12] or "",
        })
        if data["donations"][-1]["id"] >= data["next_donation_id"]:
            data["next_donation_id"] = data["donations"][-1]["id"] + 1
    for row in results[12]["rows"]:
        data["withdrawals"].append({
            "id": row[0], "writer_id": row[1] or 0, "writer_name": row[2] or "",
            "bkash": row[3] or "", "status": row[4] or "pending", "created": row[5] or "",
            "paid_at": row[6] or "", "paid_by": row[7] or "", "trxid": row[8] or "",
            "amount": float(row[9] or 0),
        })
        if data["withdrawals"][-1]["id"] >= data["next_withdrawal_id"]:
            data["next_withdrawal_id"] = data["withdrawals"][-1]["id"] + 1
    for row in results[9]["rows"]:
        if row[0] == "next_id":
            try:
                data["next_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_ad_id":
            try:
                data["next_ad_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_booking_id":
            try:
                data["next_booking_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_user_id":
            try:
                data["next_user_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_application_id":
            try:
                data["next_application_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_letter_id":
            try:
                data["next_letter_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_notice_id":
            try:
                data["next_notice_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_donation_id":
            try:
                data["next_donation_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "next_withdrawal_id":
            try:
                data["next_withdrawal_id"] = int(row[1])
            except (TypeError, ValueError):
                pass
        elif row[0] == "settings":
            try:
                data["settings"] = json.loads(row[1] or "{}")
            except (TypeError, ValueError):
                pass
    return data


def _turso_save(data):
    """পুরো ডেটা এক ট্রানজাকশনে Turso-তে লেখে (আগের সারিগুলো বদলে দেয়)।"""
    _turso_ensure_ready()

    def ex(sql, args=()):
        return {"type": "execute",
                "stmt": {"sql": sql, "args": [_turso_to_arg(a) for a in args]}}

    reqs = [ex("BEGIN")]
    for sql in ("DELETE FROM comment_replies", "DELETE FROM comments", "DELETE FROM chapters",
                "DELETE FROM stories", "DELETE FROM ads", "DELETE FROM ad_bookings",
                "DELETE FROM users", "DELETE FROM writer_applications", "DELETE FROM letters",
                "DELETE FROM writer_notices", "DELETE FROM donations", "DELETE FROM withdrawals"):
        reqs.append(ex(sql))
    for s in data.get("stories", []):
        _scols = ["id", "title", "author", "genre", "cover", "pinned", "created", "likes", "views", "views_by_date"]
        _svals = [s["id"], s.get("title", ""), s.get("author", ""), s.get("genre", ""),
                  s.get("cover", ""), 1 if s.get("pinned") else 0,
                  s.get("created", ""), _total_reactions(s), s.get("views", 0),
                  json.dumps(s.get("views_by_date") or {}, ensure_ascii=False)]
        if _TURSO_STORY_REACTIONS:
            _scols.append("reactions")
            _svals.append(json.dumps(_reactions_of(s), ensure_ascii=False))
        if _TURSO_STORY_REACTION_NAMES:
            _scols.append("reaction_names")
            _svals.append(json.dumps(_reaction_names_of(s), ensure_ascii=False))
        if _TURSO_STORY_STATUS:
            _scols.append("status")
            _svals.append(_story_status(s))
        reqs.append(ex(
            "INSERT INTO stories (%s) VALUES (%s)"
            % (", ".join(_scols), ", ".join("?" * len(_scols))),
            tuple(_svals)))
        for ch in s.get("chapters", []):
            if _TURSO_CHAPTER_STATUS:
                reqs.append(ex(
                    "INSERT INTO chapters (story_id, cid, title, text, created, status)"
                    " VALUES (?, ?, ?, ?, ?, ?)",
                    (s["id"], ch.get("id", 0), ch.get("title", ""),
                     ch.get("text", ""), ch.get("created", ""),
                     _chapter_status(ch))))
            else:
                reqs.append(ex(
                    "INSERT INTO chapters (story_id, cid, title, text, created)"
                    " VALUES (?, ?, ?, ?, ?)",
                    (s["id"], ch.get("id", 0), ch.get("title", ""),
                     ch.get("text", ""), ch.get("created", ""))))
        for pos, c in enumerate(s.get("comments", [])):
            _ccols = ["story_id", "pos", "name", "text", "created", "likes"]
            _cvals = [s["id"], pos, c.get("name", ""), c.get("text", ""),
                      c.get("created", ""), c.get("likes", 0)]
            if _TURSO_COMMENT_ROLE:
                _ccols.append("role")
                _cvals.append(c.get("role", "") or "")
            reqs.append(ex(
                "INSERT INTO comments (%s) VALUES (%s)"
                % (", ".join(_ccols), ", ".join("?" * len(_ccols))),
                tuple(_cvals)))
            for rpos, r in enumerate(c.get("replies", [])):
                _rcols = ["story_id", "comment_pos", "pos", "name", "text", "created", "likes"]
                _rvals = [s["id"], pos, rpos, r.get("name", ""), r.get("text", ""),
                          r.get("created", ""), r.get("likes", 0)]
                if _TURSO_REPLY_ROLE:
                    _rcols.append("role")
                    _rvals.append(r.get("role", "") or "")
                reqs.append(ex(
                    "INSERT INTO comment_replies (%s) VALUES (%s)"
                    % (", ".join(_rcols), ", ".join("?" * len(_rcols))),
                    tuple(_rvals)))
    for a in data.get("ads", []):
        _acols = ["id", "title", "text", "image_url", "video_url", "link", "active", "created"]
        _avals = [a["id"], a.get("title", ""), a.get("text", ""), a.get("image_url", ""),
                  a.get("video_url", ""), a.get("link", ""), 1 if a.get("active") else 0,
                  a.get("created", "")]
        if _TURSO_ADS_PAY:
            _acols += ["amount", "trxid", "days", "start_date", "end_date", "payer"]
            _avals += [float(a.get("amount") or 0), a.get("trxid", "") or "",
                       int(a.get("days") or 0), a.get("start_date", "") or "",
                       a.get("end_date", "") or "", a.get("payer", "") or ""]
        if _TURSO_ADS_DEMO:
            _acols += ["demo"]
            _avals += [1 if a.get("demo") else 0]
        reqs.append(ex(
            "INSERT INTO ads (%s) VALUES (%s)"
            % (", ".join(_acols), ", ".join("?" * len(_acols))),
            tuple(_avals)))
    for b in data.get("ad_bookings", []):
        _bcols = ["id", "name", "mobile", "title", "text", "image_url", "video_url", "link", "status", "created"]
        _bvals = [b["id"], b.get("name", ""), b.get("mobile", ""), b.get("title", ""),
                  b.get("text", ""), b.get("image_url", ""), b.get("video_url", ""),
                  b.get("link", ""), b.get("status", "pending"), b.get("created", "")]
        if _TURSO_BOOKING_PAY:
            _bcols += ["amount", "trxid", "days"]
            _bvals += [float(b.get("amount") or 0), b.get("trxid", "") or "",
                       int(b.get("days") or 0)]
        if _TURSO_BOOKING_DEMO:
            _bcols += ["demo"]
            _bvals += [1 if b.get("demo") else 0]
        reqs.append(ex(
            "INSERT INTO ad_bookings (%s) VALUES (%s)"
            % (", ".join(_bcols), ", ".join("?" * len(_bcols))),
            tuple(_bvals)))
    for u in data.get("users", []):
        cols = ["id", "username", "name", "photo", "password_hash",
                "mobile", "nid", "address", "samples", "active"]
        vals = [u["id"], u.get("username", ""), u.get("name", ""), u.get("photo", ""),
                u.get("password_hash", ""), u.get("mobile", ""), u.get("nid", ""),
                u.get("address", ""),
                json.dumps([s for s in (u.get("samples") or []) if str(s).strip()], ensure_ascii=False),
                1 if u.get("active", True) else 0]
        if _TURSO_USER_GENDER:
            cols.append("gender")
            vals.append(u.get("gender", ""))
        reqs.append(ex(
            "INSERT INTO users (%s) VALUES (%s)"
            % (", ".join(cols), ", ".join("?" * len(cols))),
            tuple(vals)))
    for a in data.get("writer_applications", []):
        reqs.append(ex(
            "INSERT INTO writer_applications (id, username, name, gender, photo, password_hash, mobile, nid, address, samples, created)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (a["id"], a.get("username", ""), a.get("name", ""), a.get("gender", ""),
             a.get("photo", ""), a.get("password_hash", ""), a.get("mobile", ""),
             a.get("nid", ""), a.get("address", ""),
             json.dumps([s for s in (a.get("samples") or []) if str(s).strip()], ensure_ascii=False),
             a.get("created", ""))))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_id', ?)",
                   (str(data.get("next_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_ad_id', ?)",
                   (str(data.get("next_ad_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_booking_id', ?)",
                   (str(data.get("next_booking_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_user_id', ?)",
                   (str(data.get("next_user_id", 1)),)))
    for lt in data.get("letters", []):
        reqs.append(ex(
            "INSERT INTO letters (id, story_id, writer_name, reader_name, text, created, reply, reply_created, reply_by)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (lt["id"], lt.get("story_id", 0), lt.get("writer_name", ""),
             lt.get("reader_name", ""), lt.get("text", ""), lt.get("created", ""),
             lt.get("reply", ""), lt.get("reply_created", ""),
             lt.get("reply_by", ""))))
    for nt in data.get("writer_notices", []):
        reqs.append(ex(
            "INSERT INTO writer_notices (id, writer_name, type, story_id, text, created, read)"
            " VALUES (?, ?, ?, ?, ?, ?, ?)",
            (nt["id"], nt.get("writer_name", ""), nt.get("type", ""),
             nt.get("story_id", 0), nt.get("text", ""), nt.get("created", ""),
             1 if nt.get("read") else 0)))
    for dn in data.get("donations", []):
        reqs.append(ex(
            "INSERT INTO donations (id, writer_id, writer_name, donor_name, sender_mobile, amount, trxid, status, created, confirmed_at, confirmed_by, proof_url, proof_expires)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (dn["id"], int(dn.get("writer_id") or 0), dn.get("writer_name", ""),
             dn.get("donor_name", ""), dn.get("sender_mobile", ""),
             float(dn.get("amount") or 0), dn.get("trxid", "") or "",
             dn.get("status", "pending"), dn.get("created", ""),
             dn.get("confirmed_at", "") or "", dn.get("confirmed_by", "") or "",
             dn.get("proof_url", "") or "", dn.get("proof_expires", "") or "")))
    for w in data.get("withdrawals", []):
        reqs.append(ex(
            "INSERT INTO withdrawals (id, writer_id, writer_name, bkash, status, created, paid_at, paid_by, trxid, amount)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (w["id"], int(w.get("writer_id") or 0), w.get("writer_name", ""),
             w.get("bkash", "") or "", w.get("status", "pending"), w.get("created", ""),
             w.get("paid_at", "") or "", w.get("paid_by", "") or "",
             w.get("trxid", "") or "", float(w.get("amount") or 0))))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_notice_id', ?)",
                   (str(data.get("next_notice_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_application_id', ?)",
                   (str(data.get("next_application_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_letter_id', ?)",
                   (str(data.get("next_letter_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_donation_id', ?)",
                   (str(data.get("next_donation_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('next_withdrawal_id', ?)",
                   (str(data.get("next_withdrawal_id", 1)),)))
    reqs.append(ex("INSERT OR REPLACE INTO meta (key, value) VALUES ('settings', ?)",
                   (json.dumps(data.get("settings", {}), ensure_ascii=False),)))
    reqs.append(ex("COMMIT"))
    try:
        _turso_pipeline(reqs)
    except TursoError:
        try:
            _turso_pipeline([ex("ROLLBACK")])
        except TursoError:
            pass
        raise


# --- বাইরের মুখ: load_data / save_data — রুটগুলো এগুলোই ব্যবহার করে --------
def _attach_author_photos(data):
    """গল্পের লেখকের ছবি (লেখকের প্রোফাইল থেকে) গল্পের সঙ্গে জুড়ে দেয় —
    গেটওয়ে লেখকের প্রোফাইলে ছবি দেখাতে এই author_photo-ই পড়ে। ডেটা
    ফাইলে/টেবিলে এটা জমা হয় না — প্রতিবার লোডে নতুন করে জোড়া লাগে।"""
    by_name = {}
    for u in data.get("users", []):
        if (u.get("name") or "").strip() and (u.get("photo") or "").strip():
            by_name[u["name"].strip()] = u["photo"].strip()
    for s in data.get("stories", []):
        photo = by_name.get((s.get("author") or "").strip())
        if photo:
            s["author_photo"] = photo
        else:
            s.pop("author_photo", None)


class DataUnavailable(Exception):
    """Turso সাড়া দেয়নি আর লোকাল ফলব্যাকও খালি — ডেটা এখন পাওয়া
    যাচ্ছে না। এটা ভুল পাসওয়ার্ড নয়, সাময়িক সমস্যা; তাই লগইন
    এটাকে 'ইমেইল বা পাসওয়ার্ড ঠিক নয়' বলে দেখাবে না।"""


def _data_is_empty(data):
    """ফলব্যাক ডেটা আসলেই খালি কি না — ব্যবহারকারী, গল্প আর সেটিংস
    তিনটেই ফাঁকা হলে খালি ধরা হয় (Render-এ stories.json রিডিপ্লয়ে
    মুছে যায় বলে ফলব্যাক এভাবেই খালি হয়ে যায়)।"""
    return (not (data.get("users") or [])
            and not (data.get("stories") or [])
            and not (data.get("settings") or {}))


# শেষ ভালো ডেটা — Turso থেকে ভালোভাবে পড়া গেলে প্রতিবার তাজা করে
# রাখা হয়। Turso মাঝে মাঝে সাড়া না দিলে load_data() প্রথমে এখান
# থেকেই দেয়, যাতে ফলব্যাক কখনো খালি না থাকে। প্রতি ওয়ার্কারের
# নিজের কপি থাকে (gunicorn ওয়ার্কার আলাদা প্রসেস)।
_LAST_GOOD_DATA = None


def load_data():
    """Turso থাকলে Turso থেকে, না থাকলে শেষ ভালো ডেটা, তারপর
    stories.json থেকে — একই আকারে। Turso মাঝে মাঝে সাড়া দেয় না
    (ফ্রি টিয়ার/নেটওয়ার্ক) — তখন লোকাল ফলব্যাকই ভরসা।
    save_data JSON-এ আগেই লেখে, তাই JSON কখনো Turso-র চেয়ে পেছনে
    থাকে না। Turso-ও নেই আর ফলব্যাকও খালি হলে (যেমন রিডিপ্লয়ের পর
    stories.json মুছে গেলে) খালি ডেটা ফেরত দেওয়া হয় না —
    DataUnavailable ওঠে, যাতে লগইন ভুল পাসওয়ার্ড না দেখায়।"""
    global _LAST_GOOD_DATA
    if USE_TURSO:
        try:
            data = _turso_load()
        except Exception as exc:
            app.logger.warning("Turso পড়া যায়নি, লোকাল ফলব্যাক ব্যবহার হচ্ছে (%s)", exc)
            if _LAST_GOOD_DATA is not None:
                data = copy.deepcopy(_LAST_GOOD_DATA)
            else:
                data = _load_json()
            if _data_is_empty(data):
                raise DataUnavailable("Turso বন্ধ, ফলব্যাক খালি")
        else:
            _LAST_GOOD_DATA = copy.deepcopy(data)
    else:
        data = _load_json()
    _attach_author_photos(data)
    # সংখ্যার একক উৎস: জমা থাকা পুরনো likes ঘর reactions-এর যোগফলের
    # চেয়ে পেছনে থাকতে পারে (যেমন reactions ২৬৫ বনাম likes ২৬০) —
    # লোডের সময়ই reactions-কে আসল ধরে likes মিলিয়ে নেওয়া হয়, যাতে
    # মেমরিতে আর কোনো জায়গায় বাসি likes না থাকে।
    for s in data.get("stories", []):
        s["reactions"] = _reactions_of(s)
        s["likes"] = _total_reactions(s)
        # পুরনো গল্প/পর্ব = আগেই প্রকাশিত (approved)।
        s["status"] = _story_status(s)
        for _ch in s.get("chapters", []) or []:
            _ch["status"] = _chapter_status(_ch)
    return data


def save_data(data):
    """জমা দেওয়া — দুই জায়গায় একসাথে: লোকাল stories.json-এ আগে,
    তারপর Turso-তেও (চালু থাকলে)। ব্যর্থ হলে Render লগে লেখা হয়,
    তারপর ভুলটা আবার ওপরে তোলা হয়, যাতে কোনো রুট 'জমা হয়েছে' বলে
    ভুল সাফল্য না দেখায়। JSON জমা হয়ে Turso ব্যর্থ হলে ভুল তোলাই হয় —
    JSON কপি ডিস্কে নিরাপদ থাকে, ৫ মিনিটের সিংক সেটা Turso-তে তুলবে।"""
    global _LAST_GOOD_DATA
    for s in data.get("stories", []):
        s.pop("author_photo", None)  # জোড়া লাগানো ছবি জমা হয় না
        # জমা দেওয়ার সীমানায়ও likes মিলিয়ে নেওয়া হয় — reactions
        # সরাসরি বদলে গেলেও (likes না মিলিয়ে) বাসি likes আর জমা হয় না।
        s["reactions"] = _reactions_of(s)
        s["likes"] = _total_reactions(s)
    try:
        _save_json(data)
        if USE_TURSO:
            with _BACKUP_LOCK:
                _turso_save(data)
        # জমা হয়ে গেছে — এটাই এখন শেষ ভালো ডেটা, ফলব্যাক তাজা রাখো।
        _LAST_GOOD_DATA = copy.deepcopy(data)
    except Exception as exc:
        app.logger.error("save_data ব্যর্থ (%s): %s",
                         "JSON + Turso" if USE_TURSO else "stories.json", exc)
        raise


@app.errorhandler(DataUnavailable)
def _data_unavailable(err):
    """যেকোনো রুটে ডেটা না পাওয়া গেলে সাদা ৫০০ নয় — home()-এর
    নরম-ব্যর্থতার ধাঁচে একই বাংলা বার্তা + ৫০৩। /api/* রুটে JSON
    (গেটওয়ে fetch করে — HTML এলে JSON পার্স ভাঙে), বাকি সব রুটে
    সাধারণ পাতা। home()-এর নিজের try/except আগের মতোই আছে — ওর
    আচরণ বদলায়নি, এটা শুধু বাকি রুটগুলোর জাল। page() সেশন ছাড়া
    ডেটা পড়ে না (admin_email-ও ভুল চাপা দেয়), তাই হ্যান্ডলার
    নিজে DataUnavailable তুলবে না।"""
    app.logger.warning("ডেটা পাওয়া যায়নি (৫০৩): %s", err)
    msg = "ডেটা পাওয়া যাচ্ছে না, একটু পরে আবার চেষ্টা করো"
    if request.path.startswith("/api/"):
        return jsonify({"ok": False, "error": msg}), 503
    return page("ডেটা পাওয়া যাচ্ছে না", request.path,
                f'<p class="empty">{msg}</p>', wide=True), 503


# --- ব্যাকআপ সিংক: লোকাল JSON → Turso (তিন স্তরের ২ ও ৩ নম্বর) ------------
# ৫ মিনিট পর পর থ্রেড থেকে, আর ডিপ্লয়ের আগে /admin/backup-now থেকে —
# দুটোই এই একই ফাংশন ডাকে। সিংকের নিয়ম: খালি JSON দিয়ে Turso মোছা
# হয় না; JSON-এ কোনো সংগ্রহ Turso-র চেয়ে ছোট হলে ঠেলা হয় না; বদল
# না হলে (হ্যাশ একই থাকলে) আবার লেখা হয় না। একাধিক gunicorn ওয়ার্কার
# থাকলেও সিংক নিরাপদ — পুরো লেখাটা এক ট্রানজাকশনে বদলে যায়, তাই
# একই ডেটা দুবার ঠেললেও ফল একই থাকে।
_BACKUP_COLLECTIONS = ("stories", "users", "writer_applications", "ads",
                       "ad_bookings", "letters", "writer_notices")
_BACKUP_INTERVAL_SECONDS = 300  # ৫ মিনিট পর পর
_BACKUP_LOCK = threading.Lock()
_BACKUP_LAST_SYNC_HASH = None
_BACKUP_THREAD_STARTED = False


def _backup_counts(data):
    """ডেটার প্রতিটি সংগ্রহে কটা করে আছে — সিংকের তুলনার জন্য।"""
    return {k: len(data.get(k) or []) for k in _BACKUP_COLLECTIONS}


def _backup_data_hash(data):
    """ডেটার হ্যাশ — শেষ সিংকের পর বদল হয়েছে কি না বোঝার জন্য।"""
    raw = json.dumps(data, ensure_ascii=False, sort_keys=True, default=str)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def _backup_turso_counts():
    """Turso-র প্রতিটি টেবিলে কটা সারি আছে (COUNT(*) দিয়ে, হালকা করে)।"""
    counts = {}
    for table in _BACKUP_COLLECTIONS:
        rows = _turso_query("SELECT COUNT(*) AS n FROM %s" % table)
        counts[table] = int(rows[0]["n"]) if rows else 0
    return counts


def backup_sync_to_turso():
    """লোকাল stories.json-এর কপি Turso-তে ঠেলে দেয়।
    ফেরত: {"ok", "synced", "skipped_reason", "counts"} — counts হলো
    JSON-এর সংগ্রহ-সংখ্যা। Turso বন্ধ থাকলে, JSON খালি থাকলে, Turso-তে
    বেশি ডেটা থাকলে, বা বদল না হলে ঠেলা হয় না — কারণসহ ফেরত যায়।"""
    global _BACKUP_LAST_SYNC_HASH
    if not USE_TURSO:
        return {"ok": False, "synced": False,
                "skipped_reason": "turso_off", "counts": {}}
    with _BACKUP_LOCK:
        try:
            # FIX (ব্যাকআপ): আসল তথ্য Turso-তে — লোকাল stories.json
            # Render-এ রিডিপ্লয়ে মুছে যায় (repo-তেও নেই, .gitignore-এ
            # আছে), তাই শুধু JSON পড়লে ডিপ্লয়ের পর প্রতিবার "খালি"
            # ধরে ব্যাকআপ ব্যর্থ হতো (json_empty), আর পুরনো JSON
            # থাকলে turso_ahead-এ আটকাত। এখন Turso থেকে পড়া হয়
            # (না পেলে JSON ফলব্যাক), আর লোকাল কপিটাও তাজা করে রাখা
            # হয় — যাতে Turso না পেলে লগইনের হ্যাশসহ ফলব্যাক ডেটাও
            # পুরনো না থাকে। লেখা একই — Turso-তে আগের ডেটাই আবার
            # লেখা হয়, তাই ডুপ্লিকেট/মোছার ভয় নেই।
            data = load_data()
            for s in data.get("stories", []):
                s.pop("author_photo", None)  # লোডে জোড়া লাগানো ছবি জমা হয় না
            _save_json(data)
        except Exception as exc:
            app.logger.error("ব্যাকআপ সিংক: ডেটা পড়া/লেখা যায়নি (%s)", exc)
            return {"ok": False, "synced": False,
                    "skipped_reason": "json_read_failed", "counts": {}}
        counts = _backup_counts(data)
        # খালি JSON দিয়ে Turso মোছা যাবে না — কিছু না থাকলে থামো।
        if not any(counts.values()):
            app.logger.warning(
                "ব্যাকআপ সিংক বাদ: stories.json খালি — Turso ছোঁয়া হয়নি")
            return {"ok": False, "synced": False,
                    "skipped_reason": "json_empty", "counts": counts}
        digest = _backup_data_hash(data)
        if digest == _BACKUP_LAST_SYNC_HASH:
            return {"ok": True, "synced": False,
                    "skipped_reason": "unchanged", "counts": counts}
        # Turso-র সঙ্গে যোগাযোগ মাঝে মাঝে একবারে হয় না — দুটো
        # ধাপেই (গোনা + লেখা) একবার করে আবার চেষ্টা করা হয়, তারপর
        # হার মানা হয়। হ্যাশ-রক্ষা (digest) থাকায় আবার চেষ্টা
        # নিরাপদ — একই ডেটা দুবার ঠেললেও ডুপ্লিকেট হয় না।
        turso_counts = None
        for _attempt in (1, 2):
            try:
                _turso_ensure_ready()
                turso_counts = _backup_turso_counts()
                break
            except Exception as exc:
                app.logger.error("ব্যাকআপ সিংক: Turso গোনা যায়নি (%s)", exc)
                if _attempt == 2:
                    return {"ok": False, "synced": False,
                            "skipped_reason": "turso_unavailable", "counts": counts}
                time.sleep(1)
        # JSON-এ কোনো সংগ্রহ Turso-র চেয়ে ছোট হলে ঠেলো না — Turso-র
        # ডেটা হারানো যাবে না (যেমন JSON মুছে গেলে বা পুরনো হলে)।
        behind = [k for k in _BACKUP_COLLECTIONS
                  if counts[k] < turso_counts.get(k, 0)]
        if behind:
            app.logger.warning(
                "ব্যাকআপ সিংক বাদ: Turso-তে বেশি ডেটা আছে (%s) — "
                "JSON ঠেলে Turso মোছা হয়নি",
                ", ".join("%s: json %d < turso %d"
                          % (k, counts[k], turso_counts[k]) for k in behind))
            return {"ok": False, "synced": False,
                    "skipped_reason": "turso_ahead", "counts": counts}
        for _attempt in (1, 2):
            try:
                _turso_save(data)
                break
            except Exception as exc:
                app.logger.error("ব্যাকআপ সিংক: Turso-তে লেখা যায়নি (%s)", exc)
                if _attempt == 2:
                    return {"ok": False, "synced": False,
                            "skipped_reason": "turso_save_failed", "counts": counts}
                time.sleep(1)
        _BACKUP_LAST_SYNC_HASH = digest
        app.logger.info("ব্যাকআপ সিংক হয়েছে: %s", counts)
        return {"ok": True, "synced": True,
                "skipped_reason": None, "counts": counts}


def _backup_sync_loop():
    """৫ মিনিট পর পর ব্যাকআপ সিংক চালায় — ভুল হলেও থ্রেড মরে না।"""
    while True:
        time.sleep(_BACKUP_INTERVAL_SECONDS)
        try:
            result = backup_sync_to_turso()
            if result.get("synced"):
                app.logger.info("৫ মিনিটের ব্যাকআপ সিংক হয়েছে: %s",
                                result.get("counts"))
            elif result.get("skipped_reason") not in ("unchanged", "turso_off"):
                app.logger.warning("৫ মিনিটের ব্যাকআপ সিংক বাদ: %s",
                                   result.get("skipped_reason"))
        except Exception as exc:  # থ্রেড কখনো মরবে না
            try:
                app.logger.error("৫ মিনিটের ব্যাকআপ সিংকে ভুল (%s)", exc)
            except Exception:
                pass


def start_backup_sync_thread():
    """ব্যাকআপ থ্রেড একবারই চালু হয় (প্রতি প্রসেসে একবার)।"""
    global _BACKUP_THREAD_STARTED
    if _BACKUP_THREAD_STARTED:
        return
    _BACKUP_THREAD_STARTED = True
    t = threading.Thread(target=_backup_sync_loop,
                         name="backup-sync", daemon=True)
    t.start()


# gunicorn-এ __main__ চলে না, তাই থ্রেড এখানেই (ইমপোর্টের সময়) চালু হয় —
# python main.py-তেও একইভাবে চলে। daemon থ্রেড, অ্যাপ বন্ধে আটকায় না।
start_backup_sync_thread()


def now_str():
    return datetime.now().strftime("%Y-%m-%d %H:%M")


# --- লগইন ও রোল: অ্যাডমিন বনাম লেখক ----------------------------------------
# একটাই লগইন পাতা (/login) — অ্যাডমিনও লেখকও একই ফ্রেমে নিজের ইমেইল +
# পাসওয়ার্ড দিয়ে ঢোকে; লেখক ঢুকলে শুধু নিজের সীমিত জায়গাতেই যায়।
# লেখকের অ্যাকাউন্ট: লেখক নিজে /join-এ আবেদন করেন (নিজের পাসওয়ার্ড
# নিজেই দেন); অ্যাডমিন অনুমোদন দিলে অ্যাকাউন্ট হয়। সরাসরি রেজিস্টার
# করা যায় না — অনুমোদন ছাড়া লগইন হয় না।
# অ্যাডমিন: একজনই (মালিক)। ইমেইল ডিফল্ট admin@gmail.com, পাসওয়ার্ডের
# ডিফল্ট মালিকের দেওয়া; দুটোই /admin/settings থেকে বদলানো যায়
# (পাসওয়ার্ড বদলাতে বর্তমান পাসওয়ার্ড লাগে)।
def admin_email():
    """বর্তমান অ্যাডমিন ইমেইল — প্যানেলে বদলানো থাকলে সেটা, নইলে ডিফল্ট।"""
    try:
        data = load_data()
    except Exception:
        data = None
    if data:
        em = (data.get("settings", {}).get("admin_email") or "").strip()
        if em:
            return em
    return ADMIN_USERNAME


def _admin_password_ok(password):
    """প্যানেলে বদলানো পাসওয়ার্ড → env var → ডিফল্ট — এই ক্রমে যাচাই।
    একটা মিললেই ঢুকতে দাও: সেটিংসে জমে থাকা হ্যাশ না মিললে আগের
    কোড সেখানেই থেমে যেত, env-র আসল পাসওয়ার্ডও আর চেষ্টা হতো না।
    ডিফল্ট শুধু তখনই চলে যখন লোড সফল হয়েছে আর সেটিংসে সত্যিই
    কোনো হ্যাশ নেই — লোড ব্যর্থ হলে (DataUnavailable) ডিফল্ট চেষ্টা
    হয় না, ভুলটা ওপরে ওঠে যাতে লগইন নরম বার্তা দেখাতে পারে।"""
    if not password:
        return False
    try:
        data = load_data()
    except DataUnavailable:
        raise
    except Exception:
        data = None
    load_ok = data is not None
    has_hash = False
    if data:
        h = (data.get("settings", {}).get("admin_password_hash") or "").strip()
        if h:
            has_hash = True
            try:
                if check_password_hash(h, password):
                    return True
            except (ValueError, TypeError):
                pass
    if ADMIN_PASSWORD_ENV:
        if secrets.compare_digest(password, ADMIN_PASSWORD_ENV):
            return True
    elif load_ok and not has_hash:
        return secrets.compare_digest(password, _DEFAULT_ADMIN_PASSWORD)
    return False


def find_user(data, username):
    username = (username or "").strip().lower()
    for u in data.get("users", []):
        if (u.get("username") or "").strip().lower() == username:
            return u
    return None


def session_user():
    """সেশনে রাখা পরিচয় — লগইন ছাড়া None।"""
    uid = session.get("user_id")
    role = session.get("role")
    if not uid or role not in ("admin", "writer"):
        return None
    return {"id": uid, "role": role,
            "name": session.get("writer_name", ""),
            "photo": session.get("writer_photo", "")}


def is_admin():
    u = session_user()
    return bool(u and u["role"] == "admin")


def _real_author_name(data=None):
    """আসল নাম থাকলে সেটাই — অ্যাডমিনের ইমেইলে লেখক-অ্যাকাউন্ট থাকলে
    তার নাম, সেশনে আসল নাম থাকলে সেটা; নইলে "অ্যাডমিন"।"""
    if not is_admin():
        return writer_name()
    sn = (session.get("writer_name") or "").strip()
    if sn and sn != "অ্যাডমিন":
        return sn
    try:
        data = data if data is not None else load_data()
    except Exception:
        return "অ্যাডমিন"
    emails = {admin_email().lower(),
              (session.get("user_email") or "").strip().lower()}
    for u in data.get("users", []):
        if (u.get("username") or "").strip().lower() in emails \
                and (u.get("name") or "").strip():
            return u["name"].strip()
    return "অ্যাডমিন"


def writer_name():
    u = session_user()
    return (u.get("name", "") if u and u["role"] == "writer" else "")


def user_can_story(story):
    """লেখক শুধু নিজের গল্প দেখতে/বদলাতে পারে; অ্যাডমিন সব।"""
    if is_admin():
        return True
    w = writer_name()
    return bool(w) and _author_names_match(w, story.get("author", ""))


def login_required(f):
    @wraps(f)
    def wrapper(*a, **kw):
        if not session_user():
            flash("লগইন করুন")
            return redirect(url_for("login", next=request.path))
        return f(*a, **kw)
    return wrapper


def admin_required(f):
    @wraps(f)
    def wrapper(*a, **kw):
        if not session_user():
            flash("লগইন করুন")
            return redirect(url_for("login", next=request.path))
        if not is_admin():
            flash("এই পাতা শুধু অ্যাডমিনের")
            return redirect(url_for("home"))
        return f(*a, **kw)
    return wrapper


def get_story(data, story_id):
    for s in data["stories"]:
        if s["id"] == story_id:
            return s
    return None


def _is_byline_line(s):
    """বাইলাইনের একটা লাইন কি না — লেখা: / পর্ব-N: / ❌কপি…।
    শুধু গল্পের শুরুর মেটা লাইনগুলোই ধরা হয়।"""
    if s.startswith("লেখা:"):
        return True
    if s.startswith("❌") or s.startswith("⛔"):
        return True
    if s.startswith("পর্ব") and ":" in s:
        rest = s[len("পর্ব"):].lstrip(" -")
        if rest and rest[0] in "০১২৩৪৫৬৭৮৯0123456789":
            return True
    return False


def _byline_lines(text):
    """গল্পের শুরুর বাইলাইন লাইনগুলো আলাদা করো — এগুলো গল্পের
    লেখা নয়, শুধু মেটা। শুরুর ফাঁকা লাইন পেরিয়ে পরপর আসা
    বাইলাইন লাইনগুলোই নেওয়া হয়, প্রথম আসল লাইনে থামে।"""
    lines = (text or "").split("\n")
    byline = []
    i = 0
    while i < len(lines) and not lines[i].strip():
        i += 1
    while i < len(lines) and len(byline) < 6:
        s = lines[i].strip()
        if not s or not _is_byline_line(s):
            break
        byline.append(s)
        i += 1
    return byline, lines[i:]


def _story_paragraphs(text):
    """গল্পের লেখা অনুচ্ছেদে ভাঙো — পাশাপাশি লাইনগুলো জুড়ে দাও
    (এক লাইন ভরে পরের লাইনে যাবে), ফাঁকা লাইন অনুচ্ছেদের বিরতি।
    বাইলাইন বাদ থাকে। সংরক্ষিত লেখা অপরিবর্তিত।"""
    _, rest = _byline_lines(text)
    paras, cur = [], []
    for line in rest:
        s = line.strip()
        if s:
            cur.append(s)
        elif cur:
            paras.append(" ".join(cur))
            cur = []
    if cur:
        paras.append(" ".join(cur))
    return paras


# ঝলকের লাইন-নিয়ম — প্রতি লাইনে ~৩৯ বাংলা অক্ষর (অক্ষরই শুধু:
# স্পেস, আকার-রসিকার আর বিরামচিহ্ন গোনায় ধরে না)। প্রথম লাইন
# ৩৯ অক্ষরে ভরে, দ্বিতীয় লাইন ~দুই শব্দের ফাঁকা + "আরও পড়ুন"-এর
# জায়গা রেখে ভরে। লেখকের অনুচ্ছেদ-ভাঙন (ফাঁকা লাইন) থাকে।
_LINE_LETTERS = 39
_MORE_RESERVE = 15  # ২য় লাইনে দুই শব্দের ফাঁকা + আরও পড়ুন
_BN_STRIP = set(" \t\n\r।,.!?;:'\"“”‘’—–-()[]{}") | {
    chr(c) for c in range(0x09BE, 0x09CD)} | {
    chr(c) for c in (0x0981, 0x0982, 0x0983, 0x09BC, 0x09CD, 0x200C, 0x200D)}


def _bn_letters(s):
    """শুধু অক্ষর গোনো — স্পেস, আকার-রসিকার, বিরামচিহ্ন বাদ।"""
    return sum(1 for ch in (s or "") if ch not in _BN_STRIP)


def _two_line_preview(text):
    """বহমান লেখা থেকে দুই লাইন + আরও লেখা আছে কি না।
    অনুচ্ছেদ ভাঙলে লাইনও ভাঙে (লেখকের এন্টার থাকে)।
    কপি-নোটিশের অনুচ্ছেদ বাদ — প্রিভিউর লাইন ১-এ গল্পের নিজের
    লেখাই আসে (_feed_preview_paras-এর মতো); নোটিশ গল্পের
    পাতায় থাকে।"""
    paras = [p for p in _story_paragraphs(text)
             if not _is_copy_notice_para(p)]
    lines, cur, cur_n, more = [], "", 0, False

    def target(idx):
        return _LINE_LETTERS if idx == 0 else _LINE_LETTERS - _MORE_RESERVE

    for pi, para in enumerate(paras):
        for w in para.split():
            wl = _bn_letters(w)
            if cur and cur_n + wl > target(len(lines)):
                lines.append(cur)
                cur, cur_n = "", 0
                if len(lines) == 2:
                    return lines, True
            cur = f"{cur} {w}" if cur else w
            cur_n += wl
        if pi < len(paras) - 1 and cur:
            lines.append(cur)
            cur, cur_n = "", 0
            if len(lines) == 2:
                return lines, True
    if cur:
        lines.append(cur)
    return lines[:2], False


def _excerpt_parts(story):
    """প্রথম পর্বের ঝলক — (দুই লাইন, আরও লেখা আছে কি না)।"""
    for ch in story.get("chapters", []) or []:
        lines, more = _two_line_preview(ch.get("text") or "")
        if lines:
            return lines, more
    return [], False


def _is_copy_notice_para(p):
    """কপি-নোটিশের অনুচ্ছেদ — প্রিভিউতে জায়গা খায়, গল্পের লেখা নয়।
    গল্পের পাতায় নোটিশ ঠিকই থাকে; শুধু প্রিভিউর লাইন ১ থেকে বাদ যায়।"""
    t = (p or "").strip()
    return "কপি করা" in t and "নিষিদ্ধ" in t


def _feed_preview_paras(s):
    """প্রথম পর্বের অনুচ্ছেদ, কপি-নোটিশ বাদ — ফিড প্রিভিউর লাইন ১-এ
    গল্পের নিজের লেখাই আসে; নোটিশ গল্পের পাতায় থাকে।"""
    for ch in s.get("chapters", []) or []:
        paras = [p for p in _story_paragraphs(ch.get("text") or "")
                 if not _is_copy_notice_para(p)]
        if paras:
            return paras
    return []


def _feed_preview_text(s):
    """ফিড প্রিভিউর লেখা — নোটিশ-বাদ প্রথম পর্ব, বহমান এক লেখা।"""
    return " ".join(_feed_preview_paras(s))


def _story_html(text):
    """গল্পের লেখা ফেসবুক-পোস্টের মতো বহমান অনুচ্ছেদে দেখাও —
    বাইলাইন ছোট মেটা হিসেবে লেখার ওপরে, লেখা <p> অনুচ্ছেদে।"""
    byline, _ = _byline_lines(text)
    paras = _story_paragraphs(text)
    out = ""
    if byline:
        out += f'<p class="story-byline">{str(escape(" • ".join(byline)))}</p>'
    out += '<div class="chapter">' + "".join(
        f"<p>{str(escape(p))}</p>" for p in paras) + "</div>"
    return out


def _first_lines(story):
    """প্রথম পর্বের লেখার লাইনগুলো (বাইলাইন বাদ, ফাঁকা লাইন বাদ)
    আর দুই লাইনের বেশি আছে কি না — ঝলকের হিসাব এক জায়গায়।"""
    chapters = story.get("chapters", []) or []
    for ch in chapters:
        _, rest = _byline_lines(ch.get("text") or "")
        lines = [s.strip() for s in rest if s.strip()]
        if lines:
            return lines, len(lines) > 2 or len(chapters) > 1
    return [], False


def excerpt_of(story):
    """প্রথম পর্বের ঝলক — বহমান লেখা থেকে দুই লাইন (ছবির শুরু
    থেকে শেষ মাথা পর্যন্ত ভরে); লেখকের অনুচ্ছেদ-ভাঙন থাকে।"""
    lines, _ = _excerpt_parts(story)
    return "\n".join(lines)


def excerpt_html(story):
    """ঝলকের HTML — দুই লাইন, অনুচ্ছেদের ভাঙন <br> দিয়ে।"""
    lines, _ = _excerpt_parts(story)
    if not lines:
        return ""
    return "<br>".join(str(escape(l)) for l in lines)


# ---------------------------------------------------------------------------
# UI — নরম রোমান্টিক সাজ (blush / rosewood / gold, Noto Serif Bengali)
# ---------------------------------------------------------------------------
CSS = """* { box-sizing: border-box; }
:root {
  --blush: #FFF7F9;
  --blush-2: #FBE7EE;
  --rose: #DD2D4A;
  --rose-soft: #F26A8D;
  --rose-deep: #880D1E;
  --purple: #DD2D4A;
  --purple-soft: #F26A8D;
  --purple-deep: #880D1E;
  --her-pink: #880D1E;
  --gold: #c49a3c;
  --gold-soft: #e6cf9a;
  --ink: #1A1A1A;
  --muted: #6B5560;
  --line: #F3C9D6;
  --card: #FFFFFF;
}
html { -webkit-text-size-adjust: 100%; }
/* থিম — একটাই বোতাম (ইউজারের custom-theme.svg: দুই রঙের এক আইকন)।
   হালকা = আমাদের গোলাপি-ব্লাশ; গাঢ় = প্রায় পুরো কালো — জমিনে লাল আভা
   যতটা সম্ভব কম, গোলাপি শুধু বোতাম/সংখ্যা/লেখার আভায়। */
html[data-theme="dark"] {
  --blush: #0D0D0F; --blush-2: #1B1B1E; --card: #1B1B1E;
  --ink: #FFFFFF; --muted: #C9C9CE; --line: #3A3A40;
  --her-pink: #F49CBB;
}
html[data-theme="dark"] body { background: #0D0D0F; }
html[data-theme="dark"] .hero { background: linear-gradient(135deg, #1B1B1E, #0D0D0F); }
/* ডার্ক মোডে লেখার ঘরগুলো সাদা নয় — গাঢ় কালো, লেখা হালকা গোলাপি-সাদা,
   বর্ডার গাঢ় রোজ। ফোকাসে গোলাপি বর্ডার + নরম গোলাপি ছায়া। */
html[data-theme="dark"] input[type=text], html[data-theme="dark"] input[type=password],
html[data-theme="dark"] input[type=email], html[data-theme="dark"] input[type=search],
html[data-theme="dark"] select,
html[data-theme="dark"] textarea { background: #232327; color: #FFFFFF; border-color: #3A3A40; }
/* লেখার স্টুডিওর শিরোনাম/গল্পের ঘর — ওগুলোর নিজের রং (var(--ink)) ডার্ক
   মোডে সাদা-সাদা দেখায়; এখানেও একই হালকা গোলাপি আভা। */
html[data-theme="dark"] .card.studio input[name=title],
html[data-theme="dark"] .card.studio textarea,
html[data-theme="dark"] .card.studio .studio-meta input,
html[data-theme="dark"] .card.studio .studio-meta select { color: #FFFFFF; }
html[data-theme="dark"] .searchbar input[type=search],
html[data-theme="dark"] .toolbar input[type=search],
html[data-theme="dark"] .search-box input[type=search] { color: #FFFFFF; }
html[data-theme="dark"] input::placeholder, html[data-theme="dark"] textarea::placeholder { color: #9A9AA2; }
html[data-theme="dark"] input[type=text]:focus, html[data-theme="dark"] input[type=password]:focus,
html[data-theme="dark"] input[type=email]:focus, html[data-theme="dark"] select:focus,
html[data-theme="dark"] textarea:focus { border-color: var(--rose); box-shadow: 0 0 0 3px rgba(221, 45, 74, .35); }
html[data-theme="dark"] .join-photo-box { background: #232327; border-color: #3A3A40; }
html[data-theme="dark"] .join-photo-box:hover, html[data-theme="dark"] .join-photo-box.drag { background: #232327; border-color: var(--rose); }
/* ডার্ক মোডে সাদা বাক্সগুলোও কালো — নেভের মতো ভাসমান পিল (স্টুডিও স্টিকি),
   লেখার কাগজ, কভার কার্ড, প্রিভিউ ব্যানার, ফাইল ড্রপ, সার্চ বার, পিল, হালকা
   বোতামগুলো — কোনোটাই সাদা হয়ে ভেসে থাকবে না। */
html[data-theme="dark"] .studio-sticky, html[data-theme="dark"] .write-paper,
html[data-theme="dark"] .cover-field, html[data-theme="dark"] .pv-banner,
html[data-theme="dark"] .file-drop, html[data-theme="dark"] .searchbar,
html[data-theme="dark"] .stat-pills span, html[data-theme="dark"] .btn.light,
html[data-theme="dark"] .btn.danger { background: #232327; border-color: #3A3A40; }
html[data-theme="dark"] .file-drop:hover, html[data-theme="dark"] .file-drop.drag { background: #232327; border-color: var(--rose); }
/* ডার্ক মোডে সব লেখা — গোলাপি লেখা কালো পটে অন্ধকার হয়ে যায়, তাই হালকা
   গোলাপি (#F49CBB) করে দেওয়া হলো: লিংক, শিরোনাম, লেবেল, নেভের লেখা,
   কমেন্টের নাম, প্রিভিউ শিরোনাম — প্রত্যেকটা। বিপদের লাল (#a33) হালকা
   লাল (#ff9d9d), বন্ধ পিল আর ড্রপডাউনের বাছাই রং গাঢ়। */
html[data-theme="dark"] a, html[data-theme="dark"] header h1, html[data-theme="dark"] h3,
html[data-theme="dark"] label, html[data-theme="dark"] .main-nav a:not(.active),
html[data-theme="dark"] .nav-profile-btn, html[data-theme="dark"] .comment .cbubble b,
html[data-theme="dark"] .mini-btn.on, html[data-theme="dark"] .pv-who b,
html[data-theme="dark"] .pv-title, html[data-theme="dark"] .stat-pills b,
html[data-theme="dark"] .file-drop .fd-t, html[data-theme="dark"] .switch-row .sw-text b,
html[data-theme="dark"] #mediaName, html[data-theme="dark"] .empty-hero .eh-ic,
html[data-theme="dark"] .cbox-body input[type=text], html[data-theme="dark"] .dd-opt:hover,
html[data-theme="dark"] .dd-opt.sel:hover, html[data-theme="dark"] select option:hover,
html[data-theme="dark"] .story-row:hover .row-title, html[data-theme="dark"] .home-more:hover { color: #F49CBB; }
/* ডার্ক মোডে নেভের সক্রিয় আর হোভার অবস্থা — সাদাই থাকে, যাতে কোন
   ট্যাব বাছা হয়েছে বোঝা যায়। ওপরের হালকা-গোলাপি নিয়ম (0,2,3) হোভারকে
   ঢেকে দিত, তাই এদের নির্দিষ্টতা আরও বেশি রাখা হলো। */
html[data-theme="dark"] .main-nav a.active, html[data-theme="dark"] .main-nav a.active:hover,
html[data-theme="dark"] .main-nav a:not(.active):hover, html[data-theme="dark"] .main-nav a:not(.active):active,
html[data-theme="dark"] .nav-profile-btn:hover, html[data-theme="dark"] .nav-profile-btn:active { color: #fff; }
html[data-theme="dark"] .pd-opt.danger, html[data-theme="dark"] .pd-opt svg,
html[data-theme="dark"] .crop-act svg, html[data-theme="dark"] .dd-btn .dd-chev,
html[data-theme="dark"] .genre-chip { color: #F49CBB; }
html[data-theme="dark"] .genre-chip { background: #1a1a1a; }
html[data-theme="dark"] .btn.danger, html[data-theme="dark"] .mini-btn.danger,
html[data-theme="dark"] .char-count.over { color: #ff9d9d; }
html[data-theme="dark"] .pill-off, html[data-theme="dark"] .w-pill.off { background: #232327; border-color: #3A3A40; }
html[data-theme="dark"] .dd-opt.sel { background: #211a30; color: #c9a8e8; }
html[data-theme="dark"] .pv-cta { background: #1a1a1a; border-color: #3A3A40; }
.theme-toggle { border: none; background: transparent; color: var(--her-pink);
  border-radius: 999px; width: 44px; height: 44px; min-height: 44px; padding: 0; margin: 0 0 0 8px;
  display: inline-flex; align-items: center; justify-content: center; cursor: pointer;
  vertical-align: middle; box-shadow: none; flex: none; }
.theme-toggle:hover, .theme-toggle:active { background: rgba(136, 13, 30, .12); color: var(--purple); border: none; box-shadow: none; transform: none; }
.theme-toggle svg { width: 27px; height: 27px; display: block; }
html[data-theme="dark"] .theme-toggle { color: #F49CBB; background: #232327; border: 1px solid #3A3A40; }
html[data-theme="dark"] .theme-toggle:hover, html[data-theme="dark"] .theme-toggle:active { border: 1px solid #3A3A40; background: rgba(255,255,255,.08); }
/* লগইন — গোলাপি "শ" চিহ্ন, শিরোনাম, ইমেইল, পাসওয়ার্ড, ঢুকুন বোতাম,
   নিচে আবেদনের লিংক — সব এক কার্ডে, কাটা-কাটা নয়। */
.card.login-card { max-width: 420px; margin: 24px auto; margin-left: auto; margin-right: auto; padding: 8px 20px 24px; }
.login-err { color: var(--rose-deep); font-weight: 700; font-size: .92rem; text-align: center; margin: 10px 0 0; }
.login-mark { width: 64px; height: 64px; border-radius: 50%; background: var(--rose);
  color: #fff; display: flex; align-items: center; justify-content: center;
  font-size: 2rem; font-weight: 700; margin: 14px auto 2px; }
.login-card h2 { text-align: center; }
.login-card .empty { text-align: center; }
/* প্রোফাইল ড্রপডাউন — নেভের ছবিতে চাপলেই ওপর থেকে নেমে আসে। এর
   ভেতরেই ছবি + নাম + জিমেইল, আর তার নিচেই WhatsApp-এর মতো ছবি
   বাছাই/ক্রপ লাইব্রেরির অপশনগুলো — আলাদা কোনো প্রোফাইল পেজ নেই। */
.nav-profile-btn { background: none; border: none; font: inherit; color: var(--her-pink);
  display: inline-flex; flex-direction: row; align-items: center; justify-content: center; gap: 7px; cursor: pointer;
  padding: 8px 13px; height: 44px; flex: none; border-radius: 999px; box-sizing: border-box;
  white-space: nowrap; font-size: .92rem; line-height: 1; transition: background .18s ease, color .18s ease;
  transform: translateY(-8px); }
.nav-profile-btn:hover, .nav-profile-btn:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; transform: translateY(-8px); }
/* প্রোফাইল কার্ড সব স্ক্রিনে মাঝখানে — কম্পিউটারে ও মোবাইলে, দুটোতেই
   স্ক্রিনের ঠিক মাঝে, পুরোটা ভেতরে, ওপর-নিচ কিছু কাটা পড়বে না।
   মোবাইলে চওড়া হয় (প্রায় পুরো স্ক্রিন, দুই পাশে ৮px করে ফাঁকা)। */
.profile-drop { position: fixed; top: 50%; left: 50%; transform: translate(-50%, -50%);
  width: min(360px, calc(100vw - 24px)); max-height: calc(100vh - 32px); overflow-y: auto; z-index: 55; background: var(--card);
  border: 1px solid var(--line); border-radius: 20px;
  box-shadow: 0 18px 48px rgba(136,13,30,.28); padding: 14px 16px 12px;
  animation: pd-slide-c .22s ease; }
@keyframes pd-slide-c { from { transform: translate(-50%, calc(-50% - 12px)); opacity: 0; } to { transform: translate(-50%, -50%); opacity: 1; } }
.pd-head { display: flex; align-items: center; gap: 12px; padding: 2px 2px 12px; border-bottom: 1px solid var(--line); }
.pd-head .crop-avatar, .pd-head .crop-avatar-img, .pd-head .crop-avatar-initial { width: 64px; height: 64px; font-size: 1.5rem; }
.pd-head .crop-badge { width: 22px; height: 22px; }
.pd-id { flex: 1; min-width: 0; }
.pd-id b { display: block; font-size: 1.05rem; color: var(--ink); }
.pd-id span { display: block; font-size: .85rem; color: var(--muted); word-break: break-all; }
.pd-x { border: none; background: none; font-size: 1.6rem; color: var(--muted); cursor: pointer; width: 36px; height: 36px; }
.pd-x:hover, .pd-x:active { color: var(--purple); }
.pd-opt { display: flex; width: 100%; align-items: center; gap: 12px; min-height: 48px;
  padding: 6px 2px; background: none; border: none; border-bottom: 1px solid var(--line);
  font: inherit; font-size: .95rem; font-weight: 600; color: var(--ink); cursor: pointer; text-align: left; }
.pd-opt:last-child { border-bottom: none; }
/* চাপলে/হোভারে লেখা সাদা হয় — সঙ্গে গোলাপি পটভূমিও আসে, নইলে
   হালকা কার্ডে সাদা লেখা মিলিয়ে যেত (আগের ভুল)। */
.pd-opt:hover, .pd-opt:active { color: #fff; background: linear-gradient(135deg, #DD2D4A, #880D1E); border-radius: 10px; }
.pd-opt.danger { color: var(--rose); }
.pd-opt.danger:hover, .pd-opt.danger:active { color: #fff; }
.pd-opt svg { width: 20px; height: 20px; flex: none; color: var(--her-pink); }
.pd-opt:hover svg, .pd-opt:active svg { color: #fff; }
/* ছবি বাছাইয়ের মেনু — WhatsApp-এর মতো: মোবাইলে নিচ থেকে বটম শিট,
   কম্পিউটারে অ্যাভাটারের পাশে ছোট পপওভার। দুটোতেই একই অপশন। */
.crop-act svg { width: 20px; height: 20px; flex: none; color: var(--her-pink); margin-right: 12px; }
.crop-act:hover svg, .crop-act:active svg { color: #fff; }
html[data-theme="dark"] .pd-opt:hover, html[data-theme="dark"] .pd-opt:active,
html[data-theme="dark"] .pd-opt:hover svg, html[data-theme="dark"] .pd-opt:active svg,
html[data-theme="dark"] .crop-act:hover, html[data-theme="dark"] .crop-act:active,
html[data-theme="dark"] .crop-act:hover svg, html[data-theme="dark"] .crop-act:active svg { color: #fff; }
@media (max-width: 640px) {
  .crop-sheet { left: 0 !important; right: 0; top: auto !important; bottom: 0;
    width: 100% !important; max-height: 72vh; border-radius: 20px 20px 0 0; padding: 10px 18px 18px; }
  .profile-drop { width: calc(100vw - 16px); }
}
body {
  margin: 0;
  padding-bottom: 96px;
  background: #FFF7F9;
  color: var(--ink);
  font-family: 'Noto Serif Bengali', serif; line-height: 1.8;
}
a { color: var(--rose); text-decoration: none; }

/* ——— মাথা: আলাদা ব্যান্ড নয় — "শব্দের শহর" শিরোনামটাই হেডার; হেডার আর
   বডি একটাই জমিন (গেটওয়ের masthead-এর মতো), কোনো সাদা/আলাদা ব্যান্ড নেই ——— */
header { text-align: center; padding: 16px 16px 12px; background: transparent; border-bottom: none; }
header h1 { display: inline; margin: 0; font-size: 1.55rem; font-weight: 600; letter-spacing: .3px; line-height: 1.3; color: var(--rose); }
header h1 a { color: inherit; text-decoration: none; }
.head-meta { text-align: center; font-size: .82rem; color: var(--muted); padding: 2px 16px 10px; }
.head-meta a { font-weight: 700; }
.avatar-img { width: 38px; height: 38px; border-radius: 50%; object-fit: cover; flex: none; }

/* ——— নেভিগেশন: সরু, ঠিক মাঝখানে, কখনো কাত নয় ——— */
.main-nav {
  position: fixed; left: 50%; transform: translateX(-50%); bottom: calc(16px + env(safe-area-inset-bottom)); z-index: 30;
  display: flex; gap: 4px; width: max-content; max-width: calc(100vw - 24px);
  height: 56px; align-items: center; box-sizing: border-box;
  padding: 5px; background: var(--card);
  backdrop-filter: blur(10px);
  border: 1px solid var(--line); border-radius: 999px;
  box-shadow: 0 6px 24px rgba(221, 45, 74, .16);
  overflow: hidden;
}
.main-nav a {
  display: inline-flex; align-items: center; justify-content: center; gap: 7px;
  border-radius: 999px; padding: 8px 13px; height: 44px; flex: none; font-size: .92rem; line-height: 1; color: var(--her-pink);
  white-space: nowrap; transition: background .18s ease, color .18s ease; box-sizing: border-box;
}
.main-nav a svg { flex: none; display: block; width: 20px; height: 20px; }
.main-nav .nav-avatar { width: 22px; height: 22px; border-radius: 50%; object-fit: cover; flex: none; display: block; border: 1.5px solid var(--line); }
.main-nav .nav-avatar-initial { width: 22px; height: 22px; border-radius: 50%; background: var(--rose); color: #fff; display: inline-flex; align-items: center; justify-content: center; font-size: .72rem; font-weight: 700; flex: none; }
.main-nav a.active .nav-avatar { border-color: #fff; }
.main-nav a.active .nav-avatar-initial { background: #fff; color: var(--rose); }
.main-nav a.active {
  background: linear-gradient(135deg, var(--purple), var(--purple-deep));
  color: #fff;
  box-shadow: 0 3px 12px rgba(136, 13, 30, .35);
}
.main-nav a:hover, .main-nav a:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; }
.main-nav a .lbl-short { display: none; }

/* নিচের স্থির নেভিগেশন পিল ৫৬px উঁচু, ভিউপোর্টের নিচ থেকে ১৬px উপরে
   বসে — তাই পাতার নিচে ১২৮px + safe-area ফাঁকা না থাকলে শেষ লাইনটা
   নেভিগেশনের নিচে চাপা পড়ে (গল্পের পাতায় যেমন হচ্ছিল)। */
main { max-width: 720px; margin: 0 auto; padding: 24px 16px calc(128px + env(safe-area-inset-bottom)); }
@media (min-width: 1000px) {
  main.wide { max-width: 960px; }
}

/* ——— শিরোনাম: বামে, শান্ত; বিভাগ-লেবেল: ছোট, রেখা দিয়ে ——— */
h2 {
  color: var(--ink); font-size: 1.6rem; font-weight: 700;
  margin: 0 0 14px; line-height: 1.4; text-align: left;
}
h3 { color: var(--rose); margin: 0 0 4px; font-size: 1.1rem; }
.sec { display: flex; align-items: center; gap: 12px; margin: 28px 0 12px; color: var(--ink); font-size: .85rem; font-weight: 700; letter-spacing: .6px; }
.sec::after { content: ""; flex: 1; height: 1px; background: var(--line); }
.sec:first-child { margin-top: 0; }

/* ——— কার্ড: সমতল, হালকা রেখা, প্রায় ছায়াহীন ——— */
.card {
  background: var(--card); border: 1px solid var(--line); border-radius: 18px;
  padding: 18px 20px; margin: 12px 0;
  box-shadow: 0 1px 3px rgba(221, 45, 74, .06);
}
.card.link { transition: border-color .18s ease, box-shadow .18s ease; }
.card.link:hover { border-color: #e0b8c2; box-shadow: 0 2px 8px rgba(221, 45, 74, .08); }

/* ——— পরিসংখ্যান: বাক্স নয় — শুধু বড় সংখ্যা, বামে, হালকা রেখায় আলাদা ——— */
.stats {
  display: grid; grid-template-columns: repeat(5, 1fr);
  margin: 4px 0 8px; padding-bottom: 20px;
  border-bottom: 1px solid var(--line);
}
.stat { padding: 6px 18px 2px 0; text-align: left; }
.stat + .stat { border-left: 1px solid var(--line); padding-left: 18px; }
.stat .num { font-size: 1.6rem; font-weight: 700; color: var(--ink); line-height: 1.15; font-variant-numeric: tabular-nums; }
.stat .lbl { font-size: .84rem; color: var(--muted); letter-spacing: .3px; margin-top: 3px; }

/* ——— ব্যাজ ও মেটা ——— */
.meta { font-size: .85rem; color: var(--muted); }
.badge {
  display: inline-block; background: transparent; color: var(--muted);
  border: none; border-radius: 0; padding: 0;
  font-size: .82rem; letter-spacing: .6px; vertical-align: middle;
}
.badge.gold { background: #f8efdb; color: #7a5c14; border-color: #e3cd9a; }
.pill-on, .pill-off {
  display: inline-block; border-radius: 999px; padding: 1px 11px; font-size: .82rem;
}
.pill-on { background: #f3e8c8; color: #7a5c14; border: 1px solid #e3cd9a; }
.pill-off { background: #f0e6e8; color: var(--muted); border: 1px solid #e0cdd2; }
.pill-demo { display: inline-block; border-radius: 999px; padding: 1px 11px; font-size: .82rem; background: #fdeef3; color: var(--rose-deep); border: 1px solid var(--line); }

/* ——— পর্ব: খোলা পড়ার পাতা, রেখা দিয়ে আলাদা ——— */
.card.read {
  background: transparent; border: none; border-bottom: 1px solid var(--line);
  border-radius: 0; box-shadow: none; padding: 6px 2px 22px;
}
.chapter { font-size: 1.05rem; line-height: 1.9; font-family: 'Noto Serif Bengali', serif; text-align: left; }
.chapter p { margin: 0 0 14px; }
.chapter p:last-child { margin-bottom: 0; }
/* ——— গল্পের বাইলাইন: ছোট, হালকা মেটা — লেখার অংশ নয় ——— */
.story-byline { font-size: .82rem; color: var(--muted); margin: 0 0 12px; line-height: 1.7; text-align: left; }

/* ——— কমেন্ট: একটাই তালিকা, রেখা দিয়ে আলাদা সারি ——— */
.list { padding: 4px 20px; }
.list .cmt { padding: 16px 0; }
.list .cmt + .cmt { border-top: 1px solid var(--line); }
.comment { display: flex; gap: 12px; align-items: flex-start; }
.avatar {
  flex: none; width: 38px; height: 38px; border-radius: 50%;
  display: inline-flex; align-items: center; justify-content: center;
  color: #fff; font-weight: 700; font-size: 1.05rem;
  box-shadow: inset 0 0 0 2px rgba(255,255,255,.35);
}
/* ——— প্রতিক্রিয়া (Love/Like/Sad/Haha) + কমেন্টের অবতার ——— */
.avatar-ic { background: var(--blush-2); border: 1px solid var(--line); box-shadow: none; }
.avatar-ic svg { width: 22px; height: 22px; display: block; }
.avatar-photo { padding: 0; overflow: hidden; background: var(--blush-2); box-shadow: none; }
.avatar-photo img { width: 100%; height: 100%; object-fit: cover; display: block; border-radius: 50%; }
.avatar-photo .avatar-initial { width: 100%; height: 100%; align-items: center; justify-content: center; color: var(--rose); font-weight: 700; font-size: 1.05rem; }
.post-actions { display: flex; align-items: center; gap: 6px; flex-wrap: wrap; border-top: 1px solid var(--line); margin-top: 12px; padding-top: 8px; }
.react-wrap { position: relative; display: inline-flex; align-items: center; gap: 8px; }
.react-main { display: inline; }
.react-btn { display: inline-flex; align-items: center; gap: 6px; background: none; border: none; box-shadow: none; padding: 6px 10px; margin: 0; min-height: 0; font-size: .92rem; font-weight: 600; color: var(--her-pink); cursor: pointer; font-family: 'Noto Serif Bengali', serif; }
.react-btn:hover, .react-btn:active { color: var(--purple); transform: none; box-shadow: none; }
.react-btn .react-ic { display: inline-flex; }
.react-btn .react-ic svg { width: 20px; height: 20px; display: block; }
.react-wrap.reacted-like .react-btn { color: #DD2D4A; }
.react-wrap.reacted-love .react-btn { color: var(--rose); }
.react-wrap.reacted-sad .react-btn { color: #F26A8D; }
.react-wrap.reacted-haha .react-btn { color: #DD2D4A; }
.react-picker { position: absolute; left: 0; bottom: calc(100% - 2px); display: none; gap: 4px; background: none; border: none; border-radius: 0; padding: 2px; box-shadow: none; z-index: 20; }
.react-picker::before { content: ""; position: absolute; left: -6px; right: -6px; top: 100%; height: 14px; }
.react-wrap:hover .react-picker, .react-wrap.open .react-picker { display: flex; }
.react-picker form { display: inline; }
.react-picker button { background: none; border: none; box-shadow: none; padding: 4px; margin: 0; min-height: 0; cursor: pointer; border-radius: 50%; line-height: 0; }
.react-picker button:hover, .react-picker button:active { transform: scale(1.25); box-shadow: none; }
.react-picker button svg { width: 32px; height: 32px; display: block; }
.react-counts { display: inline-flex; align-items: center; gap: 6px; margin-left: 2px; }
.react-counts .rc { display: inline-flex; align-items: center; gap: 3px; }
.react-counts .rc svg { width: 16px; height: 16px; display: block; }
.react-counts .rc b { font-size: .85rem; color: var(--muted); font-weight: 600; }
.react-counts .rc-total { font-size: .85rem; color: var(--muted); font-weight: 600; }

/* ——— গল্প-কার্ডের ফুটার: প্রতিক্রিয়া + কমেন্ট + ভিউ ———
   তিনটি আইকন + সংখ্যা, কোনো শব্দ নেই। সংখ্যায় চাপলে কে কী
   দিয়েছে, ফেসবুক-ধরনের ছোট পপওভারে। ভিউ-আইকন (মিনি কার্ডের)
   থিমের গোলাপিতে আনা — কমেন্ট/প্রতিক্রিয়ার আইকন হুবহু থাকে। */
.card-footer { display: flex; align-items: center; gap: 22px; margin-top: 12px; padding: 8px 10px 0; border-top: 1px solid var(--line); }
.card-footer .react-wrap { gap: 4px; }
.react-count { background: none; border: none; box-shadow: none; padding: 6px 2px; margin: 0; min-height: 0; font: inherit; font-size: .92rem; font-weight: 700; color: var(--her-pink); cursor: pointer; }
.feed-more { background: none; border: none; padding: 0; margin: 0; font: inherit; font-size: .8rem; font-weight: 400; line-height: 1.5; color: var(--her-pink); cursor: pointer; }
.feed-more:hover, .feed-more:active { background: none; color: var(--purple); box-shadow: none; transform: none; }
.feed-full p { margin: 0 0 10px; }
.react-count:hover, .react-count:active { color: var(--purple); background: none; transform: none; box-shadow: none; }
.card-ic { display: inline-flex; align-items: center; gap: 5px; color: var(--her-pink); text-decoration: none; font-size: .92rem; font-weight: 600; }
.card-ic svg { width: 20px; height: 20px; display: block; }
.card-ic b { font-weight: 700; color: var(--her-pink); }
.card-views svg path { fill: var(--rose); }
html[data-theme="dark"] .card-views svg path { fill: #f28bab; }
a.card-ic:hover, a.card-ic:active { color: var(--purple); }
a.card-ic:hover b, a.card-ic:active b { color: var(--purple); }
.react-who { position: absolute; left: 0; bottom: calc(100% + 8px); min-width: 180px; max-width: 260px; background: var(--card); border: 1px solid var(--line); border-radius: 14px; box-shadow: 0 8px 28px rgba(221, 45, 74, .18); padding: 10px 12px; z-index: 30; }
.rw-kind { display: flex; align-items: center; gap: 6px; margin-top: 6px; }
.rw-kind:first-child { margin-top: 0; }
.rw-kind svg { width: 18px; height: 18px; display: block; }
.rw-kind b { font-size: .88rem; color: var(--ink); }
.rw-kind span { font-size: .85rem; color: var(--muted); }
.rw-name { font-size: .88rem; color: var(--ink); padding: 2px 0 2px 24px; }
.act-btn { background: none; border: none; box-shadow: none; padding: 6px 10px; margin: 0; min-height: 0; font-size: .92rem; font-weight: 600; color: var(--her-pink); cursor: pointer; font-family: 'Noto Serif Bengali', serif; }
.act-btn:hover, .act-btn:active { color: var(--purple); transform: none; box-shadow: none; }
.act-btn svg { width: 20px; height: 20px; display: inline-block; vertical-align: -4px; color: var(--her-pink); }
.comment .cbody { flex: 1; min-width: 0; }
.comment .cbody p { margin: 2px 0 0; }

/* ——— ফর্ম ——— */
label { display: block; margin: 16px 0 6px; font-weight: 600; color: var(--rose); font-size: .95rem; }
input[type=text], input[type=password], input[type=email], select, textarea {
  width: 100%; padding: 11px 14px; border: 1.5px solid #e6c3cb; border-radius: 12px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem; background: #fff; color: var(--ink);
  transition: border-color .15s ease, box-shadow .15s ease;
}
/* ——— ড্রপডাউন: নীল নয়, আমাদের রং ———
   ব্রাউজারের নেটিভ নীল তীর আর নীল হাইলাইট সরিয়ে গোলাপি তীর বসানো
   হয়েছে; খোলা তালিকার অপশনগুলোও সাদা কার্ডে গোলাপি/কালি রঙে। */
select {
  -webkit-appearance: none; appearance: none;
  background-color: var(--card); color: var(--ink);
  padding-right: 38px; cursor: pointer;
  background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='12' height='8' viewBox='0 0 12 8'%3E%3Cpath d='M1 1l5 5 5-5' fill='none' stroke='%238e2a46' stroke-width='2' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E");
  background-repeat: no-repeat; background-position: right 14px center; background-size: 12px 8px;
}
select::-ms-expand { display: none; }
select option { background: var(--card); color: var(--ink); }
select option:checked, select option:hover { background: var(--line); color: var(--rose); }
select:focus, select:active { outline: none; border-color: var(--rose); background-color: var(--card); }
/* কাস্টম ড্রপডাউন — নেটিভ নীল পপআপ একদম নেই। সিলেক্ট করা রো হালকা
   পার্পেল, মাউস ঘোরালে (hover) গোলাপি — আমাদের সাইটের রং। */
.dd { position: relative; }
.dd select { display: none; }
.dd-btn {
  width: 100%; display: flex; align-items: center; justify-content: space-between; gap: 8px;
  background: var(--card); color: var(--ink); border: 1px solid var(--line); border-radius: 12px;
  padding: 10px 14px; font-family: inherit; font-size: .95rem; cursor: pointer; text-align: left;
}
.dd-btn:focus { outline: none; border-color: var(--rose); }
.dd-btn .dd-chev { flex: none; color: var(--rose); transition: transform .18s ease; }
.dd.open .dd-btn .dd-chev { transform: rotate(180deg); }
.dd-list {
  position: absolute; left: 0; right: 0; top: calc(100% + 6px); z-index: 50;
  background: var(--card); border: 1px solid var(--line); border-radius: 12px;
  box-shadow: 0 10px 30px rgba(221, 45, 74, .15); padding: 6px; display: none;
  max-height: 220px; overflow-y: auto;
}
.dd.open .dd-list { display: block; }
.dd-opt {
  padding: 10px 12px; border-radius: 8px; cursor: pointer; color: var(--ink); font-size: .95rem;
}
.dd-opt:hover { background: var(--line); color: var(--rose); }
.dd-opt.sel { background: #ece6f7; color: var(--purple); font-weight: 700; }
.dd-opt.sel:hover { background: var(--line); color: var(--rose); }
input[type=text]:focus, input[type=password]:focus, input[type=email]:focus, select:focus, textarea:focus {
  outline: none; border-color: var(--rose);
  box-shadow: 0 0 0 3px rgba(221, 45, 74, .12);
}
/* পাসওয়ার্ড চোখ — চাপলে লেখা পাসওয়ার্ড দেখা যায়, আবার চাপলে লুকায়। */
.pw-wrap { position: relative; display: block; }
.pw-wrap input { padding-right: 44px; }
.pw-eye { position: absolute; right: 8px; top: 0; bottom: 0; margin: auto 0; height: 32px; width: 32px; min-height: 0; flex: none; display: flex; align-items: center; justify-content: center; background: none; background-color: transparent; border: none; border-radius: 0; outline: none; padding: 0; cursor: pointer; color: var(--rose); box-shadow: none; transform: none; line-height: 0; }
.pw-eye:hover, .pw-eye:focus, .pw-eye:active { background: none; background-color: transparent; outline: none; box-shadow: none; transform: none; }
.pw-eye svg { width: 20px; height: 20px; display: block; }
.pw-eye .eye-off { display: none; }
.pw-eye.showing .eye-off { display: block; }
.pw-eye.showing .eye-on { display: none; }
/* ভুল ঘর — লাল বর্ডার আর লাল নির্দেশনা (NID/মোবাইল যাচাই)। */
.field-err { border-color: var(--rose) !important; box-shadow: 0 0 0 3px rgba(221, 45, 74, .12); }
.err-msg { color: var(--rose); font-size: .85rem; margin: 4px 0 0; }
textarea { min-height: 180px; line-height: 1.9; resize: vertical; }
input[type=checkbox] { width: 18px; height: 18px; accent-color: var(--rose); vertical-align: -3px; }
button, .btn {
  display: inline-flex; align-items: center; justify-content: center; gap: 8px;
  background: linear-gradient(135deg, var(--purple), var(--purple-deep));
  color: #fff; border: none; border-radius: 999px; padding: 11px 24px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem; font-weight: 600;
  cursor: pointer; margin-top: 14px; min-height: 48px;
  box-shadow: 0 4px 14px rgba(221, 45, 74, .30);
  transition: transform .15s ease, box-shadow .15s ease, background .15s ease, color .15s ease, border-color .15s ease;
  text-decoration: none;
}
/* হোভার নিয়ম — যেকোনো বোতামে মাউস গেলেই বেগুনি হয়; স্বাভাবিক রং গোলাপিই থাকে।
   মোবাইলে মাউস নেই, তাই ট্যাপেও (:active) একই বেগুনি হয়। */
button:hover, .btn:hover, button:active, .btn:active { color: #fff; transform: translateY(0); background: linear-gradient(135deg, var(--purple), var(--purple-deep)); box-shadow: 0 7px 16px rgba(136, 13, 30, .32); }
button:active, .btn:active { transform: translateY(0); }
.btn.gold { background: linear-gradient(135deg, var(--gold), #a87f22); color: #4a3410; }
.btn.gold:hover, .btn.gold:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; }
.btn.light { background: var(--blush-2); color: var(--rose); border: 1.5px solid var(--rose); box-shadow: 0 2px 8px rgba(221, 45, 74, .10); }
.btn.light:hover, .btn.light:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; border-color: var(--purple-deep); }
.btn.danger { background: #fbe9ee; color: #a33; border: 1.5px solid #c65b7a; box-shadow: 0 2px 8px rgba(221, 45, 74, .10); }
.btn.danger:hover, .btn.danger:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; border-color: var(--purple-deep); }
.btn-row { display: flex; flex-wrap: wrap; gap: 10px; align-items: stretch; }
.btn-row form { display: flex; }
.btn-row .btn, .btn-row button { margin-top: 0; }

/* ——— খালি অবস্থা ——— */
.empty { text-align: center; color: var(--muted); padding: 40px 12px; font-size: .95rem; }
.ad-img { max-width: 100%; border-radius: 12px; display: block; margin: 8px 0; }
.story-title { margin: 0 0 2px; }

/* ——— বিজ্ঞাপন তালিকার কার্ড: সব কার্ডে একই কাঠামো ——— */
/* বিজ্ঞাপন দেখার কার্ড — প্রিভিউ/হাউস ব্যানারের মতোই pv-banner ভাষা:
   ছবি কিনারা পর্যন্ত, ট্যাগ + চালু/বন্ধ পিল এক সারিতে, ভিজিট বোতাম,
   এক লাইন তথ্য, তারপর রেখার নিচে পরিচালনার বোতাম। */
.ad-view-head { display: flex; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 2px; }
.ad-view .pv-cta { margin: 10px 0 2px; }
.ad-view .meta { margin: 10px 0 0; }
.ad-manage { border-top: 1px solid var(--line); margin-top: 12px; padding-top: 12px; }
.ad-manage .btn-row { margin-top: 0; }

/* ——— ফিড-স্টাইল সারি (গল্পের তালিকা) ——— */
.row { display: flex; gap: 14px; align-items: flex-start; color: inherit; }
.row-cover {
  flex: none; width: 56px; height: 56px; border-radius: 14px;
  background: linear-gradient(135deg, #FBE7EE, #f3dde3);
  border: 1px solid var(--line);
  display: flex; align-items: center; justify-content: center;
  font-size: 1.4rem; font-weight: 700; color: var(--rose);
}
.row-body { flex: 1; min-width: 0; }
.row-title { display: block; font-size: 1.08rem; font-weight: 700; color: var(--ink); line-height: 1.5; }
.row-meta { display: block; font-size: .84rem; color: var(--muted); margin-top: 2px; font-variant-numeric: tabular-nums; }

/* ——— ফিড-সারি: বাক্স নয়, শুধু হালকা রেখায় আলাদা ——— */
.feed-row { display: block; padding: 20px 2px; border-bottom: 1px solid var(--line); color: inherit; }
.feed-row:last-child { border-bottom: none; }
.feed-row:hover .row-title { text-decoration: underline; }
.feed-row .row-title { font-size: 1.18rem; }
.feed-row .row-excerpt { display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; font-size: .94rem; color: var(--muted); line-height: 1.75; margin-top: 5px; }
.feed-row .row-counts { display: block; font-size: .84rem; color: var(--muted); margin-top: 6px; font-variant-numeric: tabular-nums; }
.row-actions { display: flex; gap: 18px; margin-top: 8px; }
.row-actions form { display: inline; }
.mini-btn { background: none; border: none; box-shadow: none; padding: 0; margin: 0; min-height: 0; font-size: .86rem; font-weight: 600; color: var(--muted); cursor: pointer; font-family: 'Noto Serif Bengali', serif; text-decoration: none; }
.mini-btn:hover, .mini-btn:active { color: var(--purple); transform: none; box-shadow: none; }
.mini-btn.danger { color: #a33; }
.mini-btn.danger:hover, .mini-btn.danger:active { color: var(--purple); }
.mini-btn.on { color: var(--rose); }

/* ——— কমেন্ট: বুদবুদ + ছোট অ্যাকশন ——— */
.comment .cbubble { background: var(--blush-2); border-radius: 4px 16px 16px 16px; padding: 9px 13px; }
.comment .cbubble p { margin: 3px 0 0; font-size: .96rem; }
.comment .cbubble b { color: var(--rose); }
.c-actions { display: flex; gap: 18px; margin: 6px 0 0 2px; align-items: center; }
.c-actions form { display: inline; }

/* ——— লেখার স্টুডিও (ডিসট্রাকশন-ফ্রি, সম্পাদকীয়) ———
   সংবাদপত্র/ম্যাগাজিনের লেখার ঘর ধাঁচে: শুধু লেখা — বাড়তি কিছু নেই।
   গল্পের নামের ওপরে কোনো দাগ নেই। প্রিভিউটাই পাতার একটাই উজ্জ্বল
   জিনিস; লেখার জায়গাটা ইচ্ছে করেই শান্ত। */
.card.studio { background: transparent; border: none; box-shadow: none; padding: 4px 2px; position: relative; }
.card.studio input[name=title] {
  border: none; border-bottom: 1px solid var(--line); border-radius: 0;
  background: transparent; padding: 10px 2px;
  font-size: 1.9rem; font-weight: 700; color: var(--ink); caret-color: var(--rose);
}
.card.studio input[name=title]::placeholder { color: #F49CBB; font-weight: 400; }
.card.studio input[name=title]:focus { box-shadow: none; border-bottom-color: var(--rose); }
.card.studio textarea {
  border: none; background: transparent; padding: 8px 2px;
  font-size: 1.08rem; line-height: 2; min-height: 420px; caret-color: var(--rose);
}
.card.studio textarea::placeholder { color: #F49CBB; }
.card.studio textarea:focus { box-shadow: none; }
.card.studio textarea::selection { background: rgba(221, 45, 74, .14); }

.studio-meta { display: grid; grid-template-columns: 1fr 1fr; gap: 0 18px; }
/* লেখক/ধরন — বাক্স নয়, শিরোনামের মতোই শান্ত আন্ডারলাইন */
.card.studio .studio-meta input, .card.studio .studio-meta select {
  border: none; border-bottom: 1px solid var(--line); border-radius: 0;
  background-color: transparent; padding: 8px 2px; box-shadow: none;
}
/* স্টুডিওর ধরন-ড্রপডাউন: আন্ডারলাইন রূপই থাকবে, তীরটা শুধু গোলাপি */
.card.studio .studio-meta select { background-position: right 2px center; padding-right: 26px; }
.card.studio .studio-meta input:focus, .card.studio .studio-meta select:focus {
  box-shadow: none; border-bottom-color: var(--rose);
}

@media (max-width: 520px) { .studio-meta { grid-template-columns: 1fr; } }

.card.studio { max-width: 640px; margin: 0 auto; }
.mini-label { font-size: .85rem; font-weight: 700; color: var(--muted); letter-spacing: .4px; margin: 2px 0 0; }
.empty-hero { text-align: center; padding: 48px 12px 12px; }
.empty-hero h2 { text-align: center; font-size: 1.5rem; margin: 0 0 8px; }
.empty-hero .eh-ic { width: 72px; height: 72px; border-radius: 50%; background: var(--blush-2); display: inline-flex; align-items: center; justify-content: center; color: var(--rose); margin-bottom: 16px; box-shadow: 0 0 0 1.5px rgba(221, 45, 74, .16); }
.empty-hero .eh-ic svg { width: 30px; height: 30px; }
.empty-hero p { color: var(--muted); margin: 0 0 20px; font-size: 1rem; }
/* সফলতার পাতা (আবেদন) — উপরে-নিচে অনেকটা ফাঁকা জায়গা, সবকিছু ঠিক মাঝখানে। */
.empty-hero.confirm { padding: 72px 16px 48px; }
.wc-row { display: flex; justify-content: flex-end; font-size: .82rem; color: var(--muted); margin-top: 6px; font-variant-numeric: tabular-nums; }

/* ——— কমেন্ট বক্স: ফেসবুক-স্টাইল — অবতার + বুদবুদ, লেবেল নয় ——— */
.cbox { display: flex; gap: 10px; margin-top: 16px; align-items: flex-start; }
.cbox-body { flex: 1; min-width: 0; background: var(--blush-2); border-radius: 16px; padding: 10px 12px 8px; }
.cbox-body input[type=text] { border: none; background: transparent; padding: 4px 2px; font-weight: 700; color: var(--rose); font-size: .95rem; box-shadow: none; }
.cbox-body textarea { border: none; background: transparent; padding: 4px 2px; min-height: 64px; font-size: .98rem; line-height: 1.8; box-shadow: none; resize: vertical; }
/* মন্তব্য-ঘর ছোট — ফিডের মন্তব্য-ঘরের মতো এক লাইন; উত্তর-ঘর যেমন ছিল তেমনই। */
.cbox > .cbox-body textarea { min-height: 40px; }
.cbox-body input[type=text]:focus, .cbox-body textarea:focus { border: none; outline: none; box-shadow: none; }
.cbox-foot { display: flex; justify-content: flex-end; }
.cbox-foot button { margin-top: 6px; min-height: 38px; padding: 7px 20px; font-size: .92rem; }

/* ——— টুলবার (খোঁজা + প্রাইমারি অ্যাকশন) ——— */
.toolbar { display: flex; gap: 10px; align-items: center; margin: 16px 0 4px; }
.toolbar input[type=search] {
  flex: 1; min-width: 0; padding: 10px 16px;
  border: 1.5px solid #e6c3cb; border-radius: 999px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem;
  background: var(--card); color: var(--ink);
  box-shadow: 0 2px 10px rgba(221, 45, 74, .07);
}
.toolbar input[type=search]:focus { outline: none; border-color: var(--rose); box-shadow: 0 4px 16px rgba(221, 45, 74, .12); }
.toolbar .btn { margin-top: 0; flex: none; white-space: nowrap; }

/* ——— লেখক-তালিকা: গোল খোঁজার বাক্স + গোছানো সারি ——— */
.search-box { display: flex; align-items: center; gap: 8px; flex: 1; min-width: 0; background: var(--blush-2); border: 1.5px solid #e6c3cb; border-radius: 999px; padding: 0 14px; margin: 0; box-shadow: 0 2px 10px rgba(221, 45, 74, .07); }
.search-box svg { width: 17px; height: 17px; flex: none; color: var(--rose); }
.search-div { width: 1px; height: 20px; background: var(--line); flex: none; }
.search-box input[type=search] { border: none; padding: 7px 0; background: transparent; flex: 1; min-width: 0; font-family: 'Noto Serif Bengali', serif; font-size: 1rem; color: var(--ink); }
.search-box input[type=search]:focus { outline: none; box-shadow: none; }
.search-box:focus-within { border-color: var(--rose); box-shadow: 0 4px 16px rgba(221, 45, 74, .12); }
.writers-toolbar { margin: 18px 0 6px; }
.wsearch { position: relative; flex: 1; min-width: 0; }
.wsearch .search-box { padding: 2px 18px 2px 16px; box-shadow: 0 6px 24px rgba(221, 45, 74, .08); }
.wsearch .search-box:focus-within { border-color: var(--rose-deep); box-shadow: 0 6px 24px rgba(221, 45, 74, .16); }
.wsearch-sug { position: absolute; top: calc(100% + 6px); left: 0; right: 0; background: var(--card); border: 1px solid var(--line); border-radius: 16px; box-shadow: 0 12px 32px rgba(136, 13, 30, .16); padding: 6px; z-index: 40; }
.wsearch-sug button { display: flex; align-items: center; gap: 10px; width: 100%; background: none; border: none; padding: 10px 12px; font: inherit; font-size: .95rem; color: var(--ink); cursor: pointer; text-align: left; border-radius: 10px; min-height: 0; margin-top: 0; box-shadow: none; }
.wsearch-sug button:hover, .wsearch-sug button:active { background: var(--blush-2); color: var(--rose); transform: none; box-shadow: none; }
.wsearch-sug button svg { width: 16px; height: 16px; flex: none; color: var(--muted); }
.wsearch-sug button b { color: var(--rose); font-weight: 700; }
#writersList .w-row { flex-wrap: wrap; row-gap: 2px; }
#writersList .w-row .er-body { flex: 1 1 calc(100% - 62px); }
#writersList .w-row .row-actions { flex: 1 1 100%; justify-content: flex-end; margin-top: 0; gap: 16px; }
/* ——— লেখক-কার্ড (ইলাস্ট্রেটর রেফারেন্স): বর্গাকার ছবি, নাম + ভেরিফায়েড
   ব্যাজ + পেন্সিল, ছোট ধূসর ইমেইল, নিচে পরিসংখ্যান। ডেস্কটপে ৪,
   মোবাইলে ২ কলাম। ছবি Cloudinary URL-ই, লিংক ঘর কোথাও নেই। ——— */
.writer-grid { display: grid; grid-template-columns: repeat(3, 1fr); gap: 26px 18px; margin-top: 18px; }
.writer-card { min-width: 0; background: var(--card); border-radius: 28px; padding: 12px 12px 18px; }
.wc-photo { display: block; aspect-ratio: 1 / 1; border-radius: 10%; overflow: hidden; background: var(--blush-2); border: 1px solid rgba(221,45,74,.28); }
.wc-photo img { width: 100%; height: 100%; object-fit: cover; display: block; }
.wc-photo-fallback { width: 100%; height: 100%; display: flex; align-items: center; justify-content: center; background: linear-gradient(135deg, var(--rose-soft), var(--rose)); color: #fff; font-size: 3rem; font-weight: 700; }
.wc-photo:hover img, .wc-photo:active img { opacity: .92; }
.wc-name-row { display: flex; align-items: center; gap: 8px; margin-top: 16px; padding-left: 10px; min-width: 0; }
.wc-name { font-weight: 700; color: var(--ink); font-size: 1.02rem; text-decoration: none; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.wc-name:hover, .wc-name:active { color: var(--purple); }
.wc-verified { width: 20px; height: 20px; flex: none; }
.wc-verified svg { width: 100%; height: 100%; display: block; }
.wc-edit { color: var(--her-pink); flex: none; display: inline-flex; padding: 2px; border-radius: 6px; }
.wc-edit svg { width: 17px; height: 17px; display: block; }
.wc-edit:hover, .wc-edit:active { color: var(--purple); }
.wc-email { font-size: .85rem; color: var(--muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; margin-top: 6px; padding-left: 10px; }
.wc-stats { display: flex; flex-wrap: wrap; gap: 24px; margin-top: 16px; color: var(--muted); font-size: .85rem; padding-left: 10px; }
.wc-stat { display: inline-flex; align-items: center; gap: 7px; }
.wc-stat svg { width: 17px; height: 17px; display: block; color: var(--rose); }
html[data-theme="dark"] .wc-stat svg { color: #f28bab; }
.wc-stat b { font-weight: 400; color: var(--ink); }
.wc-admin { display: flex; gap: 14px; margin-top: 8px; }
.wc-admin-btn { display: inline-flex; align-items: center; justify-content: center; gap: 8px; width: 100%; background: var(--blush-2); border: 1.5px solid var(--rose); color: var(--rose); border-radius: 999px; padding: 11px 20px; font: inherit; font-size: .95rem; font-weight: 700; cursor: pointer; box-shadow: 0 2px 8px rgba(221, 45, 74, .08); }
.wc-admin-btn:hover, .wc-admin-btn:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); border-color: var(--purple-deep); color: #fff; transform: translateY(0); box-shadow: 0 7px 16px rgba(136, 13, 30, .32); }
.wc-admin-btn.danger { border-color: #c05a7a; color: #a83a5c; background: #fbe9ee; }
.wc-admin-btn.danger:hover, .wc-admin-btn.danger:active { background: linear-gradient(135deg, #a83a5c, #7a2440); border-color: #7a2440; color: #fff; }
/* ——— লেখক-প্রোফাইল (কার্ডের নকশাই বড় করে) + ফেসবুক-ধরনের ফিড ——— */
/* প্রোফাইলের ওপরের ফেরার বোতাম — ছোট গোলাপি পিল, তির-চিহ্ন + লেখা;
   সস্তা "←" লেখা-লিংক নয়, আসল বোতাম। */
.profile-back { display: flex; justify-content: flex-start; margin: 2px 0 4px; }
.back-btn { display: inline-flex; align-items: center; gap: 6px; background: var(--blush-2); border: 1.5px solid var(--her-pink); color: var(--her-pink); border-radius: 999px; padding: 7px 16px; font-size: .88rem; font-weight: 700; text-decoration: none; box-shadow: 0 2px 8px rgba(221, 45, 74, .10); }
.back-btn:hover, .back-btn:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); border-color: var(--purple-deep); color: #fff; }
.back-btn:hover svg path, .back-btn:active svg path { fill: #fff; }
.back-btn svg { width: 23px; height: 16px; flex: none; }
.page-back { margin: 2px 0 14px; }
.writer-profile { display: flex; flex-direction: column; align-items: center; text-align: center; padding: 24px 12px 10px; }
.writer-profile .wc-photo { width: 100%; max-width: 320px; }
.writer-profile .wc-name-row { margin-top: 16px; padding-left: 0; justify-content: center; }
.writer-profile .wc-email { padding-left: 0; margin-top: 6px; }
.writer-profile .wc-stats { padding-left: 0; margin-top: 16px; justify-content: center; flex-wrap: wrap; }
.writer-profile .wc-admin { margin-top: 10px; }
.feed-post { margin-top: 16px; padding: 18px; }
.feed-post { max-width: 52rem; margin-left: auto; margin-right: auto; }
.feed-post .story-cover { border-radius: 14px; margin: 10px 0 4px; }
.feed-post h3 { margin: 2px 0 6px; }
.feed-post .row-excerpt { margin-top: 6px; }
.feed-post .btn-row { margin-top: 10px; }

/* ——— লেখক হোমের ফিড: একটাই কলাম, ছবির কিনারা পর্যন্ত লাইন ———
   প্রিভিউ ২ লাইন (গেটওয়ের ফিডের মতো .98rem/1.9); নামের পাশে
   ভেরিফায়েড টিক। */
.wh-post h3 a { color: var(--ink); text-decoration: none; }
.wh-post h3 a:hover, .wh-post h3 a:active { color: var(--rose); }
.wh-cap { margin: 6px 0 0; font-size: .98rem; color: var(--ink); line-height: 1.9; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
.pv-who .wh-who-name { display: flex; align-items: center; gap: 5px; }
.pv-who .wh-who-name .wc-verified { width: 18px; height: 18px; }
@media (max-width: 640px) { .writer-grid { grid-template-columns: 1fr; gap: 22px; } }
.w-pill { font-size: .72rem; font-weight: 600; padding: 1px 9px; border-radius: 999px; vertical-align: 1px; margin-left: 6px; white-space: nowrap; }
.w-pill.on { background: #f6e3e8; color: var(--rose); border: 1px solid #eccdd6; }
.w-pill.off { background: #f0e6e8; color: var(--muted); border: 1px solid #e0cdd2; }

/* ——— টোস্ট ফিডব্যাক ———
   নরম পিল (বোতামের মতো): হালকা ব্লাশ পটভূমি + গোলাপি লেখা — হঠাৎ
   গাঢ় লাল/গোলাপি পপ-আপ নয়, ধীরে ফুটে ওঠে, ধীরে মিলিয়ে যায়। */
@keyframes toast-in { from { opacity: 0; transform: translateY(6px); } to { opacity: 1; transform: translateY(0); } }
.toasts {
  position: fixed; bottom: calc(96px + env(safe-area-inset-bottom)); top: auto; left: 50%; transform: translateX(-50%); z-index: 60;
  display: flex; flex-direction: column; gap: 8px; align-items: center;
  width: max-content; max-width: calc(100vw - 32px); pointer-events: none;
}
.toast {
  background: var(--blush-2); color: var(--rose); border: 1px solid var(--line);
  border-radius: 999px; padding: 10px 20px;
  font-size: .95rem; box-shadow: 0 6px 18px rgba(221, 45, 74, .12);
  transition: opacity .6s ease, transform .6s ease;
  animation: toast-in .6s ease;
  max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
}

/* ——— বিজ্ঞাপন পাতা: মাথা (শিরোনাম + সারাংশ এক কার্ডে) ——— */
.ads-head { background: var(--card); border: 1px solid var(--line); border-radius: 20px; padding: 18px 16px 16px; margin-bottom: 20px; box-shadow: 0 6px 20px rgba(221, 45, 74, .07); }
.ads-head-top { display: flex; align-items: center; gap: 12px; margin-bottom: 16px; }
.ads-head-ic { width: 40px; height: 40px; border-radius: 50%; background: var(--rose); display: inline-flex; align-items: center; justify-content: center; flex: none; }
.ads-head-ic svg { width: 20px; height: 20px; }
.ads-head-top h2 { font-size: 1.35rem; margin: 0; color: var(--ink); }
.ads-head .adm-kpi { margin: 0; }
.ads-head .adm-kpi .kpi { background: var(--blush-2); border: none; }
.ads-head .adm-kpi .num { font-size: 1.6rem; }
/* ——— বিজ্ঞাপন পাতা: খালি অবস্থা (আইকন + এক লাইন) ——— */
.ads-empty { display: flex; flex-direction: column; align-items: center; text-align: center; gap: 10px; padding: 30px 16px; background: var(--card); border: 1px dashed var(--line); border-radius: 18px; color: var(--muted); font-size: .92rem; margin: 0 0 8px; }
.ads-empty-ic { width: 48px; height: 48px; border-radius: 50%; background: var(--rose); display: inline-flex; align-items: center; justify-content: center; }
.ads-empty-ic svg { width: 22px; height: 22px; }

/* ——— বিজ্ঞাপন: একটাই শান্ত কলাম — উপরে ফিডের মতো প্রিভিউ, নিচে ফর্ম ——— */
.composer { margin-top: 24px; }
.pv-label { display: flex; justify-content: flex-end; margin: 4px 2px 10px; }
.pv-state { font-size: .78rem; color: var(--rose); background: var(--blush-2); border: 1px solid var(--line); border-radius: 999px; padding: 2px 10px; white-space: nowrap; }
.pv-feedhead { display: flex; align-items: center; gap: 10px; padding: 0 4px 10px; }
/* ফিডের মাথায় লেখকের ছবি — ৩৮px গোল অবতার; নইলে বড় ছবি স্বাভাবিক
   সাইজে এসে কার্ড ভেঙে ফেলত (লেখক-প্রোফাইলের গল্পগুলোয় এটাই হয়েছিল)। */
.pv-feedhead img { width: 38px; height: 38px; border-radius: 50%; object-fit: cover; flex: none; display: block; }
/* ফিড-পোস্টের ভেতরে কোনো ছবিই কার্ডের চওড়া ছাড়াতে পারবে না। */
.feed-post img { max-width: 100%; }
.pv-avatar { width: 38px; height: 38px; border-radius: 50%; background: linear-gradient(135deg, var(--rose-soft), var(--rose)); color: #fff; display: flex; align-items: center; justify-content: center; font-weight: 700; font-size: 1.05rem; flex: none; }
.pv-feedhead .pv-who { line-height: 1.35; }
.pv-feedhead .pv-who b { color: var(--rose); font-size: .95rem; display: block; }
.pv-feedhead .pv-who span { font-size: .8rem; color: var(--muted); }
.pv-banner { display: block; background: #fff; border: 1px solid var(--line); border-radius: 18px; overflow: hidden; box-shadow: 0 6px 20px rgba(221, 45, 74, .08); cursor: default; margin: 16px 0; }
.pv-media { position: relative; aspect-ratio: 16 / 9; overflow: hidden; background: linear-gradient(135deg, #b23a5e 0%, #DD2D4A 55%, #5f1a30 100%); }
.pv-media img, .pv-media video { width: 100%; height: 100%; object-fit: cover; display: block; }
.pv-ph { position: absolute; inset: 0; display: flex; align-items: center; justify-content: center; }
.pv-ph svg { width: 64px; height: 64px; opacity: .9; }
.pv-body { padding: 12px 14px 14px; }
.pv-tag { font-size: .72rem; color: var(--muted); letter-spacing: 1px; }
.pv-title { font-size: 1.05rem; font-weight: 700; color: var(--rose-deep); margin: 2px 0; line-height: 1.5; }
.pv-text { font-size: .92rem; color: var(--ink); margin: 0 0 10px; }
.pv-text.ph, .pv-title.ph { color: var(--muted); font-style: italic; font-weight: 400; }
.pv-cta { display: inline-flex; align-items: center; gap: 6px; background: var(--blush-2); border: 1.5px solid var(--her-pink); color: var(--her-pink); border-radius: 999px; padding: 7px 16px; font-size: .88rem; font-weight: 600; box-shadow: 0 2px 8px rgba(221, 45, 74, .10); }
.pv-cta:hover, .pv-cta:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); border-color: var(--purple-deep); color: #fff; }
.pv-cta:hover svg path, .pv-cta:active svg path { fill: #fff; }
.pv-cta svg { width: 16px; height: 16px; flex: none; }
.pv-cta-ghost { background: transparent; border-color: var(--line); }
.pv-cta-ghost:hover, .pv-cta-ghost:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); border-color: var(--purple-deep); color: #fff; }
.link-line { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.bk-ic { color: var(--rose); display: inline-flex; vertical-align: -3px; }
.bk-ic svg { width: 15px; height: 15px; }

/* ——— বিজ্ঞাপন ফর্ম: প্রশস্ত ফাঁকা জায়গা, একটাই স্পষ্ট ক্রম ——— */
.composer .card { padding: 18px 20px 22px; margin-top: 16px; }
.ads-house-form { margin-top: 16px; }
/* "ব্যানার বদলান" বোতাম — ওপরের ঘর থেকে আলাদা সারিতে, নিচে নামানো: লিংক
   ঘরের সঙ্গে লেগে থাকবে না, ওপরে ২০px ফাঁকা নিয়ে নিজের জায়গায় থাকবে। */
.ads-house-form .btn-solid { margin-top: 20px; }
/* /ads পেজ গোছানো — সব কার্ড একই ছন্দে: ব্যানারের নিচে ১২px, কার্ডের
   ভেতরে একই প্যাডিং, মেটা লাইনের ওপরে ফাঁকা, বোতামের সারিতে একই ব্যবধান। */
.ads-house-form label:first-of-type { margin-top: 2px; }

/* ——— বিজ্ঞাপন: বিকাশ বাক্স + হিসাব ——— */
.bkash-box { background: var(--blush-2); border: 1px solid var(--line); border-radius: 14px; padding: 12px 14px; }
.bkash-note { margin: 6px 0 0; font-size: .92rem; color: var(--ink); line-height: 1.6; }
.bkash-note b { color: var(--rose); }
.bk-amt { display: inline-block; margin-top: 6px; font-weight: 700; color: var(--rose); font-size: 1.05rem; }
.acc-card { background: var(--card); border: 1px solid var(--line); border-radius: 18px; padding: 6px 18px 14px; }
.acc-row { padding: 12px 2px; border-bottom: 1px solid var(--line); }
.acc-t { display: block; font-weight: 700; color: var(--ink); }
.acc-meta { display: block; font-size: .85rem; color: var(--muted); margin-top: 3px; }
.acc-total { display: flex; align-items: baseline; justify-content: space-between; padding: 14px 2px 4px; font-weight: 700; color: var(--ink); }
.acc-total > span:last-child { font-size: 1.4rem; color: var(--rose); }
.composer h3 { font-size: 1.25rem; color: var(--rose); margin: 0 0 4px; }
.field { margin-top: 22px; }
.field > label { margin: 0 0 7px; font-size: .92rem; }
.char-count { float: right; font-size: .82rem; color: var(--muted); font-weight: 400; }
.char-count.over { color: #a33; }
.file-drop {
  display: block; border: 1.5px dashed #e0b8c2; border-radius: 18px;
  padding: 28px 16px 24px; text-align: center; background: #fff; cursor: pointer;
  transition: border-color .15s ease, background .15s ease, box-shadow .15s ease;
}
.file-drop:hover, .file-drop.drag { border-color: var(--rose); background: #FFF7F9; box-shadow: 0 0 0 3px rgba(221, 45, 74, .08); }
.file-drop .fd-ic { color: var(--rose); margin-bottom: 6px; }
.file-drop .fd-ic svg { width: 28px; height: 28px; }
.file-drop .fd-t { font-weight: 700; color: var(--rose); font-size: 1.02rem; }
.file-drop .fd-s { font-size: .88rem; color: var(--muted); margin-top: 2px; }
.file-drop input[type=file] { display: none; }
.file-picked { align-items: center; gap: 10px; margin-top: 10px; background: var(--blush-2); border: 1px solid var(--line); border-radius: 12px; padding: 8px 10px; }
.file-picked img { width: 56px; height: 42px; object-fit: cover; border-radius: 8px; flex: none; }
.file-picked .file-kind { width: 56px; height: 42px; border-radius: 8px; background: linear-gradient(135deg, var(--rose-soft), var(--rose)); color: #fff; display: flex; align-items: center; justify-content: center; font-size: .8rem; font-weight: 700; flex: none; }
#mediaName { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-size: .88rem; color: var(--rose); }
#mediaRemove { background: transparent; color: var(--rose); box-shadow: none; padding: 4px 8px; min-height: 0; margin-top: 0; font-size: .88rem; }
#mediaRemove:hover, #mediaRemove:active { background: transparent; color: var(--purple); transform: none; box-shadow: none; }
.switch-row { display: flex; align-items: center; justify-content: space-between; gap: 12px; margin: 24px 0 4px; }
.switch-row .sw-text b { display: block; color: var(--rose); font-weight: 600; font-size: .95rem; }
.switch-row .sw-text span { display: block; color: var(--muted); font-size: .82rem; }
.switch { position: relative; width: 52px; height: 30px; flex: none; margin: 0; }
.switch input[type=checkbox] { position: absolute; inset: 0; opacity: 0; width: 100%; height: 100%; margin: 0; cursor: pointer; }
.switch .knob { position: absolute; inset: 0; background: #e8cdd4; border-radius: 999px; transition: background .2s ease; }
.switch .knob::after { content: ""; position: absolute; top: 3px; left: 3px; width: 24px; height: 24px; background: #fff; border-radius: 50%; box-shadow: 0 1px 4px rgba(0,0,0,.2); transition: transform .2s ease; }
.switch input[type=checkbox]:checked + .knob { background: linear-gradient(135deg, var(--rose), var(--rose-deep)); }
.switch input[type=checkbox]:checked + .knob::after { transform: translateX(22px); }
.switch input[type=checkbox]:focus-visible + .knob { box-shadow: 0 0 0 3px rgba(221, 45, 74, .25); }
.composer form > button[type=submit] { width: 100%; margin-top: 24px; }
/* মোবাইল-ফার্স্ট — ফোনে (≤520px) বিজ্ঞাপনের প্রিভিউ আর ফর্ম হালকা, ছিমছাম:
   কম প্যাডিং, ছোট লেখা, বাড়তি কিছু নয় — কম্পিউটারের সাজ ছোট করা নয়। */
@media (max-width: 520px) {
  .composer { margin-top: 12px; }
  .composer .card { padding: 22px 16px 24px; }
  .pv-feedhead { padding: 0 2px 8px; }
  .pv-body { padding: 10px 12px 12px; }
  .pv-title { font-size: .98rem; }
  .pv-text { font-size: .88rem; margin-bottom: 8px; }
  .pv-cta { padding: 7px 14px; font-size: .86rem; }
  .pv-tag { font-size: .68rem; }
}

@media (max-width: 680px) {
  .main-nav a .lbl-long { display: none; }
  .main-nav a .lbl-short { display: inline; }
  .main-nav a { padding: 8px 10px; font-size: .86rem; gap: 6px; }
  .nav-profile-btn { padding: 8px 10px; font-size: .86rem; gap: 6px; }
  header h1 { font-size: 1.4rem; }
  main { padding: 26px 14px calc(128px + env(safe-area-inset-bottom)); }
  .stat .num { font-size: 1.5rem; }
}
@media (max-width: 520px) {
  .home-stats { grid-template-columns: 1fr 1fr; }
  .home-stats .stat-views { grid-column: 1 / -1; border-bottom: 1px solid var(--line); padding-bottom: 12px; margin-bottom: 4px; }
  .home-stats .stat:nth-child(2), .home-stats .stat:nth-child(4) { border-left: none; padding-left: 0; }
}
@media (max-width: 520px) {
  .main-nav { gap: 4px; padding: 5px; }
  form button[type=submit] { width: 100%; }
  .btn-row .btn, .btn-row button { flex: 1 1 auto; }
}

/* ——— সম্পাদকীয়: একটাই উজ্জ্বল উচ্চারণ, বাকি সব শান্ত ——— */
.btn-solid {
  display: inline-flex; align-items: center; justify-content: center; gap: 8px;
  background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; border: none; border-radius: 999px;
  padding: 11px 26px; margin-top: 0; font-family: 'Noto Serif Bengali', serif;
  font-size: 1rem; font-weight: 600; cursor: pointer; min-height: 46px;
  text-decoration: none; transition: background .15s ease;
  box-shadow: 0 4px 14px rgba(221, 45, 74, .30);
}
.btn-solid:hover, .btn-solid:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); }
/* লেখক হোন ফর্মের জমা বোতাম — ওপরের ঘরের (পাসওয়ার্ড) সঙ্গে জুড়ে থাকবে না:
   নিজের আলাদা সারিতে, ওপরে ২৪px ফাঁকা জায়গা নিয়ে, ফর্মের নিচে একা থাকবে। */
#joinForm > button[type=submit] { margin-top: 24px; }
.join-submit { margin-top: 28px; padding-top: 4px; clear: both; display: block; }
.join-submit > button[type=submit] { margin-top: 0; }
/* লেখক হোন ফর্মের ছবির বাক্স — স্ক্রিনশটের মতো ড্র্যাগ-ড্রপ বাক্স, কিন্তু ডানে-বামে
   কমানো (সর্বোচ্চ ৩৬০px, কার্ডের মাঝখানে)। "ছবি এখানে টেনে এনে ছাড়ুন, অথবা"
   + "ছবি বেছে নিন" বোতাম। ছবি বাছলেই আমাদের লাইব্রেরি নীরবে স্কয়ার করে নেয়
   (প্রিভিউ object-fit: cover) — কাটা/জুম/ক্রপ কিছুই দেখা যায় না। */
.join-photo { margin: 2px 0 0; }
.join-photo-box { position: relative; display: flex; align-items: center; justify-content: center; width: 100%; max-width: 360px; margin: 0 auto;
  aspect-ratio: 1 / 1; border: 1.5px dashed #d8a7b4; border-radius: 16px; background: #FFFFFF;
  padding: 20px 16px 18px; text-align: center; cursor: pointer; color: var(--rose); overflow: hidden; }
.join-photo-box:hover, .join-photo-box.drag { border-color: var(--rose); background: #FFF7F9; }
.join-photo-ph { display: flex; flex-direction: column; align-items: center; gap: 8px; }
.join-photo-ph small { color: var(--muted); font-size: .9rem; font-weight: 400; }
.join-photo-pick { display: inline-flex; align-items: center; justify-content: center; background: var(--rose);
  color: #fff; border-radius: 999px; padding: 9px 24px; font-weight: 600; font-size: .95rem; }
.join-photo-box img { position: absolute; inset: 0; width: 100%; height: 100%; object-fit: cover; display: none; }
.join-photo-box.has-photo img { display: block; }
.join-photo-box.has-photo .join-photo-ph { display: none; }
.join-photo-x { position: absolute; top: 8px; right: 8px; width: 26px; height: 26px; border-radius: 50%;
  background: rgba(136, 13, 30, .75); color: #fff; border: none; font-size: 1rem; line-height: 1;
  display: none; align-items: center; justify-content: center; cursor: pointer; margin: 0; padding: 0; min-height: 0; box-shadow: none; z-index: 2; }
.join-photo-box.has-photo .join-photo-x { display: flex; }
/* ছবির বাক্সের নিচের "ক্রপ করুন" বোতাম — ছবি থাকলেই দেখা যায়। */
.crop-open-btn { display: none; align-items: center; justify-content: center; gap: 6px; margin: 10px auto 0; background: var(--blush-2); border: 1.5px solid var(--rose); color: var(--rose); border-radius: 999px; padding: 8px 18px; font: inherit; font-size: .9rem; font-weight: 700; cursor: pointer; box-shadow: 0 2px 8px rgba(221, 45, 74, .10); }
.crop-open-btn:hover, .crop-open-btn:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); border-color: var(--purple-deep); color: #fff; }
.crop-open-btn svg { width: 15px; height: 15px; flex: none; }
.join-photo-box.has-photo ~ .crop-open-btn { display: inline-flex; }
/* লেখক হোন কার্ড — মাথার শিরোনাম মাঝখানে, গোলাপি, শান্ত ফাঁকা জায়গা। */
.join-card h2 { text-align: center; color: var(--rose); margin: 2px 0 4px; font-size: 1.45rem; }
.btn-quiet {
  display: inline-flex; align-items: center; gap: 6px;
  background: none; border: none; box-shadow: none; padding: 8px 2px; margin: 0;
  min-height: 0; font-family: 'Noto Serif Bengali', serif; font-size: .95rem;
  font-weight: 600; color: var(--rose); cursor: pointer; text-decoration: none;
}
.btn-quiet:hover, .btn-quiet:active { color: var(--purple); transform: none; box-shadow: none; }

/* ——— হোমের ফিচার গল্প: পাতার একটাই বড় উচ্চারণ ——— */
.feature { display: block; padding: 8px 2px 24px; border-bottom: 1px solid var(--line); margin-bottom: 4px; color: inherit; }
.feature .row-title { font-size: 1.5rem; line-height: 1.5; }
.feature:hover .row-title { text-decoration: underline; }
.feature .row-excerpt { display: -webkit-box; -webkit-line-clamp: 3; -webkit-box-orient: vertical; overflow: hidden; font-size: 1rem; color: var(--muted); line-height: 1.8; margin-top: 6px; }


/* ——— স্টুডিও: জমা বোতাম ডানে — পাতার একটাই গাঢ় বোতাম ——— */
.studio-foot { text-align: right; margin-top: 26px; }
.studio-foot .btn-solid { margin-top: 0; box-shadow: 0 8px 20px rgba(221, 45, 74, .22); }
.card.studio label { display: block; color: var(--muted); font-size: .8rem; letter-spacing: .6px; margin: 14px 0 2px; }
.card.studio .studio-meta label { margin-top: 10px; }
.card.studio input[name=chapter_title] {
  border: none; border-bottom: 1px solid var(--line); border-radius: 0;
  background: transparent; padding: 6px 2px;
  font-size: 1.05rem; font-weight: 600; color: var(--ink); caret-color: var(--rose);
}
.card.studio input[name=chapter_title]::placeholder { color: #F49CBB; font-weight: 400; }
.card.studio input[name=chapter_title]:focus { box-shadow: none; border-bottom-color: var(--rose); }
/* প্রিভিউর শিরোনাম — ছোট লেবেল, পাশে হালকা রেখা (শুধু স্টুডিওতে; বিজ্ঞাপনের .sec ছোঁয়া হয়নি) */
.sec-studio { display: flex; align-items: center; gap: 12px; margin: 38px 0 14px; }
.sec-studio span { font-size: .82rem; font-weight: 700; letter-spacing: 1.2px; color: var(--rose); white-space: nowrap; }
.sec-studio::after { content: ""; flex: 1; height: 1px; background: var(--line); }

/* ——— শিরোনামের পাশে ছোট গোলাপি সংখ্যা — পাতার একটাই উচ্চারণ ——— */
.h2-count { color: var(--rose); font-size: 1.6rem; }

/* ——— নতুন ভিজ্যুয়াল সিস্টেম: বইয়ের কভার + হিরো ———
   শুধু হোম / তালিকা / গল্প / লেখা / কমেন্ট পেজে ব্যবহৃত হয়।
   বিজ্ঞাপনের পেজের ক্লাসগুলো (.composer, .pv-*, .file-drop) ছোঁয়া হয়নি। */
.cover {
  position: relative; overflow: hidden; flex: none;
  display: flex; align-items: center; justify-content: center;
  color: #fff; font-weight: 700;
  background: linear-gradient(150deg, #b23a5e 0%, #DD2D4A 55%, #5f1a30 100%);
  box-shadow: inset 0 0 0 1px rgba(255,255,255,.22), 0 8px 20px rgba(221,45,74,.28);
}
.cover::before {
  content: ""; position: absolute; width: 220%; height: 220%; left: -70%; top: -90%;
  background: radial-gradient(circle at 30% 30%, rgba(255,255,255,.22), transparent 55%);
}
.cover::after {
  content: ""; position: absolute; right: 12px; bottom: 10px; width: 34px; height: 3px;
  background: #e6cf9a; border-radius: 99px;
}
.cover.cv-1 { background: linear-gradient(150deg, #c98a2e 0%, #a86a1e 55%, #6e4410 100%); }
.cover.cv-2 { background: linear-gradient(150deg, #7a5c8a 0%, #5d3f6e 55%, #3c2647 100%); }
.cover.cv-3 { background: linear-gradient(150deg, #4a7a6a 0%, #2f5d4e 55%, #1d4034 100%); }
.cover span { position: relative; z-index: 1; }
.cover-thumb { width: 64px; height: 84px; border-radius: 12px; font-size: 1.9rem; }
.cover-thumb span { font-size: 1.9rem; }
.cover-img-thumb { width: 64px; height: 84px; object-fit: cover; border-radius: 12px; flex: none; }
.hero-cover { position: relative; z-index: 1; display: block; width: 100%; height: 200px; object-fit: cover; border-radius: 16px; margin-bottom: 14px; }
.story-cover { width: 100%; max-height: 340px; object-fit: cover; border-radius: 18px; display: block; margin: 4px 0 14px; }
.list-cover { width: 64px; height: 84px; object-fit: cover; border-radius: 12px; flex: none; }
.feed-row.has-cover { display: flex; gap: 14px; align-items: flex-start; }
.feed-row.has-cover .feed-row-body { flex: 1; min-width: 0; }
/* ——— কভার: লেখার জায়গা থেকে আলাদা, নরম কার্ডে ——— */
.cover-field { margin-top: 20px; background: #fff; border: 1px solid var(--line); border-radius: 20px; padding: 18px 16px 16px; }
.cover-field > label { margin: 0 0 10px; }
.cover-field > input[type=text] { margin-top: 2px; }
.cover-or { display: flex; align-items: center; gap: 10px; color: var(--muted); font-size: .82rem; margin: 14px 0 10px; }
.cover-or::before, .cover-or::after { content: ""; flex: 1; height: 1px; background: var(--line); }
/* ——— কভার প্রিভিউ: ফিডের গল্প যেমন দেখাবে, ঠিক তেমন — পাতার একটাই উজ্জ্বল জিনিস ——— */
.cv-preview { background: var(--card); border: 1px solid #ecd0d8; border-radius: 20px; overflow: hidden; margin: 12px 0 4px; box-shadow: 0 16px 38px rgba(221, 45, 74, .13); }
.cv-preview .cv-img { width: 100%; max-height: 260px; object-fit: cover; display: block; }
.cv-preview .cv-body { padding: 14px 16px 16px; }
.cv-preview .cv-title { font-size: 1.22rem; font-weight: 700; color: var(--ink); line-height: 1.5; }
.cv-preview .cv-title.cv-ph { color: var(--muted); font-weight: 400; }
.cv-preview .cv-meta { font-size: .84rem; color: var(--muted); margin-top: 2px; }
.cv-preview .cv-text { font-size: .95rem; color: var(--ink); line-height: 1.9; margin-top: 8px; font-family: 'Noto Serif Bengali', serif; text-align: left; }
.cv-preview .cv-text p { margin: 0 0 10px; }
.cv-preview .cv-text p:last-child { margin-bottom: 0; }
.cv-preview .cv-empty { color: var(--muted); font-size: .9rem; margin-top: 8px; }
.cv-preview .cv-more { background: none; border: none; padding: 0; color: var(--rose); font: inherit; font-size: .9rem; font-weight: 700; cursor: pointer; margin-top: 6px; }
.cv-preview .cv-more:hover, .cv-preview .cv-more:active { background: none; color: var(--purple); transform: none; box-shadow: none; }
.hero {
  position: relative; overflow: hidden; display: block; color: #fff;
  border-radius: 24px; padding: 28px 22px 22px; margin: 6px 0 20px;
  background: linear-gradient(150deg, #b23a5e 0%, #DD2D4A 55%, #5f1a30 100%);
  box-shadow: 0 14px 34px rgba(221,45,74,.30);
}
.hero::before {
  content: ""; position: absolute; width: 340px; height: 340px; right: -110px; top: -140px;
  border-radius: 50%; background: radial-gradient(circle, rgba(255,255,255,.20), transparent 65%);
}
.hero::after {
  content: ""; position: absolute; width: 220px; height: 220px; left: -80px; bottom: -140px;
  border-radius: 50%; background: radial-gradient(circle, rgba(230,207,154,.28), transparent 65%);
}
.hero .hero-kicker { position: relative; z-index: 1; font-size: .8rem; letter-spacing: 1.6px; color: #f6d7de; font-weight: 700; }
.hero .hero-title { position: relative; z-index: 1; font-size: 1.9rem; line-height: 1.45; font-weight: 700; margin: 8px 0 4px; color: #fff; }
.hero .hero-meta { position: relative; z-index: 1; font-size: .9rem; color: rgba(255,255,255,.82); margin: 0; }
.hero .hero-counts { position: relative; z-index: 1; display: flex; gap: 8px; margin-top: 16px; flex-wrap: wrap; }
.hero .hero-counts span {
  background: rgba(255,255,255,.16); border: 1px solid rgba(255,255,255,.28);
  color: #fff; border-radius: 999px; padding: 4px 12px; font-size: .84rem; font-weight: 600;
}
.hero .hero-cta {
  position: relative; z-index: 1; display: inline-block; margin-top: 16px;
  background: #fff; color: var(--rose-deep); border-radius: 999px; padding: 10px 22px;
  font-weight: 700; font-size: .95rem; box-shadow: 0 6px 16px rgba(0,0,0,.18);
}
.hero .hero-cta:hover, .hero .hero-cta:active { background: #f6d7de; }
.hero-empty { text-align: center; padding: 38px 22px 30px; }
.hero-empty .hero-big { position: relative; z-index: 1; font-size: 3.4rem; line-height: 1; font-weight: 700; color: #fff; }
.hero-empty .hero-rule { position: relative; z-index: 1; width: 56px; height: 3px; background: #e6cf9a; border-radius: 99px; margin: 14px auto 10px; }
.hero-empty .hero-title { font-size: 1.5rem; }
.stat-pills { display: flex; gap: 8px; flex-wrap: wrap; margin: 2px 0 6px; }
.stat-pills span {
  background: #fff; border: 1px solid var(--line); border-radius: 999px;
  padding: 7px 14px; font-size: .88rem; color: var(--muted); font-variant-numeric: tabular-nums;
}
.stat-pills b { color: var(--rose); font-size: 1rem; margin-right: 4px; }
.story-row { display: flex; gap: 16px; align-items: flex-start; padding: 18px 2px; border-bottom: 1px solid var(--line); color: inherit; }
.story-row:hover .row-title { color: var(--rose); }
.story-row:last-child { border-bottom: none; }
.story-row .row-body { flex: 1; min-width: 0; }
.story-row .row-title { font-size: 1.15rem; }
.story-row .row-excerpt { display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; font-size: .94rem; color: var(--muted); line-height: 1.75; margin-top: 5px; }
.story-row .row-counts { display: block; font-size: .84rem; color: var(--muted); margin-top: 6px; font-variant-numeric: tabular-nums; }

/* ——— গল্পের তালিকা: সারি ———
   করিমের জমা দেওয়া নকশা থেকে ধারণা (হুবহু কপি নয়): ওপরে সংখ্যার পিল,
   খোঁজার বার + বোতাম, প্রতিটা গল্প এক সারিতে — কভার, নাম, লেখক, ধরন,
   পর্ব/ভিউ/লাইক/কমেন্ট। সারিতে চাপ দিলে গল্প খোলে; সম্পাদনা/মোছা সারির
   বাইরে, যাতে লিংকের ভেতর বোতাম না পড়ে। */
.story-item { border-bottom: 1px solid var(--line); padding: 18px 2px 14px; }
.story-item:last-child { border-bottom: none; }
.story-item .story-row { border-bottom: none; padding: 0; }
.story-item .row-actions { margin-top: 10px; }
.sl-tools { display: flex; gap: 10px; align-items: center; margin: 14px 0 4px; }
.sl-tools .searchbar { flex: 1; min-width: 0; margin: 0; }
.sl-tools .btn-solid { flex: none; white-space: nowrap; }
.sl-list { margin-top: 8px; }
.sl-list .story-row .row-title { font-size: 1.22rem; }
.sl-list .story-row:hover .row-title { color: var(--rose); }
.row-author { display: block; font-size: .92rem; color: var(--rose); margin-top: 3px; }
@media (max-width: 520px) {
  .sl-tools { flex-direction: column; align-items: stretch; }
  .sl-tools .btn-solid { width: 100%; }
  .sl-list .story-row .row-title { font-size: 1.15rem; }
}
/* মোবাইল-ফার্স্ট — ফোনে স্টুডিও: ছোট শিরোনাম, কম উচ্চতার লেখার ঘর,
   টাইট প্রিভিউ — কম্পিউটারের সাজ ছোট করা নয়, ফোনের মতো করে সাজানো। */
@media (max-width: 520px) {
  .card.studio input[name=title] { font-size: 1.55rem; padding: 8px 2px; }
  .card.studio textarea { min-height: 320px; font-size: 1.02rem; }
  .cover-field { padding: 14px 12px 12px; border-radius: 18px; }
  .cv-preview { border-radius: 18px; }
  .cv-preview .cv-body { padding: 12px 14px 14px; }
  .cv-preview .cv-title { font-size: 1.12rem; }
  .sec-studio { margin: 30px 0 12px; }
  .studio-foot .btn-solid { width: 100%; }
}
.genre-chip {
  display: inline-block; background: var(--blush-2); color: var(--rose);
  border-radius: 999px; padding: 2px 11px; font-size: .8rem; font-weight: 700; margin-top: 6px;
}
.searchbar {
  display: flex; align-items: center; gap: 10px; background: var(--blush-2);
  border: 1.5px solid #e6c3cb; border-radius: 999px; padding: 2px 6px 2px 16px; margin: 14px 0 6px;
  box-shadow: 0 2px 10px rgba(221, 45, 74, .07);
}
.searchbar:focus-within { border-color: var(--rose); box-shadow: 0 4px 16px rgba(221, 45, 74, .12); }
.searchbar svg { flex: none; color: var(--rose); }
.searchbar input[type=search] {
  flex: 1; min-width: 0; border: none; background: transparent; padding: 6px 2px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem; color: var(--ink);
}
.searchbar input[type=search]:focus { outline: none; box-shadow: none; }
.story-hero { border-radius: 24px; padding: 26px 22px 20px; margin-bottom: 8px; }
.story-hero .hero-title { font-size: 1.7rem; }
.chapter-index { margin: 6px 0 4px; }
.chapter-index a {
  display: flex; gap: 14px; align-items: baseline; padding: 13px 4px;
  border-bottom: 1px solid var(--line); color: var(--ink);
}
.chapter-index a:last-child { border-bottom: none; }
.chapter-index .ci-num {
  flex: none; width: 30px; height: 30px; border-radius: 50%; background: var(--blush-2);
  color: var(--rose); display: inline-flex; align-items: center; justify-content: center;
  font-size: .9rem; font-weight: 700; transform: translateY(4px);
}
.chapter-index .ci-title { font-weight: 700; font-size: 1.02rem; }
.chapter-index .ci-date { margin-left: auto; font-size: .82rem; color: var(--muted); white-space: nowrap; }
.write-paper {
  background: #fff; border: 1px solid var(--line); border-radius: 24px;
  padding: 26px 24px 22px; box-shadow: 0 12px 32px rgba(221,45,74,.10);
}
.write-paper .card.studio { max-width: none; }
.write-topbar {
  display: flex; align-items: center; gap: 10px; padding-bottom: 14px;
  border-bottom: 1px solid var(--line); margin-bottom: 6px;
}
.write-topbar .wt-dot { width: 12px; height: 12px; border-radius: 50%; background: var(--rose); flex: none; }
.write-topbar .wt-dot.g { background: var(--gold); }
.write-topbar .wt-dot.s { background: #e6c3cb; }
.write-topbar span { margin-left: auto; font-size: .82rem; color: var(--muted); font-weight: 700; letter-spacing: .6px; }
.studio-sticky {
  position: sticky; bottom: 86px; z-index: 20; display: flex; align-items: center; gap: 12px;
  background: rgba(255,253,252,.96); border: 1px solid var(--line); border-radius: 999px;
  padding: 8px 8px 8px 18px; margin-top: 18px; box-shadow: 0 10px 26px rgba(221,45,74,.14);
}
.studio-sticky .wc-row { margin: 0; flex: 1; }
.studio-sticky .btn-solid { margin: 0; }
/* ——— গল্পের ভেতরের কমেন্ট থ্রেড ———
   আলাদা কমেন্ট পাতা নেই; রিপ্লাই কমেন্টের নিচে থ্রেড হিসেবে জমে।
   লেখকের ব্যাজ: গল্পের লেখক/লেখিকার নামের পাশে ছোট গোলাপি পিল। */
.author-badge {
  display: inline-block; background: var(--rose); color: #fff;
  border-radius: 999px; padding: 1px 9px; font-size: .74rem; font-weight: 700;
  letter-spacing: .4px; vertical-align: middle; margin-left: 2px;
}
.replies { margin: 12px 0 0 50px; padding-left: 14px; border-left: 2px solid var(--blush-2); }
.reply { display: flex; gap: 10px; align-items: flex-start; padding: 10px 0; }
.reply + .reply { border-top: 1px solid var(--line); }
.reply .avatar { width: 30px; height: 30px; font-size: .9rem; }
.reply .cbody p { margin: 2px 0 0; }
.reply-form { margin: 10px 0 0 50px; }
.reply-form .cbox-body { padding: 8px 10px 6px; }
.reply-form textarea { min-height: 48px; }
@media (max-width: 520px) {
  .replies, .reply-form { margin-left: 34px; }
}
.comment .cbubble { box-shadow: 0 1px 3px rgba(221,45,74,.06); }
/* ——— চিঠি — কাগজের চিঠির মতো: খাম-সাদা কাগজ, ভেতরে চিকন দ্বিতীয়
   রেখা। চিঠি একমুখী — উত্তর/চ্যাটের কোনো চিহ্ন নেই। ——— */
.letter-count { margin-left: auto; min-width: 26px; height: 26px; padding: 0 8px; border-radius: 999px; background: var(--rose); color: #fff; font-size: .85rem; font-weight: 700; display: inline-flex; align-items: center; justify-content: center; }
.letter-stack { display: grid; gap: 16px; }
.letter-paper { position: relative; background: var(--card); border: 1px solid var(--line); border-radius: 6px 18px 18px 18px; padding: 18px; box-shadow: 0 10px 28px rgba(221,45,74,.10); }
.letter-paper::before { content: ""; position: absolute; inset: 6px; border: 1px solid var(--line); border-radius: 4px 14px 14px 14px; pointer-events: none; }
.letter-head { position: relative; z-index: 1; display: flex; gap: 12px; align-items: center; }
.letter-head .avatar { flex: none; width: 40px; height: 40px; }
.letter-who { min-width: 0; }
.letter-who b { color: var(--rose); }
.letter-who .meta { display: block; }
.letter-text { position: relative; z-index: 1; margin: 14px 0 0; font-size: 1rem; line-height: 1.9; color: var(--ink); white-space: pre-wrap; overflow-wrap: break-word; }
.letter-empty { text-align: center; padding: 30px 18px 26px; background: var(--card); border: 1px dashed var(--line); border-radius: 18px; color: var(--muted); }
.letter-empty p { margin: 0; }
@media (max-width: 520px) {
  .letter-stack { gap: 12px; }
  .letter-paper { padding: 14px 14px 12px; }
  .letter-text { font-size: .98rem; }
}
.list .cmt { padding: 18px 0; }
@media (max-width: 520px) {
  .hero { padding: 24px 18px 20px; border-radius: 20px; }
  .hero .hero-title { font-size: 1.6rem; }
  .cover-thumb { width: 56px; height: 74px; }
  .write-paper { padding: 20px 16px 18px; border-radius: 20px; }
}
/* ——— হোম (শরীফ) — গবেষণা থেকে নেওয়া: Substack-এর Feature হিরো,
   Ghost ম্যাগাজিনের লিড + নম্বর-দেওয়া ছোট সারি, Medium-এর বড় সেরিফ
   শিরোনাম + পিল বোতাম, NYT-এর চিকন রেখা + ছোট বাইলাইন, Wattpad-এর
   ছোট করে পড়ার মতো মেটা, Tabler/shadcn-এর শান্ত পিল-পরিসংখ্যান।
   শুধু হোম পেজেই ব্যবহৃত হয়; বিজ্ঞাপনের পেজ ছোঁয়া হয়নি। ——— */
.home-hero { padding: 36px 24px 26px; border-radius: 26px; }
.home-hero .hero-title { display: block; font-size: 2.2rem; line-height: 1.45; }
.home-hero .hero-kicker { letter-spacing: 2px; }
/* কভার থাকলে হিরোর পেছনেই কভার — নিচ থেকে ওঠা গাঢ় স্ক্রিমের ওপর সাদা লেখা। */
.home-hero.has-cover { min-height: 240px; display: flex; flex-direction: column; justify-content: flex-end; align-items: flex-start; padding: 26px 24px; }
.home-hero.has-cover .hero-cover-bg { position: absolute; inset: 0; width: 100%; height: 100%; object-fit: cover; z-index: 0; }
.home-hero.has-cover::before { display: none; }
.home-hero.has-cover::after { width: auto; height: auto; left: 0; right: 0; top: 0; bottom: 0; border-radius: inherit; background: linear-gradient(180deg, transparent 35%, rgba(95,26,48,.88)); }
/* পরিসংখ্যান: ভিউ প্রথম ও প্রধান — বড় গোলাপি সংখ্যা। */
.stat-views .num { font-size: 2.2rem; color: var(--rose); }
/* পিন করা গল্পের সারিতে ছোট গোলাপি পিল। */
.feat-pill { display: inline-block; background: var(--rose); color: #fff; border-radius: 999px; padding: 1px 10px; font-size: .78rem; font-weight: 700; margin-left: 8px; vertical-align: middle; }
.hero-mark {
  position: absolute; right: 10px; top: -24px; z-index: 0;
  font-size: 9rem; line-height: 1; font-weight: 700; color: rgba(255,255,255,.14);
  pointer-events: none;
}
.hero-excerpt {
  position: relative; z-index: 1; color: rgba(255,255,255,.88);
  font-size: 1rem; line-height: 1.8; margin: 10px 0 0;
  display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden;
}
.home-stats { margin: 2px 0 4px; }
.home-no { color: var(--rose); margin-right: 8px; font-size: .95rem; }
.home-more { display: block; text-align: right; margin-top: 14px; font-weight: 600; color: var(--rose); font-size: .95rem; }
.home-more:hover { color: var(--rose-deep); }
/* ——— আয় (হোম): লেখিকা অনুযায়ী হিসাব — মোট আয় + প্রতি লেখিকার সারি।
   একটাই উজ্জ্বল সংখ্যা (গোলাপি মোট আয়); বাকি সব শান্ত। ——— */
.earn-total { display: flex; align-items: baseline; justify-content: space-between; padding: 14px 2px 12px; border-bottom: 1px solid var(--line); }
.earn-total > span:first-child { font-weight: 700; color: var(--ink); }
.earn-total .et-amt { font-size: 1.6rem; font-weight: 700; color: var(--rose); }

/* ——— আয়ের হিসাব (লেখক হোম): কত এলো, কত গেল, আমার ভাগ ——— */
.earn-card { background: var(--card); border: 1px solid var(--line); border-radius: 18px; padding: 6px 18px 14px; box-shadow: 0 10px 28px rgba(221,45,74,.08); }
@media (max-width: 520px) {
  .earn-card { padding: 6px 14px 12px; }
  .earn-total .et-amt { font-size: 1.4rem; }
}
.earn-detail { display: flex; align-items: baseline; justify-content: space-between; gap: 12px; padding: 10px 2px; border-bottom: 1px solid var(--line); font-size: .95rem; }
.earn-detail > span:first-child { color: var(--muted); }
.earn-detail > span:last-child { font-weight: 700; color: var(--ink); white-space: nowrap; }
.earn-detail.earn-mine > span:first-child { color: var(--rose); font-weight: 700; }
.earn-detail.earn-mine > span:last-child { color: var(--rose); font-size: 1.1rem; }
.earn-rate-tag { display: inline-block; font-size: .78rem; color: var(--muted); background: var(--blush-2); border: 1px solid var(--line); border-radius: 999px; padding: 2px 10px; font-weight: 400; margin-left: 8px; vertical-align: middle; }
.earn-bar { display: block; height: 4px; background: var(--blush-2); border-radius: 99px; margin-top: 8px; overflow: hidden; }
.earn-bar > i { display: block; height: 100%; background: linear-gradient(90deg, var(--rose-soft), var(--rose)); border-radius: 99px; }
.earn-row { display: flex; gap: 12px; align-items: center; padding: 14px 2px; border-bottom: 1px solid var(--line); }
.earn-row:last-child { border-bottom: none; }
.earn-row .avatar { flex: none; }
.earn-row .er-body { flex: 1; min-width: 0; }
.earn-row .er-name { display: block; font-weight: 700; color: var(--ink); }
.earn-row .er-meta { display: block; font-size: .85rem; color: var(--muted); }
/* ভালোবাসার ভরা লাভ — সংখ্যার পাশে ছোট গোলাপি হার্ট */
.love-ic { width: .95em; height: .95em; vertical-align: -.13em; fill: var(--rose); }
.earn-row .er-amt { font-weight: 700; color: var(--rose); font-size: 1.05rem; white-space: nowrap; }
.earn-row a.er-body { color: inherit; text-decoration: none; }
.earn-row a.er-body:hover .er-name { color: var(--rose); }

/* ——— অ্যাডমিন হোম: প্রথম পাতা ———
   সেরা ১০ পত্রিকা + ১০ ম্যাগাজিন + ১০ গল্পের সাইটের *ড্যাশবোর্ড* থেকে
   নেওয়া ধারণা, আমাদের মতো করে (নকল নয়):
   - NYT Stela (সম্পাদকীয় অ্যানালিটিকস): এক জায়গায় সব — কোন গল্প
     চলছে, সেরা সোশ্যাল — তাই সেরা গল্প ওপরে।
   - NYT Scoop / WaPo Arc: কাজের ধাপ (অপেক্ষা → অনুমোদন → প্রকাশ)
     — তাই অনুমোদনের অপেক্ষা পুরো পাতার লিড, বাকি সব তার পরে।
   - Substack হোম: ওভারভিউ কার্ড (সাবস্ক্রাইবার/ভিউ/আয়) + সাম্প্রতিক
     পোস্টের ঝলক + ড্রাফট — তাই ওপরে ৬ সংখ্যার KPI সারি, তারপর
     সাম্প্রতিক গল্প; আমাদের "ড্রাফট" হলো অনুমোদনের অপেক্ষা।
   - Royal Road অথর ড্যাশবোর্ড: হোম শুধু স্ন্যাপশট (আগের ২০টা),
     গভীরের কাজ সাইডবারে — তাই প্রতি ব্লকে ৩–৫ সারি, বাকিটা "সব দেখুন"।
   - Medium Stats: গল্প/পাঠক/আয় — আলাদা ট্যাব নয়, এক পাতায় তিন
     ভাগ; Wattpad Stats: ৩০ দিনের জানালা — তাই "আজ" লাইন ওপরে।
   - NYT/Guardian প্রথম পাতা: একটাই লিড, শিরোনামের আকারেই ক্রম,
     পাতলা রেখা নয়; WIRED/The Verge: ডেস্কটপে ২/৩ + ১/৩ গ্রিড,
     মোবাইলে এক কলাম; New Yorker: লিডে ফাঁকা জায়গা।
   একটাই কার্ড, একটাই সারি, একটাই শিরোনাম — সর্বত্র একই জ্যামিতি:
   ১৮px গোল কোণ, ১px লাইন বর্ডার, কার্ড-সাদা, গোলাপি সংখ্যা। */
.adm-home { display: flex; flex-direction: column; gap: 14px; }
.adm-card { background: var(--card); border: 1px solid var(--line); border-radius: 18px; padding: 18px 20px; }
/* ——— অ্যাডমিন হোম: ইউনিফাইড কার্ড সেকশন ———
   সাম্প্রতিক গল্প / সেরা গল্প / সব লেখক / চলমান বিজ্ঞাপন — একই
   ব্যবস্থা, শুধু সেকশনের নাম আলাদা। ৩ কার্ড সরাসরি পাতার জমিনে
   (আলাদা ব্যাকগ্রাউন্ড কার্ড নেই — সেকশনের নিজের জমিনই পটভূমি),
   নিচে ডান পাশে শুধু ছোট্ট চিকন তীর (কোনো লেখা নেই)। মোবাইলে এক কলাম। */
.adm-sec { margin-top: 6px; }
.adm-sec-head { display: flex; align-items: baseline; justify-content: space-between; gap: 6px 10px; margin-bottom: 4px; flex-wrap: wrap; }
.adm-sec-head h3 { margin: 0; font-size: 1.05rem; color: var(--ink); white-space: nowrap; }
.adm-sec .writer-grid { margin-top: 14px; }
/* সেকশনের "আরও দেখুন" — কোনো লেখা নেই, শুধু ব্যবহারকারীর ছোট্ট
   ডাবল-শেভরন তীর, গোলাপি; কার্ডগুলোর ডান পাশে। */
.adm-sec-more { display: flex; align-items: center; justify-content: center; width: 28px; height: 28px; margin: 12px 0 0 auto; border-radius: 10px; background: var(--rose); color: #fff; }
.adm-sec-more svg { display: block; width: 12px; height: 12px; }
.adm-sec-more:hover, .adm-sec-more:active { background: var(--purple); color: #fff; }
/* গল্প/বিজ্ঞাপন কার্ড — লেখক মিনি-কার্ডেরই জ্যামিতি (২৮px গোল কোণা,
   ১২px প্যাডিং), শুধু ছবিটা চওড়া (১২০০×৬২৮ অনুপাত)। */
.story-card { min-width: 0; background: var(--card); border-radius: 28px; padding: 12px 12px 18px; }
.sc-cover { display: block; aspect-ratio: 1200 / 628; border-radius: 10%; overflow: hidden; background: var(--blush-2); border: 1px solid rgba(221,45,74,.28); }
.sc-cover img { width: 100%; height: 100%; object-fit: cover; display: block; }
.sc-cover:hover img, .sc-cover:active img { opacity: .92; }
.sc-cover + .sc-name-row { margin-top: 16px; }
.sc-name-row { margin-top: 4px; padding-left: 10px; padding-right: 10px; min-width: 0; }
.sc-name { font-weight: 700; color: var(--ink); font-size: 1.02rem; text-decoration: none; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; display: block; }
.sc-name:hover, .sc-name:active { color: var(--purple); }
.sc-meta { display: block; font-size: .85rem; color: var(--muted); margin-top: 4px; padding-left: 10px; padding-right: 10px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.sc-cap { margin: 8px 0 0; padding-left: 10px; padding-right: 10px; font-size: .92rem; color: var(--ink); line-height: 1.55; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
/* ——— অ্যাডমিন হোম: আয়ের হিসাব ———
   হিরো সংখ্যা + ৩ চিপ + মাসের হিসাব + লেখকভিত্তিক আয়। সব সংখ্যা
   আসল (চালু বিজ্ঞাপনের টাকা); বিজ্ঞাপন না চললে সব ৳০, কিছু বানানো নয়। */
.earn-zero { text-align: center; color: var(--muted); font-size: .92rem; margin: 8px 0 0; }
.earn-chips { display: grid; grid-template-columns: 1fr auto 1fr auto 1fr; gap: 10px; align-items: stretch; margin-top: 2px; }
.earn-chip { background: var(--blush-2); border: 1px solid var(--line); border-radius: 18px; padding: 12px 12px 10px; text-align: center; min-width: 0; }
.earn-chip span { display: block; font-size: .85rem; color: var(--muted); white-space: nowrap; }
.earn-chip b { display: block; font-size: 1.15rem; color: var(--ink); margin-top: 2px; font-variant-numeric: tabular-nums; }
.earn-chip i { display: block; height: 4px; border-radius: 99px; background: var(--rose); margin-top: 8px; }
.earn-arrow { align-self: center; color: var(--muted); font-size: 1rem; }
.earn-month { margin-top: 8px; }
.earn-av { width: 38px; height: 38px; border-radius: 50%; object-fit: cover; flex: none; }
.earn-policy { color: var(--muted); font-size: .88rem; margin: 14px 2px 0; text-align: center; }
@media (max-width: 640px) {
  .earn-chips { grid-template-columns: 1fr; }
  .earn-arrow { display: none; }
}
/* ছবির সাইজের নীতিমালা — এক লাইন, আর কিছু নয়। */
.ad-size-note { font-size: .85rem; color: var(--muted); margin: 6px 2px 0; }
/* চওড়া ক্রপের বোতাম — ছবি বাছলেই দেখা যায় (প্রিভিউ JS দেখায়)। */
.crop-wide-btn { margin: 10px auto 0; width: fit-content; }
.file-picked + .crop-wide-btn { margin-top: 10px; }
.adm-head { display: flex; align-items: baseline; justify-content: space-between; gap: 6px 10px; margin-bottom: 4px; flex-wrap: wrap; }
.adm-head h3 { margin: 0; font-size: 1.05rem; color: var(--ink); white-space: nowrap; }
.adm-more { font-size: .88rem; font-weight: 700; color: var(--rose); white-space: nowrap; }
.adm-more:hover, .adm-more:active { color: var(--purple); }
.adm-count-pill { font-size: .8rem; font-weight: 700; color: var(--rose); background: var(--blush-2); border: 1px solid var(--line); border-radius: 999px; padding: 2px 10px; white-space: nowrap; font-variant-numeric: tabular-nums; }
.adm-lead { background: var(--blush-2); }
.adm-lead .adm-head h3 { color: var(--rose); }
.adm-counts { display: grid; grid-template-columns: 1fr 1fr; gap: 10px; margin: 12px 0 6px; }
.adm-count { background: var(--card); border: 1px solid var(--line); border-radius: 14px; padding: 12px 10px 10px; text-align: center; }
a.adm-count { color: inherit; text-decoration: none; }
.adm-count .num { font-size: 1.9rem; font-weight: 700; color: var(--rose); font-variant-numeric: tabular-nums; line-height: 1.1; }
.adm-count .lbl { font-size: .82rem; color: var(--muted); margin-top: 3px; }
.adm-row { display: flex; gap: 12px; align-items: center; padding: 12px 2px; border-bottom: 1px solid var(--line); }
.adm-row:last-child { border-bottom: none; }
.adm-row .er-body { flex: 1; min-width: 0; }
.adm-row .er-name { display: block; font-weight: 700; color: var(--ink); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.adm-row .er-meta { display: block; font-size: .85rem; color: var(--muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.adm-row a.er-body { color: inherit; text-decoration: none; }
.adm-row a.er-body:hover .er-name { color: var(--rose); }
/* ——— ভালোবাসা — নিশ্চিতকরণ: কাগজ-চিঠির মতোই পরিষ্কার; মোবাইলে এক কলাম। ——— */
.don-box { padding: 14px 16px; }
.don-total { display: flex; align-items: center; gap: 8px; padding: 4px 2px 12px; font-size: 1.05rem; color: var(--ink); border-bottom: 1px solid var(--line); }
.don-total .love-ic { width: 1.2em; height: 1.2em; }
.don-confirm-box { margin-top: 12px; }
.don-confirm-box summary { list-style: none; cursor: pointer; }
.don-confirm-box summary::-webkit-details-marker { display: none; }
.don-confirm-btn { display: inline-flex; align-items: center; gap: 8px; background: var(--blush-2); border: 1px solid var(--line); color: var(--rose); border-radius: 999px; padding: 8px 18px; font: inherit; font-size: .92rem; font-weight: 700; }
.don-confirm-box[open] .don-confirm-btn { background: linear-gradient(135deg, var(--rose), var(--rose-deep)); border-color: transparent; color: #fff; }
.don-pend { min-width: 22px; height: 22px; padding: 0 6px; border-radius: 999px; background: var(--rose); color: #fff; font-size: .8rem; font-weight: 700; display: inline-flex; align-items: center; justify-content: center; }
.don-confirm-box[open] .don-pend { background: #fff; color: var(--rose); }
.don-pend-list { margin-top: 12px; display: grid; gap: 12px; }
.don-row { display: flex; gap: 12px; background: var(--blush-2); border: 1px solid var(--line); border-radius: 14px; padding: 12px; }
.don-row .avatar { flex: none; width: 40px; height: 40px; }
.don-row-body { flex: 1; min-width: 0; }
.don-row-top { display: flex; align-items: baseline; justify-content: space-between; gap: 10px; }
.don-row-top b { color: var(--ink); }
.don-amt { font-weight: 700; color: var(--rose); white-space: nowrap; }
.don-row-meta { font-size: .85rem; color: var(--muted); margin-top: 2px; overflow-wrap: break-word; }
.don-confirm { display: grid; gap: 8px; margin-top: 10px; }
.don-file { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; font-size: .88rem; color: var(--muted); cursor: pointer; }
.don-file input[type=file] { max-width: 100%; font-size: .85rem; color: var(--muted); }
.don-tick { display: inline-flex; align-items: center; gap: 6px; font-size: .88rem; color: var(--ink); cursor: pointer; }
.don-note { margin: 12px 2px 0; font-size: .85rem; color: var(--muted); }
/* ——— সাব-নেভিগেশন — হোমের অংশগুলো একবারে একটা করে: হিসাব,
   ভালোবাসা, চিঠি… মূল নেভিগেশন যেমন ছিল তেমনই আছে। ——— */
.subnav { display: flex; gap: 8px; overflow-x: auto; padding: 2px; scrollbar-width: none; }
.subnav::-webkit-scrollbar { display: none; }
.subnav-btn { flex: none; border: 1px solid var(--line); background: var(--card); color: var(--rose); border-radius: 999px; padding: 8px 18px; font: inherit; font-size: .92rem; font-weight: 700; cursor: pointer; white-space: nowrap; transition: background .18s ease, color .18s ease, border-color .18s ease; }
.subnav-btn:hover, .subnav-btn:active { background: linear-gradient(135deg, #DD2D4A, #880D1E); border-color: transparent; color: #fff; }
.subnav-btn.active { background: linear-gradient(135deg, var(--rose), var(--rose-deep)); border-color: transparent; color: #fff; }
.subsec[hidden] { display: none; }
.subsec .adm-sec { margin-top: 0; }
.subsec .adm-sec ~ .adm-sec { margin-top: 24px; }
/* ——— টাকা তোলা — হিসাবের ভেতরে একটাই বোতাম; অ্যাডমিনের তালিকায় TrxID-ঘর। ——— */
.wd-box { border-top: 1px solid var(--line); margin-top: 6px; padding-top: 6px; }
.earn-detail.earn-avail > span:last-child { color: var(--rose); font-size: 1.1rem; }
.wd-form { margin: 12px 0 4px; }
.wd-btn { display: block; width: 100%; background: linear-gradient(135deg, var(--rose), var(--rose-deep)); color: #fff; border: 0; border-radius: 999px; padding: 12px 20px; font: inherit; font-size: 1rem; font-weight: 700; cursor: pointer; }
.wd-btn:active { transform: translateY(1px); }
.wd-status { margin: 12px 0 4px; padding: 10px 14px; background: var(--blush-2); border: 1px solid var(--line); border-radius: 12px; color: var(--rose); font-weight: 700; font-size: .92rem; text-align: center; }
.wd-note { margin: 8px 2px 2px; font-size: .85rem; color: var(--muted); text-align: center; }
.wd-pay { display: flex; gap: 8px; align-items: center; flex-wrap: wrap; }
.wd-pay input[type=text] { flex: 1; min-width: 140px; padding: 8px 12px; border: 1px solid var(--line); border-radius: 999px; font: inherit; font-size: .9rem; background: var(--card); color: var(--ink); }
.letter-story { position: relative; z-index: 1; display: inline-block; margin-top: 12px; font-size: .82rem; color: var(--rose); background: var(--blush-2); padding: 2px 10px; border-radius: 999px; text-decoration: none; }
.writer-profile .don-line { display: flex; align-items: center; justify-content: center; gap: 6px; margin-top: 10px; color: var(--ink); font-size: .9rem; }
.writer-profile .don-line .love-ic { width: 1em; height: 1em; }
.adm-row .avatar, .adm-row .avatar-img, .adm-row .adm-thumb, .adm-row .cover-img-thumb { flex: none; }
.adm-thumb { width: 48px; height: 48px; object-fit: cover; border-radius: 12px; }
.adm-actions { display: flex; gap: 8px; flex: none; }
.adm-actions form { display: inline; }
.adm-ok { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; border: none; border-radius: 999px; padding: 8px 14px; font-size: .85rem; font-weight: 700; cursor: pointer; font-family: 'Noto Serif Bengali', serif; white-space: nowrap; }
.adm-ok:hover, .adm-ok:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); }
.adm-no { background: var(--card); color: var(--muted); border: 1px solid var(--line); border-radius: 999px; padding: 8px 14px; font-size: .85rem; font-weight: 700; cursor: pointer; font-family: 'Noto Serif Bengali', serif; white-space: nowrap; }
.adm-no:hover, .adm-no:active { color: var(--purple); border-color: var(--purple); }
.adm-empty { color: var(--muted); font-size: .92rem; padding: 12px 2px 14px; }
.adm-empty::before { content: ""; display: inline-block; width: 7px; height: 7px; border-radius: 50%; background: var(--rose-soft); margin-right: 8px; }
.adm-kpi { display: grid; grid-template-columns: repeat(6, 1fr); gap: 10px; }
.adm-kpi.ads-kpi3 { grid-template-columns: repeat(3, 1fr); }
.adm-kpi .kpi { background: var(--card); border: 1px solid var(--line); border-radius: 18px; padding: 12px 8px 10px; text-align: center; min-width: 0; }
.adm-kpi .num { font-size: 1.45rem; font-weight: 700; color: var(--rose); font-variant-numeric: tabular-nums; line-height: 1.15; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.adm-kpi .lbl { font-size: .78rem; color: var(--muted); margin-top: 2px; }
.adm-kpi .kpi.hot { background: var(--blush-2); }
.adm-kpi .kpi-sub { font-size: .78rem; color: var(--muted); margin-top: 2px; }
.adm-quick { display: grid; grid-template-columns: 1fr 1fr; gap: 10px; }

/* ——— ব্যাকআপ বাটন: ছোট গোলাপি (Like-গ্রেডিয়েন্ট) ———
   আগে কোনো নিজের সাজ ছিল না, তাই গ্লোবাল বেগুনি বোতাম হতো। */
.adm-backup-btn { background: linear-gradient(135deg, #DD2D4A, #880D1E); color: #fff; border: none; border-radius: 999px; min-height: 40px; padding: 8px 20px; font-size: .92rem; font-weight: 600; margin-top: 0; cursor: pointer; }
.adm-backup-btn:hover, .adm-backup-btn:active { background: linear-gradient(135deg, #DD2D4A, #880D1E); color: #fff; box-shadow: 0 7px 16px rgba(136, 13, 30, .32); }
.adm-backup-btn:disabled { opacity: .6; cursor: default; }
.adm-backup-ok { font-size: .88rem; color: var(--rose); margin-left: 10px; }
.adm-btn { display: block; text-align: center; padding: 14px 10px; border-radius: 18px; background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; font-weight: 700; }
.adm-btn:hover, .adm-btn:active { background: linear-gradient(135deg, var(--purple), var(--purple-deep)); color: #fff; }
.adm-btn-ghost { display: block; text-align: center; padding: 14px 10px; border-radius: 18px; border: 1px solid var(--line); color: var(--rose); font-weight: 700; background: var(--card); }
.adm-btn-ghost:hover, .adm-btn-ghost:active { border-color: var(--rose); color: var(--purple); }
.adm-backup { margin-top: 12px; text-align: center; }
.adm-backup-ok { display: block; margin-top: 6px; font-size: .85rem; color: var(--muted); text-align: center; }
.adm-backup-ok[hidden] { display: none; }
button.adm-btn-ghost { font: inherit; cursor: pointer; width: 100%; }
.adm-split { display: flex; align-items: baseline; justify-content: space-between; gap: 12px; padding: 11px 2px; border-bottom: 1px solid var(--line); color: var(--muted); font-size: .95rem; }
.adm-split:last-child { border-bottom: none; }
.adm-split b { color: var(--ink); font-weight: 700; white-space: nowrap; }
@media (max-width: 640px) {
  .adm-kpi { grid-template-columns: repeat(3, 1fr); }
  .adm-count .num { font-size: 1.6rem; }
  .adm-kpi .num { font-size: 1.3rem; }
}
@media (max-width: 520px) {
  .home-hero { padding: 28px 18px 22px; border-radius: 22px; }
  .home-hero .hero-title { font-size: 1.7rem; }
  .home-hero.has-cover { min-height: 180px; padding: 20px 18px; }
  .hero-mark { font-size: 6.5rem; top: -14px; }
}

/* ——— প্রোফাইল ছবি ক্রপার — নমুনা (ছবি বদলান) কার্ডের হুবহু রূপ ———
   হালকা কার্ড #FFFFFF, গোলাপি #DD2D4A, কালি #1A1A1A, মিউটেড #6B5560।
   চওড়া (১২০০×৬২৮) মোড আগের মতোই গাঢ় থাকে — শুধু বর্গাকার
   প্রোফাইল ক্রপ (.crop-light) নমুনার হালকা কার্ড পায়। */
.cropper { margin-bottom: 4px; }
.crop-avatar { position: relative; width: 96px; height: 96px; padding: 0; border: none; border-radius: 50%; background: transparent; cursor: pointer; display: block; }
.crop-avatar-img { width: 96px; height: 96px; border-radius: 50%; object-fit: cover; display: block; border: 2px solid var(--line); }
.crop-avatar-initial { width: 96px; height: 96px; border-radius: 50%; background: var(--rose); color: #fff; display: inline-flex; align-items: center; justify-content: center; font-size: 2rem; font-weight: 700; border: 2px solid var(--line); }
.crop-badge { position: absolute; right: 0; bottom: 2px; width: 30px; height: 30px; border-radius: 50%; background: var(--rose); color: #fff; border: 2px solid var(--card); display: inline-flex; align-items: center; justify-content: center; }
.crop-avatar:hover .crop-badge, .crop-avatar:active .crop-badge { background: var(--rose-deep); }
.crop-scrim { position: fixed; inset: 0; z-index: 60; background: rgba(136,13,30,.28); }
.crop-sheet { position: fixed; width: min(300px, calc(100vw - 16px)); max-height: calc(100vh - 16px); overflow-y: auto; background: var(--card); border-radius: 20px; padding: 14px 14px 12px; box-shadow: 0 12px 32px rgba(136,13,30,.30); }
.crop-grabber { display: none; }
.crop-sheet-head { display: flex; align-items: center; gap: 10px; margin: 2px 2px 8px; }
.crop-sheet-head svg { width: 22px; height: 22px; flex: none; color: var(--rose); }
.crop-sheet-title { flex: 1; font-size: 1.1rem; font-weight: 700; color: var(--ink); margin: 0; }
.crop-sheet-x { width: 34px; height: 34px; flex: none; border: none; border-radius: 50%; background: none; color: var(--muted); font-size: 1.5rem; line-height: 1; cursor: pointer; }
.crop-sheet-x:hover, .crop-sheet-x:active { background: var(--blush-2); color: var(--rose); }
.crop-act { display: flex; width: 100%; align-items: center; min-height: 46px; padding: 6px 10px; background: none; border: none; border-bottom: 1px solid var(--line); border-radius: 10px; font: inherit; font-size: .95rem; font-weight: 600; color: var(--ink); cursor: pointer; text-align: left; }
/* চাপলে/হোভারে লেখা সাদা হয় — সঙ্গে গোলাপি পটভূমিও আসে, নইলে
   হালকা কার্ডে সাদা লেখা মিলিয়ে যেত (আগের ভুল)। */
.crop-act:hover, .crop-act:active { color: #fff; background: linear-gradient(135deg, #DD2D4A, #880D1E); }
.crop-act.danger { color: var(--rose); }
.crop-act.danger:hover, .crop-act.danger:active { color: #fff; }
.crop-cancel { display: block; width: 100%; height: 48px; margin-top: 10px; background: none; border: none; border-radius: 10px; font: inherit; color: var(--muted); cursor: pointer; }
.crop-cancel:hover, .crop-cancel:active { background: var(--blush-2); color: var(--rose); }
.crop-viewer { position: fixed; inset: 0; z-index: 70; background: rgba(8,12,9,.96); display: flex; align-items: center; justify-content: center; }
.crop-viewer img { max-width: 92vw; max-height: 72vh; border-radius: 16px; }
.crop-view-close { position: absolute; top: 20px; right: 20px; width: 44px; height: 44px; border-radius: 50%; border: none; background: rgba(255,255,255,.15); color: #fff; font-size: 1.6rem; cursor: pointer; }
.crop-view-change { position: absolute; bottom: 28px; height: 48px; padding: 0 22px; border: none; border-radius: 14px; background: #fff; color: #233b2c; font: inherit; font-weight: 700; cursor: pointer; }
/* ক্রপের জানালা — ছোট, মাঝখানে (WhatsApp-এর মতো); পুরো পর্দা জুড়ে নয়। */
.crop-modal { position: fixed; left: 50%; top: 50%; transform: translate(-50%, -50%); width: min(92vw, 340px); max-height: 92vh; overflow-y: auto; z-index: 80; background: #171a18; color: #fff; display: flex; flex-direction: column; border-radius: 20px; box-shadow: 0 0 0 9999px rgba(8,12,9,.65), 0 18px 48px rgba(0,0,0,.45); }
.crop-head { min-height: 52px; padding: 8px 16px; display: flex; align-items: center; justify-content: space-between; gap: 12px; }
.crop-head button { background: none; border: none; color: #fff; font: inherit; cursor: pointer; }
.crop-head .crop-x { font-size: 1.8rem; width: 38px; text-align: left; }
.crop-head .crop-reset { color: #c6e5ce; font-size: .85rem; }
.crop-head-t { flex: 1; text-align: center; }
.crop-head-t b { display: block; font-size: .95rem; }
.crop-head-t span { font-size: .75rem; color: #b4bbb6; }
.crop-body { flex: 1; display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 12px; padding: 8px 16px; overflow: auto; }
.crop-wrap { display: flex; flex-direction: column; align-items: center; gap: 10px; }
.crop-stage { position: relative; width: min(72vw, 272px); height: min(72vw, 272px); overflow: hidden; border-radius: 12px; background: #252a26; touch-action: none; cursor: grab; outline: none; }
.crop-stage:active { cursor: grabbing; }
.crop-stage img { position: absolute; left: 50%; top: 50%; max-width: none; will-change: transform; }
.crop-ring { position: absolute; inset: 0; border: 2px solid #fff; border-radius: 12px; box-shadow: 0 0 0 999px rgba(0,0,0,.55); pointer-events: none; }
/* চওড়া ক্রপ (১২০০×৬২৮) — বিজ্ঞাপন আর ফিডের কভার। বর্গাকার
   প্রোফাইল ক্রপের জানালা ছোঁয়া হয় না; শুধু চওড়া মোডে বদলায়। */
.crop-modal.crop-wide { width: min(94vw, 560px); }
.crop-modal.crop-wide .crop-stage { width: min(84vw, 480px); height: auto; aspect-ratio: 1200 / 628; }
.crop-modal.crop-wide .crop-preview { width: 96px; height: 50px; }
.crop-modal.crop-wide .crop-zoomrow, .crop-modal.crop-wide .crop-zoomctl { width: min(84vw, 480px); }
.crop-side { display: flex; flex-direction: row; align-items: center; gap: 10px; padding-top: 0; }
.crop-preview { width: 64px; height: 64px; border-radius: 12px; overflow: hidden; position: relative; background: #252a26; border: 2px solid rgba(255,255,255,.35); }
.crop-preview img { position: absolute; left: 50%; top: 50%; max-width: none; }
.crop-size { margin: 0; font-size: .8rem; color: #b4bbb6; }
.crop-zoomrow { width: min(72vw, 272px); display: flex; justify-content: space-between; font-size: .85rem; color: #e6e9e6; }
.crop-zoomctl { width: min(72vw, 272px); display: flex; align-items: center; gap: 14px; }
.crop-zoomctl button { width: 38px; height: 38px; flex: none; border: 1px solid #515752; border-radius: 12px; background: none; color: #fff; font-size: 1.25rem; cursor: pointer; }
.crop-zoomctl input[type=range] { flex: 1; accent-color: var(--rose); }
.crop-foot { min-height: 76px; padding: 12px 20px; border-top: 1px solid #343936; display: flex; gap: 12px; }
.crop-foot button { height: 50px; border-radius: 13px; font: inherit; cursor: pointer; }
.crop-foot .crop-cancelbtn { flex: 1; background: none; border: 1px solid #515752; color: #fff; }
.crop-foot .crop-savebtn { flex: 1.5; background: linear-gradient(135deg, #DD2D4A, #880D1E); border: none; color: #fff; font-weight: 700; }
.crop-foot .crop-savebtn:hover, .crop-foot .crop-savebtn:active { background: linear-gradient(135deg, #DD2D4A, #880D1E); }
/* ——— নমুনার হালকা কার্ড (বর্গাকার প্রোফাইল ক্রপ) ———
   মোবাইলে নিচ থেকে ওঠা কার্ড (৯২vw); কম্পিউটারে অ্যাভাটারের নিচে
   তীরসহ ছোট পপওভার (JS বসায় — .crop-anchored)। */
.crop-modal.crop-light .crop-side, .crop-modal.crop-light .crop-zoomrow { display: none; }
.crop-modal:not(.crop-light) .crop-prev-label, .crop-modal:not(.crop-light) .crop-prev-row,
.crop-modal:not(.crop-light) .crop-hint, .crop-modal:not(.crop-light) .crop-err { display: none; }
.crop-modal.crop-light .crop-head .crop-reset { display: none; }
.crop-modal:not(.crop-light) .crop-cam-ic { display: none; }
.crop-modal.crop-light { background: #FFFFFF; color: #1A1A1A; box-shadow: 0 0 0 9999px rgba(136,13,30,.28), 0 18px 48px rgba(136,13,30,.25); width: min(92vw, 360px); }
.crop-modal.crop-light .crop-head { padding: 14px 16px 4px; min-height: 48px; }
.crop-modal.crop-light .crop-head .crop-cam-ic { width: 22px; height: 22px; flex: none; color: #DD2D4A; }
.crop-modal.crop-light .crop-head-t { text-align: left; }
.crop-modal.crop-light .crop-head-t b { font-size: 1.1rem; color: #1A1A1A; }
.crop-modal.crop-light .crop-head .crop-x { color: #6B5560; font-size: 1.6rem; width: 34px; text-align: center; border-radius: 50%; }
.crop-modal.crop-light .crop-head .crop-x:hover { background: #FBE7EE; color: #DD2D4A; }
.crop-modal.crop-light .crop-body { padding: 8px 18px 4px; gap: 14px; }
.crop-modal.crop-light .crop-stage { width: min(72vw, 280px); height: min(72vw, 280px); background: #FBE7EE; }
.crop-modal.crop-light .crop-ring { border-color: #FFFFFF; box-shadow: 0 0 0 999px rgba(136,13,30,.42); }
.crop-grid { position: absolute; inset: 0; pointer-events: none; opacity: .45; }
.crop-grid::before { content: ""; position: absolute; inset: 0; background: linear-gradient(to right, transparent calc(33.333% - .5px), rgba(255,255,255,.8) calc(33.333% - .5px) calc(33.333% + .5px), transparent calc(33.333% + .5px), transparent calc(66.666% - .5px), rgba(255,255,255,.8) calc(66.666% - .5px) calc(66.666% + .5px), transparent calc(66.666% + .5px)); }
.crop-grid::after { content: ""; position: absolute; inset: 0; background: linear-gradient(to bottom, transparent calc(33.333% - .5px), rgba(255,255,255,.8) calc(33.333% - .5px) calc(33.333% + .5px), transparent calc(33.333% + .5px), transparent calc(66.666% - .5px), rgba(255,255,255,.8) calc(66.666% - .5px) calc(66.666% + .5px), transparent calc(66.666% + .5px)); }
.crop-stage.dragging .crop-grid { opacity: .9; }
.crop-modal.crop-light .crop-zoomctl { width: min(72vw, 280px); gap: 12px; }
.crop-modal.crop-light .crop-zoomctl button { width: 40px; height: 40px; border: 1px solid #F3C9D6; border-radius: 12px; background: none; color: #DD2D4A; font-size: 1.35rem; }
.crop-modal.crop-light .crop-zoomctl button:hover { background: #FBE7EE; }
.crop-modal.crop-light .crop-zoomctl input[type=range] { -webkit-appearance: none; appearance: none; height: 6px; border-radius: 999px; background: linear-gradient(to right, #DD2D4A var(--fill, 0%), #F3C9D6 var(--fill, 0%)); outline: none; }
.crop-modal.crop-light .crop-zoomctl input[type=range]::-webkit-slider-thumb { -webkit-appearance: none; appearance: none; width: 22px; height: 22px; border-radius: 50%; background: #fff; border: 2px solid #DD2D4A; box-shadow: 0 2px 6px rgba(136,13,30,.25); cursor: pointer; }
.crop-modal.crop-light .crop-zoomctl input[type=range]::-moz-range-thumb { width: 20px; height: 20px; border-radius: 50%; background: #fff; border: 2px solid #DD2D4A; box-shadow: 0 2px 6px rgba(136,13,30,.25); cursor: pointer; }
.crop-prev-label { margin: 0; font-size: .85rem; color: #6B5560; text-align: center; }
.crop-prev-row { display: flex; align-items: center; justify-content: center; gap: 18px; }
.crop-prev-sq { width: 56px; height: 56px; border-radius: 12px; overflow: hidden; position: relative; background: #FBE7EE; }
.crop-prev-ci { width: 36px; height: 36px; border-radius: 50%; overflow: hidden; position: relative; background: #FBE7EE; }
.crop-prev-sq img, .crop-prev-ci img { position: absolute; left: 50%; top: 50%; max-width: none; }
.crop-hint { margin: 0; font-size: .82rem; color: #6B5560; text-align: center; }
.crop-modal.crop-light .crop-foot { border-top: none; padding: 6px 18px 16px; min-height: 66px; }
.crop-modal.crop-light .crop-foot .crop-cancelbtn { flex: 1; border: none; color: #DD2D4A; font-weight: 600; }
.crop-modal.crop-light .crop-foot .crop-cancelbtn:hover { background: #FBE7EE; }
.crop-modal.crop-light .crop-foot .crop-savebtn { flex: 1.6; border-radius: 999px; background: linear-gradient(135deg, #DD2D4A, #880D1E); }
.crop-modal.crop-light .crop-foot .crop-savebtn:hover, .crop-modal.crop-light .crop-foot .crop-savebtn:active { background: linear-gradient(135deg, #DD2D4A, #880D1E); }
.crop-modal.crop-light .crop-foot .crop-savebtn:disabled { opacity: .65; }
.crop-modal.crop-light.crop-uploading .crop-prev-row { outline: 2px solid #DD2D4A; outline-offset: 4px; border-radius: 12px; }
.crop-modal.crop-anchored { transform: none; }
.crop-modal.crop-anchored::before { content: ""; position: absolute; top: -7px; left: var(--arrow-x, 24px); width: 14px; height: 14px; background: #FFFFFF; transform: rotate(45deg); border-top: 1px solid #F3C9D6; border-left: 1px solid #F3C9D6; }
.crop-err { display: none; margin: 0; font-size: .9rem; color: #DD2D4A; text-align: center; }
.crop-err.show { display: block; }
@media (max-width: 640px) {
  .crop-modal.crop-light { left: 50%; top: auto !important; bottom: 0; transform: translateX(-50%); width: 92vw; max-width: 360px; border-radius: 20px 20px 0 0; max-height: 94vh; }
  .crop-modal.crop-light::before { display: none; }
  .crop-modal.crop-light .crop-zoomctl button { width: 44px; height: 44px; }
  .crop-modal.crop-light .crop-foot button { min-height: 50px; }
}
/* Undo টোস্টের বোতাম — টোস্টের ভেতরে ছোট গোলাপি লেখা। */
.toast button { pointer-events: auto; background: none; border: none; font: inherit; font-weight: 700; color: var(--rose); cursor: pointer; padding: 0 0 0 8px; }

/* ============================================================
   নতুন থিম ২০২৬-১২-২৩ (জাকিয়া অনুমোদিত, নূরের নকশা) —
   প্যালেট: #880D1E গাঢ় মেরুন · #DD2D4A মূল · #F26A8D মাঝারি গোলাপি
   · #F49CBB হালকা গোলাপি · #CBEEF3 ফ্যাকাশে আকাশি (খুব কম)।
   গ্লসি গ্লাসমরফিজম: নরম গোলাপি জমিনে সাদা-স্বচ্ছ কার্ড/হেডার/নেভ,
   নরম বর্ডার, হালকা ছায়া, backdrop blur। ডার্ক: নিরপেক্ষ কালো-ধূসর জমিন, লালচে আভা নয়।
   ============================================================ */
:root {
  --maroon: #880D1E; --primary: #DD2D4A; --mid: #F26A8D;
  --tint: #F49CBB; --sky: #CBEEF3;
  --blush: #FFF7F9; --blush-2: #FBE7EE; --rose: #DD2D4A;
  --rose-soft: #F26A8D; --rose-deep: #880D1E; --purple: #DD2D4A;
  --purple-soft: #F26A8D; --purple-deep: #880D1E; --her-pink: #DD2D4A;
  --ink: #1A1A1A; --muted: #6B5560; --line: rgba(244,156,187,.55);
  --card: rgba(255,255,255,.78); --glass: rgba(255,255,255,.72);
  --glass-strong: rgba(255,255,255,.88); --radius: 18px;
}
html[data-theme="dark"] {
  --blush: #0D0D0F; --blush-2: #1B1B1E; --card: rgba(38,38,42,.55);
  --glass: rgba(34,34,38,.66); --glass-strong: rgba(38,38,42,.82);
  --ink: #FFFFFF; --muted: #C9C9CE; --line: rgba(255,255,255,.14);
  --her-pink: #F49CBB; --rose: #DD2D4A; --rose-soft: #F49CBB;
}
body {
  background:
    radial-gradient(560px 320px at 88% -60px, rgba(203,238,243,.55), transparent 70%),
    radial-gradient(720px 420px at -120px 12%, rgba(244,156,187,.38), transparent 70%),
    linear-gradient(180deg, #FFF7F9, #FDEEF3 55%, #FFF7F9);
  color: var(--ink); padding-bottom: 0;
}
html[data-theme="dark"] body {
  background:
    radial-gradient(560px 320px at 88% -60px, rgba(255,255,255,.05), transparent 70%),
    linear-gradient(180deg, #0D0D0F, #141416 55%, #0D0D0F);
}
a { color: var(--primary); }
:focus-visible { outline: 3px solid var(--sky); outline-offset: 2px; }

/* ——— পাতলা হেডার: বামে শব্দের শহর, ডানে থিম + প্রোফাইল ছবি ——— */
header.site-head {
  position: sticky; top: 0; z-index: 40; display: flex; align-items: center;
  gap: 10px; padding: 8px 16px; text-align: left;
  background: var(--glass); backdrop-filter: blur(14px) saturate(1.3);
  -webkit-backdrop-filter: blur(14px) saturate(1.3);
  border-bottom: 1px solid var(--line);
}
header.site-head h1 { font-size: 1.28rem; color: var(--maroon); flex: 1; min-width: 0; }
html[data-theme="dark"] header.site-head h1 { color: #fff; }
.head-actions { display: flex; align-items: center; gap: 6px; flex: none; }
.head-actions .theme-toggle { margin: 0; color: var(--primary); }
.head-profile-btn { border: none; background: none; padding: 2px; cursor: pointer;
  border-radius: 50%; display: inline-flex; }
.head-profile-btn .nav-avatar, .head-profile-btn .nav-avatar-initial {
  width: 38px; height: 38px; border-radius: 50%; object-fit: cover; display: block;
  border: 2px solid var(--tint); }
.head-profile-btn .nav-avatar-initial { background: var(--primary); color: #fff;
  display: inline-flex; align-items: center; justify-content: center; font-weight: 700; }
.head-meta { display: none; }

/* ——— মূল মেনু: মোবাইলে নিচে বার, কম্পিউটারে বামে সরু ——— */
.main-nav {
  left: 0; right: 0; transform: none; bottom: 0; width: auto; max-width: none;
  height: calc(62px + env(safe-area-inset-bottom));
  padding: 6px 8px calc(6px + env(safe-area-inset-bottom));
  background: var(--glass-strong); backdrop-filter: blur(16px) saturate(1.35);
  -webkit-backdrop-filter: blur(16px) saturate(1.35);
  border: none; border-top: 1px solid var(--line); border-radius: 20px 20px 0 0;
  box-shadow: 0 -6px 24px rgba(136,13,30,.14); overflow: visible;
}
.main-nav a, .main-nav .nav-profile-btn {
  flex: 1 1 0; min-width: 0; height: 50px; padding: 5px 2px; transform: none;
  flex-direction: column; gap: 2px; font-size: .78rem; color: var(--maroon);
  border-radius: 14px; position: relative;
}
html[data-theme="dark"] .main-nav a, html[data-theme="dark"] .main-nav .nav-profile-btn { color: #E8E8EA; }
.main-nav a .lbl-long, .main-nav a .lbl-short { display: block; max-width: 100%;
  overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.main-nav a .lbl-short { display: none; }
.main-nav a.active, .main-nav a:hover, .main-nav a:active,
.main-nav .nav-profile-btn:hover, .main-nav .nav-profile-btn:active {
  background: var(--primary); color: #fff; transform: none;
  box-shadow: 0 4px 14px rgba(221,45,74,.35); }
.main-nav .nav-avatar, .main-nav .nav-avatar-initial { width: 22px; height: 22px; }
.nav-badge { position: absolute; top: 2px; right: calc(50% - 22px); min-width: 19px;
  height: 19px; padding: 0 5px; border-radius: 999px; background: var(--maroon);
  color: #fff; font-size: .72rem; font-weight: 700; display: inline-flex;
  align-items: center; justify-content: center; }
main { padding: 18px 16px calc(96px + env(safe-area-inset-bottom)); }
@media (min-width: 900px) {
  .main-nav { left: 14px; right: auto; top: 84px; bottom: auto; width: 92px;
    height: auto; flex-direction: column; padding: 10px 8px; border-radius: 22px;
    border: 1px solid var(--line); box-shadow: 0 10px 30px rgba(136,13,30,.16); }
  .main-nav a, .main-nav .nav-profile-btn { flex: none; width: 100%; height: 58px; }
  main { padding-left: 128px; padding-bottom: 48px; }
  main.wide { max-width: 1080px; }
}

/* ——— আরও শিট (অ্যাডমিন) ——— */
.more-sheet { position: fixed; left: 10px; right: 10px;
  bottom: calc(74px + env(safe-area-inset-bottom)); z-index: 45;
  background: var(--glass-strong); backdrop-filter: blur(16px);
  -webkit-backdrop-filter: blur(16px); border: 1px solid var(--line);
  border-radius: 20px; box-shadow: 0 18px 44px rgba(136,13,30,.24); padding: 8px; }
.more-sheet[hidden] { display: none; }
.more-item { display: flex; align-items: center; gap: 12px; width: 100%;
  min-height: 50px; padding: 8px 12px; border: none; border-bottom: 1px solid var(--line);
  background: none; font: inherit; font-weight: 600; color: var(--ink);
  text-align: left; cursor: pointer; border-radius: 12px; }
.more-item:last-child { border-bottom: none; }
.more-item:hover, .more-item:active { background: var(--primary); color: #fff; }
.more-item svg { width: 21px; height: 21px; flex: none; }
/* আরও শিটের প্রোফাইল ছবি — ছোট গোল অ্যাভাটার; মাপ না বাঁধলে আসল
   ছবির মাপে পুরো পপআপ ঢেকে যেত। দুই থিম/দুই মাপেই একই। */
.more-sheet .nav-avatar, .more-sheet .nav-avatar-initial {
  width: 40px; height: 40px; min-width: 40px; max-width: 40px;
  max-height: 40px; border-radius: 50%; object-fit: cover; flex: none;
  display: inline-flex; align-items: center; justify-content: center;
  overflow: hidden; }
.more-sheet .nav-avatar { display: block; border: 2px solid var(--tint); }
.more-sheet .nav-avatar-initial { background: var(--primary); color: #fff;
  font-weight: 700; }
.more-sheet img { max-width: 40px; max-height: 40px; object-fit: cover; }
.more-sheet { max-height: calc(100dvh - 110px); overflow-y: auto; }
.more-badge { margin-left: auto; min-width: 22px; height: 22px; padding: 0 6px;
  border-radius: 999px; background: var(--maroon); color: #fff; font-size: .78rem;
  font-weight: 700; display: inline-flex; align-items: center; justify-content: center; }
@media (min-width: 900px) { .more-sheet { left: 118px; right: auto; width: 260px; bottom: 24px; } }

/* ——— একটাই বোতাম-নীতি ——— */
.btn-primary, .btn-solid, .adm-ok, .adm-btn, .wd-btn, .hero-cta {
  background: var(--primary); color: #fff; border: 1px solid var(--primary);
  min-height: 46px; border-radius: 14px; padding: 10px 20px; font: inherit;
  font-weight: 700; cursor: pointer; display: inline-flex; align-items: center;
  justify-content: center; gap: 8px; box-shadow: 0 5px 16px rgba(221,45,74,.28); }
.btn-secondary, .btn.light, .adm-no, .adm-btn-ghost, .wc-admin-btn {
  background: var(--glass-strong); color: var(--maroon);
  border: 1px solid var(--tint); min-height: 46px; border-radius: 14px;
  padding: 10px 20px; font: inherit; font-weight: 700; cursor: pointer;
  display: inline-flex; align-items: center; justify-content: center; gap: 8px;
  box-shadow: none; }
html[data-theme="dark"] .btn-secondary, html[data-theme="dark"] .btn.light,
html[data-theme="dark"] .adm-no, html[data-theme="dark"] .adm-btn-ghost,
html[data-theme="dark"] .wc-admin-btn { color: var(--tint); }
.btn-danger, .btn.danger, .wc-admin-btn.danger {
  background: var(--maroon); color: #fff; border: 1px solid var(--maroon);
  min-height: 46px; border-radius: 14px; padding: 10px 20px; font: inherit;
  font-weight: 700; cursor: pointer; display: inline-flex; align-items: center;
  justify-content: center; gap: 8px; }
.btn-primary:active, .btn-solid:active, .adm-ok:active, .adm-btn:active,
.wd-btn:active, .btn-secondary:active, .btn.light:active, .adm-no:active,
.btn-danger:active, .btn.danger:active { transform: translateY(1px) scale(.99);
  filter: brightness(.93); }
.btn-primary:hover, .btn-solid:hover, .adm-ok:hover, .adm-btn:hover,
.wd-btn:hover { background: var(--maroon); border-color: var(--maroon); color: #fff; }
button:disabled { opacity: .55; cursor: default; }

/* ——— সমান কার্ড: একই কোণা/ফাঁক/লেখা, গ্লাস ——— */
.card, .adm-card, .adm-sec, .earn-card, .letter-paper, .pv-banner,
.adm-kpi .kpi, .story-card, .writer-card, .acc-card {
  background: var(--glass); backdrop-filter: blur(12px) saturate(1.25);
  -webkit-backdrop-filter: blur(12px) saturate(1.25);
  border: 1px solid var(--line); border-radius: var(--radius);
  box-shadow: 0 8px 26px rgba(136,13,30,.10); }
h2 { font-size: 1.35rem; color: var(--ink); }
h3, .sec { color: var(--maroon); }
html[data-theme="dark"] h3, html[data-theme="dark"] .sec { color: var(--tint); }
.empty, .adm-empty, .letter-empty { text-align: center; color: var(--muted); }
.adm-empty::before { display: none; }
.subnav { display: none; }
.subsec[hidden], [hidden] { display: none !important; }
.sec-head { display: flex; align-items: center; gap: 10px; margin: 4px 0 14px; }
.sec-head h2 { margin: 0; font-size: 1.2rem; }
.sec-head svg { width: 21px; height: 21px; color: var(--primary); flex: none; }
.see-all { margin-left: auto; font-weight: 700; color: var(--primary); }

/* ——— হোম: শুধু দরকারি ——— */
.home-essentials { padding: 20px; margin: 0 0 14px; }
.home-total-lbl { font-size: .9rem; color: var(--muted); font-weight: 700; }
.home-total { font-size: 2.5rem; font-weight: 700; line-height: 1.15; color: var(--maroon); }
html[data-theme="dark"] .home-total { color: #fff; }
.home-stats-row { display: flex; gap: 8px; margin-top: 12px; }
.home-stat { flex: 1; text-align: center; padding: 9px 4px; border-radius: 14px;
  background: rgba(244,156,187,.20); }
.home-stat b { display: block; font-size: 1.12rem; color: var(--ink); }
.home-stat span { font-size: .8rem; color: var(--muted); }
.home-count-line { margin: 12px 2px 0; color: var(--muted); font-size: .95rem; }
.pending-row { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-top: 14px; }
.pending-item { position: relative; display: flex; flex-direction: column;
  align-items: center; gap: 3px; padding: 11px 2px; border-radius: 14px;
  background: var(--glass-strong); border: 1px solid var(--line);
  color: var(--ink); font-size: .8rem; font-weight: 600; text-align: center; }
.pending-item svg { width: 20px; height: 20px; color: var(--primary); }
.pending-badge { position: absolute; top: -7px; right: -4px; min-width: 21px;
  height: 21px; padding: 0 5px; border-radius: 999px; background: var(--maroon);
  color: #fff; font-size: .75rem; font-weight: 700; display: inline-flex;
  align-items: center; justify-content: center; }
.home-write-btn { display: flex; width: 100%; margin-top: 16px; font-size: 1.05rem; }

/* ——— হিসাব: শেষ ব্যালেন্স, ভাগের বার, ভেতরের ট্যাব ——— */
.earn-inner-tabs { display: flex; gap: 6px; padding: 5px; margin: 0 0 14px;
  background: var(--glass); border: 1px solid var(--line); border-radius: 16px;
  backdrop-filter: blur(12px); -webkit-backdrop-filter: blur(12px); }
.earn-tab { flex: 1; min-height: 44px; border: none; border-radius: 12px;
  background: none; font: inherit; font-weight: 700; color: var(--maroon); cursor: pointer; }
html[data-theme="dark"] .earn-tab { color: var(--tint); }
.earn-tab.active { background: var(--primary); color: #fff;
  box-shadow: 0 4px 14px rgba(221,45,74,.32); }
.earn-tab:active { transform: translateY(1px); }
.balance-lbl { font-size: .9rem; color: var(--muted); font-weight: 700; }
.balance-big { font-size: 2.3rem; font-weight: 700; line-height: 1.15; color: var(--maroon); }
html[data-theme="dark"] .balance-big { color: #fff; }
.split-bar { display: flex; height: 12px; border-radius: 999px; overflow: hidden;
  margin: 16px 0 8px; border: 1px solid var(--line); }
.split-bar i { display: block; height: 100%; }
.split-writers { width: 65%; background: var(--primary); }
.split-site { width: 20%; background: var(--maroon); }
.split-vat { width: 15%; background: var(--mid); }
.split-labels { display: flex; flex-wrap: wrap; gap: 6px 16px; color: var(--muted);
  font-size: .9rem; margin-bottom: 8px; }
.split-labels b { color: var(--ink); }
details.balance-detail, details.how-earn, details.policy-detail {
  border-top: 1px solid var(--line); padding: 10px 2px; }
details.balance-detail summary, details.how-earn summary,
details.policy-detail summary { cursor: pointer; font-weight: 700; color: var(--primary);
  min-height: 40px; display: flex; align-items: center; }
.love-row { display: flex; align-items: flex-start; gap: 12px; padding: 13px 2px;
  border-bottom: 1px solid var(--line); }
.love-row:last-child { border-bottom: none; }
.love-main { flex: 1; min-width: 0; }
.love-who { font-weight: 700; color: var(--ink); }
.love-date { display: block; color: var(--muted); font-size: .85rem; margin-top: 2px; }
.love-amt { text-align: right; flex: none; }
.love-amt b { display: block; font-size: 1.25rem; color: var(--maroon); }
html[data-theme="dark"] .love-amt b { color: #fff; }
.love-mark { font-size: .78rem; font-weight: 700; color: var(--primary); }
.love-mark.wait { color: var(--muted); }
.trx-details { margin-top: 6px; }
.trx-details summary { cursor: pointer; color: var(--muted); font-size: .85rem;
  min-height: 36px; display: flex; align-items: center; }
.trx-copy { border: 1px solid var(--tint); background: var(--glass-strong);
  color: var(--maroon); border-radius: 10px; min-height: 40px; padding: 6px 12px;
  font: inherit; font-size: .88rem; cursor: pointer; }
html[data-theme="dark"] .trx-copy { color: var(--tint); }

/* ——— অনুমোদন সারি ——— */
.approve-row { display: block; padding: 13px 2px; border-bottom: 1px solid var(--line); }
.approve-row:last-child { border-bottom: none; }
.approve-row summary { display: flex; align-items: center; gap: 12px; cursor: pointer;
  list-style: none; min-height: 52px; }
.approve-row summary::-webkit-details-marker { display: none; }
.approve-cover { width: 52px; height: 52px; border-radius: 14px; object-fit: cover;
  flex: none; background: rgba(244,156,187,.3); }
.approve-main { flex: 1; min-width: 0; }
.approve-title { display: block; font-weight: 700; color: var(--ink);
  overflow-wrap: break-word; }
.approve-meta { display: block; color: var(--muted); font-size: .85rem; }
.approve-body { padding: 10px 2px 2px 64px; color: var(--ink); }
.approve-actions { display: flex; gap: 8px; margin-top: 12px; flex-wrap: wrap; }
@media (max-width: 520px) { .approve-body { padding-left: 2px; } }

/* ——— লেখক: এক পাতা, ছোট সারি ——— */
.writers-toolbar .search-box input::placeholder { color: var(--muted); }
.writer-grid { display: block; }
.writer-row { display: flex; align-items: center; gap: 12px; padding: 11px 14px;
  margin: 0 0 10px; }
.writer-row .wc-photo { flex: none; width: 48px; height: 48px; }
.writer-row .wc-photo img, .writer-row .wc-photo-fallback { width: 48px; height: 48px;
  border-radius: 50%; object-fit: cover; display: flex; align-items: center;
  justify-content: center; background: var(--primary); color: #fff; font-weight: 700; }
.writer-main { flex: 1; min-width: 0; }
.writer-name-line { display: flex; align-items: center; gap: 6px; font-weight: 700; }
.writer-name-line a { color: var(--ink); }
.writer-counts { color: var(--muted); font-size: .88rem; }
.writer-edit { flex: none; width: 44px; height: 44px; display: inline-flex;
  align-items: center; justify-content: center; color: var(--primary); }
.writer-edit svg { width: 21px; height: 21px; }

/* ——— গল্প: টগল + ছোট সমান সারি ——— */
.story-toggle { display: flex; gap: 6px; padding: 5px; margin: 0 0 12px;
  background: var(--glass); border: 1px solid var(--line); border-radius: 16px; }
.story-toggle button { flex: 1; min-height: 44px; border: none; border-radius: 12px;
  background: none; font: inherit; font-weight: 700; color: var(--maroon); cursor: pointer; }
html[data-theme="dark"] .story-toggle button { color: var(--tint); }
.story-toggle button.active { background: var(--primary); color: #fff; }
.story-list-row { display: flex; align-items: center; gap: 12px; padding: 11px 14px;
  margin: 0 0 10px; }
.story-list-cover { width: 56px; height: 56px; border-radius: 14px; object-fit: cover;
  flex: none; background: rgba(244,156,187,.3); display: flex; align-items: center;
  justify-content: center; color: var(--maroon); font-weight: 700; overflow: hidden; }
.story-list-cover img { width: 100%; height: 100%; object-fit: cover; }
.story-list-main { flex: 1; min-width: 0; }
.story-list-title { display: block; font-weight: 700; color: var(--ink);
  overflow-wrap: break-word; white-space: normal; }
.story-list-meta { display: block; color: var(--muted); font-size: .87rem;
  overflow-wrap: break-word; white-space: normal; }
.story-item .row-counts, .story-item .row-title { white-space: normal;
  overflow-wrap: break-word; }

/* ——— বিজ্ঞাপন অংশ ——— */
.ads-sec { margin: 0 0 22px; }
.ads-sec-head { display: flex; align-items: center; gap: 10px; margin: 0 0 12px; }
.ads-sec-head h3 { margin: 0; font-size: 1.08rem; }
.ads-badge { min-width: 22px; height: 22px; padding: 0 6px; border-radius: 999px;
  background: var(--maroon); color: #fff; font-size: .78rem; font-weight: 700;
  display: inline-flex; align-items: center; justify-content: center; }
details.ad-item { margin: 0 0 10px; border-radius: var(--radius); overflow: hidden; }
details.ad-item > summary { display: flex; align-items: center; gap: 12px;
  padding: 10px 14px; cursor: pointer; list-style: none; min-height: 58px;
  background: var(--glass); border: 1px solid var(--line); border-radius: var(--radius); }
details.ad-item > summary::-webkit-details-marker { display: none; }
.ad-thumb { width: 64px; height: 40px; border-radius: 10px; object-fit: cover;
  flex: none; background: rgba(244,156,187,.3); }
.ad-line { flex: 1; min-width: 0; font-weight: 700; color: var(--ink);
  overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.pv-banner { max-width: 440px; margin-left: auto; margin-right: auto; }
.pill-on { background: rgba(221,45,74,.14); color: var(--maroon);
  border: 1px solid var(--tint); border-radius: 999px; padding: 1px 11px;
  font-size: .82rem; white-space: nowrap; }
html[data-theme="dark"] .pill-on { color: var(--tint); }
.pill-off { background: rgba(107,85,96,.14); color: var(--muted);
  border: 1px solid var(--line); border-radius: 999px; padding: 1px 11px;
  font-size: .82rem; white-space: nowrap; }
.pill-demo { background: rgba(203,238,243,.6); color: var(--maroon);
  border: 1px solid var(--sky); border-radius: 999px; padding: 1px 11px;
  font-size: .82rem; font-weight: 700; white-space: nowrap; }
html[data-theme="dark"] .pill-demo { background: rgba(203,238,243,.22);
  color: var(--sky); border-color: rgba(203,238,243,.55); }

/* ——— স্টুডিও: শান্ত, ক্রম ঠিক, নিচে স্টিকি ——— */
.card.studio { padding: 20px; }
.studio-cover-preview { display: grid; gap: 14px; margin-top: 16px; }
@media (min-width: 760px) { .studio-cover-preview { grid-template-columns: 1fr 1fr; } }
.studio-foot { position: sticky; bottom: calc(12px + env(safe-area-inset-bottom));
  z-index: 20; display: flex; align-items: center; gap: 12px; margin-top: 18px;
  padding: 10px; background: var(--glass-strong); backdrop-filter: blur(14px);
  -webkit-backdrop-filter: blur(14px); border: 1px solid var(--line);
  border-radius: 18px; box-shadow: 0 10px 28px rgba(136,13,30,.18); }
.studio-foot .btn-solid { flex: 1; }
.studio-foot .wc-row { margin: 0; flex: none; }
.studio-save-note { color: var(--muted); font-size: .85rem; min-height: 1.4em;
  margin: 8px 2px 0; }

/* ——— প্রোফাইল: মোবাইলে বটম শিট ——— */
.profile-drop { background: var(--glass-strong); backdrop-filter: blur(16px);
  -webkit-backdrop-filter: blur(16px); border: 1px solid var(--line); }
.pd-role { display: block; color: var(--primary); font-size: .85rem; font-weight: 700; }
.pd-opt:hover, .pd-opt:active, .crop-act:hover, .crop-act:active {
  background: var(--primary); color: #fff; }
.pd-opt:disabled { opacity: .45; cursor: default; }
.pd-theme-row { display: flex; align-items: center; }
@media (max-width: 640px) {
  .profile-drop { top: auto; left: 0; right: 0; bottom: 0; transform: none;
    width: 100%; max-height: 88vh; border-radius: 24px 24px 0 0;
    padding: 16px 18px calc(16px + env(safe-area-inset-bottom)); }
}
input[type=text], input[type=password], input[type=email], input[type=search],
input[type=number], select, textarea {
  background: var(--glass-strong); color: var(--ink); border: 1px solid var(--line);
  border-radius: 14px; }
html[data-theme="dark"] input[type=text], html[data-theme="dark"] input[type=password],
html[data-theme="dark"] input[type=email], html[data-theme="dark"] input[type=search],
html[data-theme="dark"] input[type=number], html[data-theme="dark"] select,
html[data-theme="dark"] textarea { background: rgba(38,38,42,.72); color: #fff;
  border-color: rgba(255,255,255,.18); }

/* ——— মোবাইল যাচাই (৩৬০–৪৩০px, দুই থিম): কাটা কার্ড/উপচে পড়া লেখা/
   ঢাকা কনটেন্ট/ছোট ট্যাপ-জায়গা নয় ——— */
html, body { overflow-x: clip; max-width: 100%; }
img, video { max-width: 100%; height: auto; }
/* যেকোনো জায়গায় প্রোফাইল ছবি ছোট গোলই থাকবে — বড়/কাটা নয় */
.nav-avatar, .nav-avatar-initial { width: 40px; height: 40px;
  max-width: 40px; max-height: 40px; border-radius: 50%;
  object-fit: cover; flex: none; overflow: hidden; }
.avatar { overflow: hidden; }
.story-cover, .pv-media img { object-fit: cover; }
main { max-width: 100%; }
.home-total, .balance-big { overflow-wrap: anywhere; }
.pending-item { min-height: 56px; }
.mini-btn { min-height: 44px; display: inline-flex; align-items: center;
  padding: 6px 8px; }
.see-all { display: inline-flex; align-items: center; min-height: 44px;
  padding: 6px 8px; }
details.balance-detail summary, details.how-earn summary,
details.policy-detail summary, .trx-details summary { min-height: 44px; }
.trx-copy { min-height: 44px; }
.card.studio textarea, .card.studio input { scroll-margin-bottom: 120px; }
@media (max-width: 520px) {
  .pending-row { grid-template-columns: repeat(2, 1fr); }
  .home-total { font-size: 2rem; }
  .balance-big { font-size: 1.9rem; }
  .home-essentials { padding: 16px; }
  .adm-kpi { grid-template-columns: repeat(3, 1fr); }
  .adm-kpi.ads-kpi3 { grid-template-columns: repeat(3, 1fr); }
  .studio-foot { flex-wrap: wrap; }
  .studio-foot .btn-solid { flex: 1 1 160px; min-height: 48px; }
  .more-sheet { left: 10px; right: 10px; width: auto; }
  .profile-drop { max-height: 88dvh; }
  .story-list-row, .writer-row { padding: 11px 12px; }
  .ad-line { white-space: normal; overflow-wrap: break-word; }
}

/* ——— নূরের রিভিউ ঠিক (২০২৬-১২-২৩): পরিষ্কার কালো আইকন, ডেস্কটপ পুরো
   মেনু, আরও বোতাম এক সারিতে, ডেমো আলাদা, প্রোফাইল শিট পরিপাটি ——— */
.main-nav a, .main-nav .nav-profile-btn { color: #141414; display: flex;
  align-items: center; justify-content: center; margin: 0; appearance: none;
  -webkit-appearance: none; background: none; border: none; font: inherit;
  line-height: 1.15; transform: none; box-sizing: border-box; }
.main-nav .nav-profile-btn:hover, .main-nav .nav-profile-btn:active { transform: none; }
.main-nav a.active, .main-nav a:hover, .main-nav a:active,
.main-nav .nav-profile-btn:hover, .main-nav .nav-profile-btn:active { color: #fff; }
html[data-theme="dark"] .main-nav a, html[data-theme="dark"] .main-nav .nav-profile-btn { color: #E8E8EA; }
html[data-theme="dark"] .main-nav a.active, html[data-theme="dark"] .main-nav a:hover,
html[data-theme="dark"] .main-nav .nav-profile-btn:hover { color: #fff; }
.main-nav svg { filter: none; }
.pending-item svg, .more-item svg { color: #141414; filter: none; }
html[data-theme="dark"] .pending-item svg, html[data-theme="dark"] .more-item svg { color: #E8E8EA; }
.more-item:hover svg, .more-item:active svg { color: #fff; }
.nav-desktop-only { display: none !important; }
@media (min-width: 900px) {
  .main-nav { width: 104px; }
  .main-nav .nav-desktop-only { display: flex !important; }
  .main-nav .nav-more-btn { display: none !important; }
  main { padding-left: 140px; }
}
.demo-strip { padding: 16px; margin: 0 0 14px; border-style: dashed;
  background: rgba(203,238,243,.28); }
html[data-theme="dark"] .demo-strip { background: rgba(203,238,243,.10); }
.demo-sep { margin: 14px 0 4px; }
.pill-demo { font-weight: 700; }
.pill-pending { background: rgba(244,156,187,.35); color: var(--maroon); }
.pill-rejected { background: rgba(136,13,30,.12); color: var(--maroon); }
html[data-theme="dark"] .pill-pending, html[data-theme="dark"] .pill-rejected { color: #F49CBB; }
/* প্রোফাইল শিট: ছোট গোল ছবি, পরিষ্কার বোতাম, গ্লাস কার্ড */
.profile-drop { width: min(380px, calc(100vw - 24px)); border-radius: 24px;
  padding: 18px; }
.pd-head { gap: 14px; padding-bottom: 14px; }
.pd-head .crop-avatar { width: 72px; height: 72px; flex: none; border-radius: 50%;
  overflow: hidden; position: relative; padding: 0; border: 2px solid var(--tint);
  background: var(--surface-soft, #fdeef3); cursor: pointer; }
.pd-head .crop-avatar-img { width: 100%; height: 100%; max-width: 72px;
  max-height: 72px; border-radius: 50%; object-fit: cover; display: block; }
.pd-head .crop-avatar-initial { width: 100%; height: 100%; border-radius: 50%;
  display: flex; align-items: center; justify-content: center;
  background: var(--primary); color: #fff; font-weight: 700; font-size: 1.6rem; }
.pd-head .crop-badge { position: absolute; right: 0; bottom: 0; width: 24px;
  height: 24px; border-radius: 50%; background: var(--primary); color: #fff;
  display: flex; align-items: center; justify-content: center;
  border: 2px solid #fff; box-sizing: border-box; }
.pd-id b { font-size: 1.12rem; overflow-wrap: anywhere; }
.pd-opts { padding-top: 6px; }
.pd-opt { min-height: 52px; padding: 8px 10px; border-radius: 12px; gap: 12px;
  box-sizing: border-box; }
.pd-opt svg { color: #141414; }
html[data-theme="dark"] .pd-opt svg { color: #E8E8EA; }
.pd-opt.danger svg { color: var(--maroon); }
.pd-opt:hover svg, .pd-opt:active svg { color: #fff; }
.pd-x { border-radius: 50%; flex: none; line-height: 1; }
.crop-stage { border-radius: 16px; }
@media (max-width: 640px) {
  .profile-drop { width: 100%; border-radius: 24px 24px 0 0;
    padding: 22px 18px calc(16px + env(safe-area-inset-bottom)); }
  .profile-drop::before { content: ""; position: absolute; top: 8px; left: 50%;
    transform: translateX(-50%); width: 44px; height: 5px; border-radius: 999px;
    background: var(--tint); }
}

/* ——— ব্যাচ ৩ (নূরের ছবি-রিভিউ): কার্ডের ভেতর কার্ড নয়, ফাঁকা ঢাল
   কম, আরও শিট পরিপাটি, চিঠি পাতলা লাইনের তালিকা, ডার্ক নিরপেক্ষ ——— */
html { background: #FFF7F9; }
html[data-theme="dark"] { background: #0D0D0F; }
body { min-height: 100dvh; background:
  radial-gradient(420px 220px at 92% -80px, rgba(203,238,243,.35), transparent 70%),
  radial-gradient(480px 260px at -140px 0, rgba(244,156,187,.22), transparent 70%),
  linear-gradient(180deg, #FFF7F9, #FDF2F5 40%, #FFF7F9); }
html[data-theme="dark"] body { background:
  radial-gradient(420px 220px at 92% -80px, rgba(255,255,255,.04), transparent 70%),
  linear-gradient(180deg, #101012, #0D0D0F 45%, #0D0D0F); }
.home-essentials { padding: 18px; }
.home-stats-row { gap: 0; border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line); padding: 10px 0; margin-top: 14px; }
.home-stat { background: none; border-radius: 0; padding: 2px 4px; }
.home-stat + .home-stat { border-left: 1px solid var(--line); }
.pending-row { margin-top: 10px; }
.pending-item { background: none; border: none; border-radius: 12px; }
.pending-item:hover, .pending-item:active { background: rgba(244,156,187,.18); }
html[data-theme="dark"] .pending-item:hover,
html[data-theme="dark"] .pending-item:active { background: rgba(255,255,255,.07); }
.demo-strip { background: rgba(203,238,243,.16); }
.more-sheet { bottom: calc(70px + env(safe-area-inset-bottom)); padding: 6px;
  height: auto; }
.more-item { justify-content: flex-start; text-align: left; min-height: 52px;
  padding: 8px 12px; }
.more-item svg { width: 22px; height: 22px; margin: 0 3px; }
.more-sheet .nav-avatar, .more-sheet .nav-avatar-initial {
  width: 28px; height: 28px; min-width: 28px; max-width: 28px;
  max-height: 28px; }
.more-sheet img { max-width: 28px; max-height: 28px; }
.letters-sec { padding: 4px 2px; }
.letter-stack { gap: 0; }
.letter-paper { background: none; border: none;
  border-bottom: 1px solid var(--line); border-radius: 0;
  box-shadow: none; backdrop-filter: none; -webkit-backdrop-filter: none;
  padding: 16px 2px; }
.letter-paper::before { display: none; }
.letter-paper:last-child { border-bottom: none; }
.letter-empty { background: none; border: none;
  border-top: 1px solid var(--line); border-bottom: 1px solid var(--line);
  border-radius: 0; }
.letter-story { background: rgba(244,156,187,.18); }
html[data-theme="dark"] .letter-story { background: rgba(255,255,255,.07);
  color: var(--tint); }
html[data-theme="dark"] .home-stat { background: none; }
html[data-theme="dark"] .main-nav { background: rgba(28,28,31,.88);
  border-color: rgba(255,255,255,.14); box-shadow: 0 10px 30px rgba(0,0,0,.45); }
html[data-theme="dark"] .pending-item { color: #fff; }
html[data-theme="dark"] input::placeholder,
html[data-theme="dark"] textarea::placeholder,
html[data-theme="dark"] .search-box input[type=search]::placeholder,
html[data-theme="dark"] .writers-toolbar .search-box input::placeholder {
  color: #B9B9BF; opacity: 1; }
html[data-theme="dark"] .search-box { background: rgba(38,38,42,.72);
  border-color: rgba(255,255,255,.18); }
html[data-theme="dark"] .search-box svg { color: #E8E8EA; }

/* ——— ব্যাচ ৪ (নূরের ছবি-রিভিউ): ছাপা/PDF-এও ডেস্কটপ সাইডবার,
   হেডার/ট্যাব ওভারল্যাপ নয়, আরও বোতাম পাশেরগুলোর মতোই ———
   স্ক্রিনশট PDF Letter মাপে ছাপা হয় (~৭০০px), তাই 900px ব্রেকপয়েন্টে
   পড়ে মোবাইল নিচের বার দেখাত, sticky হেডার ট্যাবের ওপর উঠত, fixed
   নেভ পরের পাতায় সাদা ফাঁকা পিল হতো। ছাপায় ডেস্কটপ সাজ জোর করে। */
.main-nav .nav-more-btn { background: transparent; box-shadow: none;
  border: none; border-radius: 14px; height: 50px; }
.demo-sep { border-top: 1px dashed var(--tint); margin: 16px 0 6px; }
.earn-inner-tabs { position: relative; z-index: 1; }
@media print {
  header.site-head { position: static; }
  body { min-height: auto; }
  .main-nav { position: absolute; left: 14px; right: auto; top: 84px;
    bottom: auto; width: 104px; height: auto; flex-direction: column;
    padding: 10px 8px; border-radius: 22px; border: 1px solid var(--line);
    transform: none; }
  .main-nav a, .main-nav .nav-profile-btn { flex: none; width: 100%;
    height: 58px; }
  .main-nav .nav-desktop-only { display: flex !important; }
  .main-nav .nav-more-btn { display: none !important; }
  main { padding-left: 140px; padding-bottom: 24px; }
  .more-sheet, .toasts { display: none !important; }
  .profile-drop { position: absolute; }
}

/* ——— ব্যাচ ৫ (নূরের ব্যাচ-৩ রিভিউ): প্রোফাইল শিট পড়া যায় এমন
   অস্বচ্ছ, সেটিংস সারি বাকিগুলোর মতোই, ব্যাজ আইকনের কোণে ——— */
.profile-drop { background: rgba(255,255,255,.97); }
html[data-theme="dark"] .profile-drop { background: rgba(28,28,31,.97);
  border-color: rgba(255,255,255,.16); }
a.pd-opt { color: var(--ink); text-decoration: none; box-sizing: border-box; }
html[data-theme="dark"] a.pd-opt { color: #fff; }
a.pd-opt:hover, a.pd-opt:active { color: #fff; }
.profile-drop .pd-opts + .pd-opts { border-top: 1px solid var(--line);
  margin-top: 6px; }
.pending-ic { position: relative; display: inline-flex; line-height: 0; }
.pending-ic .pending-badge { top: -8px; right: -14px; }

.pending-row { grid-template-columns: repeat(auto-fit, minmax(70px, 1fr)); }
@media (max-width: 520px) {
  .pending-row { grid-template-columns: repeat(auto-fit, minmax(62px, 1fr)); }
}
.profile-drop { max-height: calc(100dvh - 24px); overflow-y: auto;
  overscroll-behavior: contain; }
@media (max-width: 640px) {
  .profile-drop { max-height: 92dvh; }
}
@media (min-width: 900px) {
  body { padding-bottom: 24px; }
  main { padding-bottom: 32px; }
}

/* ——— ব্যাচ ৬ (নূর: প্রোফাইল জগাখিচুড়ি, মোবাইল সবার আগে):
   প্রোফাইল শিট কমপ্যাক্ট গ্রিড — এক সারিতে দুই বাটন, বাটন বিশাল
   নয়, সেটিংস বাকিগুলোর মতোই, ইমেইল নেই, নাম একবার ——— */
.profile-drop { width: min(360px, calc(100vw - 20px)); padding: 14px; }
.pd-head { gap: 12px; padding-bottom: 10px; }
.pd-head .crop-avatar { width: 56px; height: 56px; }
.pd-head .crop-avatar-img { max-width: 56px; max-height: 56px; }
.pd-head .crop-avatar-initial { font-size: 1.3rem; }
.pd-head .crop-badge { width: 20px; height: 20px; }
.pd-id b { font-size: 1.05rem; }
.pd-role { font-size: .82rem; }
.pd-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 6px;
  padding-top: 8px; }
.pd-grid .pd-opt { min-height: 46px; padding: 7px 10px; gap: 8px;
  font-size: .95rem; border-radius: 12px; background: rgba(244,156,187,.14);
  border-bottom: none; text-align: left; }
html[data-theme="dark"] .pd-grid .pd-opt { background: rgba(255,255,255,.06); }
.pd-grid .pd-opt svg { width: 18px; height: 18px; }
.pd-grid .pd-opt[data-pd="remove"] { grid-column: 1 / -1; }
.pd-grid .pd-opt:hover, .pd-grid .pd-opt:active { color: #fff;
  background: linear-gradient(135deg, #DD2D4A, #880D1E); }
.profile-drop form { display: block; margin: 0; padding: 0; }
.profile-drop .pd-opts + .pd-opts { border-top: none; margin-top: 6px;
  padding-top: 0; }
.adm-backup-ok { display: block; text-align: center; padding-top: 8px;
  font-size: .9rem; }
.adm-backup-ok[hidden] { display: none; }
@media (max-width: 640px) {
  .profile-drop { width: 100%; padding: 18px 14px calc(14px + env(safe-area-inset-bottom)); }
  .pd-grid .pd-opt { min-height: 48px; }
}

/* মোবাইল অডিট ৩৬০–৪৩০px: কার্ড কাটা নয়, ওভারফ্লো নয়, নেভ
   কনটেন্ট ঢাকে না, ট্যাপের জায়গা যথেষ্ট, আরও এক সারিতে */
@media (max-width: 640px) {
  html, body { overflow-x: clip; }
  main { padding-left: 12px; padding-right: 12px;
    padding-bottom: calc(104px + env(safe-area-inset-bottom)); }
  img, video { max-width: 100%; height: auto; }
  .home-essentials, .demo-strip { padding: 14px; }
  .main-nav { left: 10px; right: 10px; width: auto;
    bottom: calc(10px + env(safe-area-inset-bottom)); }
  .main-nav a, .main-nav .nav-profile-btn, .main-nav .nav-more-btn {
    min-height: 50px; min-width: 0; }
  .more-sheet { left: 10px; right: 10px; width: auto;
    bottom: calc(74px + env(safe-area-inset-bottom));
    max-height: calc(100dvh - 110px); overflow-y: auto; }
  .pending-row { grid-template-columns: repeat(auto-fit, minmax(58px, 1fr)); }
  .pending-item { min-height: 56px; padding: 6px 2px; }
  table { display: block; overflow-x: auto; max-width: 100%; }
  input, select, textarea { max-width: 100%; font-size: 16px; }
  .search-box { max-width: 100%; }
  .letter-paper { padding: 14px 2px; overflow-wrap: anywhere; }
}

/* ব্যাচ ৭ মোবাইল: বাকি-কাজের লেবেল এক লাইনে, প্রোফাইলের সব সারি
   হুবহু এক ধাঁচে (বোতাম/লিংক একই উচ্চতা), ছবি-ছাড়া বিজ্ঞাপনের
   জায়গা ফাঁকা গোলাপি নয় — আইকনসহ পরিষ্কার প্লেসহোল্ডার */
.pending-item > span:last-child { white-space: nowrap; }
.pending-row { grid-template-columns: repeat(auto-fit, minmax(64px, 1fr)); }
@media (max-width: 640px) {
  .pending-row { grid-template-columns: repeat(auto-fit, minmax(0, 1fr)); gap: 2px; }
  .pending-item { font-size: .78rem; padding: 6px 0; }
}
.pd-grid .pd-opt { height: 48px; min-height: 48px; box-sizing: border-box;
  font: inherit; font-size: .95rem; line-height: 1.15;
  display: flex; align-items: center; justify-content: flex-start;
  text-decoration: none; margin: 0; }
.ad-thumb-empty { display: inline-flex; align-items: center;
  justify-content: center; gap: 4px; color: var(--maroon);
  background: rgba(244,156,187,.22); border: 1px dashed var(--tint);
  font-size: .72rem; font-weight: 700; box-sizing: border-box; }
.ad-thumb-empty svg { width: 18px; height: 18px; flex: none; }
html[data-theme="dark"] .ad-thumb-empty { color: var(--tint);
  background: rgba(255,255,255,.06); }

/* ব্যাচ ৮ (নূর): নিচে বড় ফাঁকা গোলাপি নয় — ঢাল উপরে শেষ,
   নিচের জমিন প্রায় সাদা; ছাপায় সাদা জমিন, মেনু পাশে। */
body { background:
  radial-gradient(420px 200px at 92% -90px, rgba(203,238,243,.30), transparent 70%),
  radial-gradient(440px 220px at -140px -10px, rgba(244,156,187,.18), transparent 70%),
  linear-gradient(180deg, #FFF7F9, #FEFAFB 320px, #FFFDFE); }
html[data-theme="dark"] body { background:
  radial-gradient(420px 200px at 92% -90px, rgba(255,255,255,.04), transparent 70%),
  linear-gradient(180deg, #101012, #0D0D0F 320px, #0D0D0F); }
@media (min-width: 900px) { main { padding-bottom: 20px; } body { padding-bottom: 12px; } }
@media print { html, body { background: #fff; } main { padding-bottom: 16px; } }

/* ব্যাচ ৯ (নূর): ডেমোতে অন্য ব্র্যান্ডের ছবি নয় — শব্দের শহরের নিজের
   রোজ-পেটাল ডেমো দৃশ্য, ডেমো লেখাসহ। আসল বিজ্ঞাপনের ছবি অপরিবর্তিত। */
.demo-brand-thumb { display: inline-flex; flex-direction: column; align-items: center;
  justify-content: center; gap: 1px; text-align: center; color: #fff;
  background: linear-gradient(135deg, #880D1E, #DD2D4A 55%, #F26A8D);
  font-weight: 800; line-height: 1.1; box-sizing: border-box; }
.demo-brand-thumb b { font-size: .66rem; }
.demo-brand-thumb span { font-size: .58rem; font-weight: 700; opacity: .92; }
.demo-brand-media { display: flex; flex-direction: column; align-items: center;
  justify-content: center; gap: 6px; width: 100%; aspect-ratio: 1200 / 628;
  text-align: center; color: #fff;
  background: radial-gradient(420px 180px at 85% -40px, rgba(203,238,243,.45), transparent 70%),
    linear-gradient(135deg, #880D1E, #DD2D4A 55%, #F26A8D); }
.demo-brand-media b { font-size: clamp(1.6rem, 6vw, 2.6rem); line-height: 1.15; }
.demo-brand-media span { font-size: 1rem; font-weight: 700; opacity: .95; }

/* ব্যাচ ১১ (নূর): ডেমো অংশে কার্ডের ভেতর কার্ড নয় — একটাই কার্ড,
   ভেতরের সারি পাতলা লাইনে আলাদা, নিজস্ব জমিন/বর্ডার/ছায়া নেই। */
.demo-strip .story-card { background: transparent; border: none;
  box-shadow: none; border-radius: 0; padding: 11px 2px; }
.demo-strip .story-card + .story-card { border-top: 1px solid var(--line); }
.demo-brand-img { width: 100%; aspect-ratio: 1200 / 628; object-fit: cover; display: block; }
img.ad-thumb.demo-brand-img { width: auto; }
.demo-strip .story-card { backdrop-filter: none; -webkit-backdrop-filter: none; margin: 0; }
/* ব্যাচ ১১: হেডারের ডানদিকে থিম + প্রোফাইল — একই মাপের গোল, পাশাপাশি পরিপাটি */
.head-actions { gap: 8px; align-items: center; }
.head-actions .theme-toggle, .head-profile-btn { width: 40px; height: 40px;
  min-width: 40px; min-height: 40px; max-height: 40px; border-radius: 50%; padding: 0; margin: 0;
  display: inline-flex; align-items: center; justify-content: center;
  border: 1.5px solid var(--tint); background: var(--glass);
  box-sizing: border-box; overflow: hidden; flex: none; }
.head-actions .theme-toggle svg { width: 22px; height: 22px; }
.head-profile-btn .nav-avatar, .head-profile-btn .nav-avatar-initial {
  width: 100%; height: 100%; max-width: 40px; max-height: 40px;
  border: none; border-radius: 50%; object-fit: cover; }
html[data-theme="dark"] .head-actions .theme-toggle,
html[data-theme="dark"] .head-profile-btn { border-color: rgba(255,255,255,.22);
  background: rgba(38,38,42,.8); }

/* ব্যাচ ১৪ (নূর): রিঅ্যাকশন আইকন শুধু ভেতরেরটুকু, বাইরের গোল
   ডিস্ক নেই — কার্ড/ফিড/পিকার/সংখ্যা সব জায়গায় একই। না-বাছাই
   কালো (ডার্কে হালকা), বাছাই প্রাইমারি, রিঅ্যাকশন না থাকলে
   লাইক শুধু আউটলাইন। */
.react-btn { color: #141414; }
html[data-theme="dark"] .react-btn { color: #E8E8EA; }
.react-wrap.reacted-like .react-btn, .react-wrap.reacted-love .react-btn,
.react-wrap.reacted-haha .react-btn { color: var(--primary); }
.react-wrap.reacted-sad .react-btn { color: #F26A8D; }
.react-btn:hover, .react-btn:active { color: var(--primary); }
.react-picker button { color: #141414; }
html[data-theme="dark"] .react-picker button { color: #E8E8EA; }
.react-picker button:hover, .react-picker button:active { color: var(--primary); }
.react-counts .rc, .rw-kind { color: #141414; }
html[data-theme="dark"] .react-counts .rc, html[data-theme="dark"] .rw-kind { color: #E8E8EA; }
/* ব্যাচ ১৫: রিঅ্যাকশন তার দেওয়া star_icon-2 শিটের হুবহু আর্ট
   (ডিস্কসহ, নিজের গ্রেডিয়েন্টে) — রং বদল নয়। শেয়ার প্লেনের
   ভাঁজ হুবহু, রং কালো (ডার্কে সাদা), ভাঁজ অপাসিটিতে আলাদা। */
/* ব্যাচ ১৭ (নূর): শেয়ার প্লেন মূলত কালো, ভাঁজের অংশ কালোর
   মধ্যে ঝাপসা হালকা ধূসর — গোলাপি নয়। ডার্কে মূল সাদা,
   ভাঁজ সাদার মধ্যে ঝাপসা ধূসর। পথ হুবহু। */
.share-ic-svg path { fill: currentColor; }
.share-ic-svg path.st21, .share-ic-svg path.st25,
.share-ic-svg path.st32 { fill: #5C5C5C !important; opacity: 1; }
html[data-theme="dark"] .share-ic-svg path.st21,
html[data-theme="dark"] .share-ic-svg path.st25,
html[data-theme="dark"] .share-ic-svg path.st32 { fill: #C4C4C4 !important; }
/* ব্যাচ ১৪খ (নূর): শেয়ার আইকন তার দেওয়া Share.icon.svg-র হুবহু
   ডিজাইন, রং লাইটে কালো, ডার্কে সাদা। */
.act-btn[data-share-link] { color: #141414; }
.act-btn[data-share-link]:hover, .act-btn[data-share-link]:active { color: #141414; }
.act-btn[data-share-link] svg { color: #141414; }
html[data-theme="dark"] .act-btn[data-share-link] { color: #ffffff; }
html[data-theme="dark"] .act-btn[data-share-link]:hover,
html[data-theme="dark"] .act-btn[data-share-link]:active { color: #ffffff; }
html[data-theme="dark"] .act-btn[data-share-link] svg { color: #ffffff; }
/* ব্যাচ ১৪গ (নূর): বাছাই রিঅ্যাকশন নিজের রঙে, না থাকলে আউটলাইন। */
.react-wrap.reacted-love .react-btn { color: #DD2D4A; }
.react-wrap.reacted-like .react-btn { color: #880D1E; }
.react-wrap.reacted-sad .react-btn { color: #F26A8D; }
.react-wrap.reacted-haha .react-btn { color: #E56B9A; }
.react-wrap.reacted-angry .react-btn { color: #880D1E; }
html[data-theme="dark"] .react-wrap.reacted-like .react-btn { color: #CBEEF3; }
svg.react-ic-svg.react-like path { fill: currentColor; }
svg.react-ic-svg.react-like-off path { fill: none; stroke: currentColor; stroke-width: 46; stroke-linejoin: round; }
.react-picker button[data-react-pick="like"]:hover { color: #880D1E; }
html[data-theme="dark"] .react-picker button[data-react-pick="like"]:hover { color: #CBEEF3; }
.react-picker button[data-react-pick="sad"]:hover { color: #F26A8D; }
.react-picker button[data-react-pick="haha"]:hover { color: #E56B9A; }
.react-picker button[data-react-pick="angry"]:hover { color: #880D1E; }
.mini-btn svg.react-ic-svg { width: 15px; height: 15px; vertical-align: -3px; margin-right: 3px; }
.mini-btn.on { color: #880D1E; }
@media (max-width: 640px) {
  .earn-tab { white-space: nowrap; font-size: .92rem; padding-left: 4px; padding-right: 4px; }
  .react-counts { display: none; }
  .main-nav a .lbl-long, .main-nav a .lbl-short, .main-nav .nav-profile-btn .lbl-long { font-size: .78rem; white-space: nowrap; }
}
html[data-theme="dark"] .mini-btn.on { color: #CBEEF3; }

/* ——— ব্যাচ ২২ (নূর): ডবল কার্ড নয় — এক স্তরেই। বাইরের অংশ কার্ড
   থাকলে ভেতরের সারি শুধু পাতলা লাইনে আলাদা; ভেতরে আবার
   জমিন/বর্ডার/ছায়া/গোল কোণা নয়। লেখক তালিকা নতুন করে
   মিনিমাল: একটাই নরম পৃষ্ঠ, লাইন-সারি। স্টুডিও শান্ত। ——— */
.adm-sec .story-card, .adm-sec .writer-card, .card .story-card,
.card .writer-card, .earn-card .story-card, .demo-strip .writer-card,
.adm-card .story-card, .adm-card .writer-card {
  background: transparent; border: none; border-bottom: 1px solid var(--line);
  border-radius: 0; box-shadow: none; backdrop-filter: none;
  -webkit-backdrop-filter: none; margin: 0; padding: 12px 2px; }
.adm-sec .story-card:last-child, .adm-sec .writer-card:last-child,
.card .story-card:last-child, .earn-card .story-card:last-child {
  border-bottom: none; }
.home-essentials .home-stat, .home-essentials .pending-item {
  background: none; border: none; box-shadow: none; }
.earn-inner-tabs, .story-toggle { background: none; border: none;
  border-bottom: 1px solid var(--line); border-radius: 0;
  box-shadow: none; backdrop-filter: none; -webkit-backdrop-filter: none;
  padding: 0 0 8px; }
.search-box input[type=search] { background: transparent !important;
  border: none !important; box-shadow: none !important; border-radius: 0; }
.comment .cbubble, .cbox-body { background: none; border: none;
  border-radius: 0; padding: 2px 0; box-shadow: none; }
details.ad-item { background: none; border: none; box-shadow: none; }
.adm-sec details.ad-item > summary { background: none; border: none;
  border-bottom: 1px solid var(--line); border-radius: 0; box-shadow: none; }
.letter-paper .letter-story { background: none; border: none; padding: 0; }

/* লেখক তালিকা — একটাই পৃষ্ঠ, ভেতরে লাইন-সারি */
.writer-grid { display: block; margin-top: 14px; padding: 4px 16px;
  background: var(--glass); border: 1px solid var(--line);
  border-radius: var(--radius); box-shadow: 0 8px 26px rgba(136,13,30,.08);
  backdrop-filter: blur(12px) saturate(1.25);
  -webkit-backdrop-filter: blur(12px) saturate(1.25); }
.writer-grid .writer-row { background: transparent; border: none;
  border-bottom: 1px solid var(--line); border-radius: 0; box-shadow: none;
  backdrop-filter: none; -webkit-backdrop-filter: none;
  margin: 0; padding: 14px 2px; gap: 14px; }
.writer-grid .writer-row:last-of-type { border-bottom: none; }
.writer-row .wc-photo { width: 54px; height: 54px; border: none;
  border-radius: 50%; box-shadow: 0 0 0 2px var(--tint); }
.writer-row .wc-photo img, .writer-row .wc-photo-fallback {
  width: 54px; height: 54px; }
.writer-name-line { font-size: 1.05rem; }
.writer-counts { display: block; margin-top: 2px; }
.writer-edit { width: 40px; height: 40px; border-radius: 50%;
  background: rgba(244,156,187,.18); }
.writer-edit svg { width: 18px; height: 18px; }
html[data-theme="dark"] .writer-edit { background: rgba(255,255,255,.07); }
.writers-toolbar { margin: 14px 0 0; }
.wsearch .search-box { box-shadow: none; background: rgba(244,156,187,.16);
  border-color: transparent; padding: 4px 16px; }
html[data-theme="dark"] .wsearch .search-box {
  background: rgba(255,255,255,.07); border-color: transparent; }

/* স্টুডিও — শান্ত, সহজ: শিরোনাম বড়, ধরন/পর্ব এক সারিতে
   আন্ডারলাইন, লেখা খোলা জায়গায়, কভার পাতলা ড্যাশ, প্রিভিউ
   কার্ড নয় লাইন-অংশ, নিচের বার কার্ড নয়। */
.card.studio { background: transparent; border: none; box-shadow: none;
  backdrop-filter: none; -webkit-backdrop-filter: none;
  padding: 2px; max-width: 640px; }
.card.studio label { margin: 18px 0 2px; font-size: .82rem; }
.card.studio input[name=title] { font-size: 1.7rem; padding: 8px 2px 10px; }
.card.studio .studio-meta { display: grid; grid-template-columns: 1fr 1fr;
  gap: 0 18px; }
.card.studio select[name=genre], .card.studio input[name=chapter_title] {
  width: 100%; border: none; border-bottom: 1px solid var(--line);
  border-radius: 0; background-color: transparent; box-shadow: none;
  padding: 9px 2px; font: inherit; color: var(--ink); }
.card.studio select[name=genre]:focus,
.card.studio input[name=chapter_title]:focus { outline: none;
  box-shadow: none; border-bottom-color: var(--primary); }
.card.studio textarea { min-height: 38dvh; line-height: 1.95;
  font-size: 1.06rem; padding: 10px 2px; }
.studio-cover-preview { margin-top: 8px; gap: 10px; }
.card.studio .file-drop { border: 1px dashed var(--tint); background: none;
  border-radius: 16px; box-shadow: none; padding: 16px 12px; }
.card.studio .cv-preview { background: none; border: none;
  border-top: 1px solid var(--line); border-radius: 0; box-shadow: none;
  padding: 12px 2px 2px; }
.studio-foot { background: rgba(255,250,251,.92); border: none;
  border-top: 1px solid var(--line); border-radius: 0; box-shadow: none;
  padding: 10px 2px calc(8px + env(safe-area-inset-bottom));
  backdrop-filter: blur(12px); -webkit-backdrop-filter: blur(12px); }
html[data-theme="dark"] .studio-foot { background: rgba(16,16,18,.92); }
.studio-foot .btn-solid { border-radius: 999px; min-height: 50px; }
.card.studio .dd > button, .card.studio .dd-btn { background: none;
  border: none; border-bottom: 1px solid var(--line); border-radius: 0;
  box-shadow: none; padding: 9px 2px; width: 100%; text-align: left; }
@media (max-width: 640px) {
  .card.studio input[name=title] { font-size: 1.5rem; }
  .writer-grid { padding: 2px 14px; }
}

/* ——— ব্যাচ ২৭: প্রোফাইল শিট কার্ড-ছাড়া, মাঝখানে ছবি/নাম,
   একটাই ছবি বদলান (খুললে পাঁচ অপশনই), বাকি পাতলা লাইন।
   বিজ্ঞাপন মাঝখানে সীমিত প্রস্থ, ফর্ম বাঁয়ে প্রিভিউ ডানে,
   ট্যাব পাতলা লাইনে। ডেস্কটপ সাইডবার হেডারের নিচে। ——— */
.profile-drop { background: rgba(255,255,255,.98); border: none;
  box-shadow: 0 18px 48px rgba(136,13,30,.18); padding: 26px 22px 14px; }
html[data-theme="dark"] .profile-drop { background: rgba(24,24,27,.98); }
.pd-x { position: absolute; top: 8px; right: 10px; }
.pd-head { flex-direction: column; align-items: center; text-align: center;
  gap: 10px; padding: 0 0 6px; border-bottom: none; }
.pd-head .crop-avatar { width: 88px; height: 88px; }
.pd-head .crop-avatar-img, .pd-head .crop-avatar-initial { max-width: 88px; max-height: 88px; }
.pd-id { flex: none; text-align: center; }
.pd-id b { font-size: 1.18rem; }
.pd-change { display: block; margin: 8px auto 4px; min-height: 44px;
  padding: 9px 26px; border-radius: 999px; border: 1px solid var(--tint);
  background: rgba(244,156,187,.16); color: var(--maroon); font: inherit;
  font-weight: 700; cursor: pointer; }
html[data-theme="dark"] .pd-change { color: var(--tint); background: rgba(255,255,255,.06); }
.pd-change:hover, .pd-change:active, .pd-change.open { background: var(--primary); color: #fff; border-color: var(--primary); }
.pd-photo-opts[hidden] { display: none; }
.pd-photo-opts { display: block; padding: 6px 0 2px; }
.pd-rows { display: block; padding-top: 4px; }
.profile-drop .pd-opt { justify-content: flex-start; box-shadow: none; margin: 0; display: flex; width: 100%; min-height: 52px;
  padding: 8px 4px; gap: 14px; background: none; border: none;
  border-bottom: 1px solid var(--line); border-radius: 0;
  font-size: 1rem; text-align: left; }
.profile-drop .pd-opt:last-child { border-bottom: none; }
.profile-drop .pd-opt svg { width: 22px; height: 22px; flex: none; }
.profile-drop .pd-opt:hover, .profile-drop .pd-opt:active {
  background: rgba(244,156,187,.16); color: var(--ink); border-radius: 0; }
html[data-theme="dark"] .profile-drop .pd-opt:hover { background: rgba(255,255,255,.07); color: #fff; }
.profile-drop .pd-opt:hover svg, .profile-drop .pd-opt:active svg { color: var(--primary); }
.profile-drop .pd-opts + .pd-opts { border-top: 1px solid var(--line); margin-top: 8px; }
/* বিজ্ঞাপন পেজ */
.ads-page, .ads-composer { max-width: 1060px; margin-left: auto; margin-right: auto; }
.ads-tabs { display: flex; gap: 4px; border-bottom: 1px solid var(--line);
  margin: 4px 0 20px; overflow-x: auto; scrollbar-width: none; }
.ads-tabs::-webkit-scrollbar { display: none; }
.ads-tab { box-shadow: none; border-radius: 0; margin: 0; background: none; border: none; border-bottom: 2px solid transparent;
  margin-bottom: -1px; padding: 10px 14px; min-height: 46px; font: inherit;
  font-weight: 600; color: var(--muted); cursor: pointer; white-space: nowrap; }
.ads-tabs .ads-tab.active { background: none; box-shadow: none; color: var(--primary); border-bottom-color: var(--primary); }
.ads-sec[hidden] { display: none; }
.ads-composer .card { background: none; border: none; box-shadow: none;
  backdrop-filter: none; -webkit-backdrop-filter: none; padding: 2px; }
.ads-form > button[type=submit] { width: auto; min-width: 180px; }
@media (min-width: 900px) {
  .ads-form { display: grid; grid-template-columns: minmax(0,1fr) 400px;
    column-gap: 36px; align-items: start; }
  .ads-form > * { grid-column: 1; min-width: 0; }
  .ads-form > .pv-feedhead { grid-column: 2; grid-row: 1; margin-top: 4px; }
  .ads-form > .pv-banner { grid-column: 2; grid-row: 2 / span 12;
    position: sticky; top: 96px; margin: 0; max-width: 400px; width: 100%; }
  /* ডেস্কটপ সাইডবার: হেডারের নিচে, ওপরে নয়; প্রোফাইল একদম নিচে */
  .main-nav { top: 92px; bottom: 20px; height: auto; width: 108px;
    flex-direction: column; align-items: stretch; gap: 4px;
    padding: 12px 8px; border-radius: 22px; overflow-y: auto; }
  .main-nav a, .main-nav .nav-profile-btn { flex: none; width: 100%;
    height: 62px; flex-direction: column; align-items: center;
    justify-content: center; gap: 4px; padding: 7px 4px; border-radius: 16px;
    font-size: .82rem; text-align: center; }
  .main-nav a svg, .main-nav .nav-profile-btn svg { width: 24px; height: 24px; }
  .main-nav .nav-avatar, .main-nav .nav-avatar-initial { width: 28px; height: 28px; }
  .main-nav a.active { background: #DD2D4A; color: #fff;
    box-shadow: 0 5px 16px rgba(221,45,74,.35); }
  .main-nav a:not(.active):hover { background: rgba(244,156,187,.20); color: var(--maroon); }
  html[data-theme="dark"] .main-nav a:not(.active):hover { background: rgba(255,255,255,.08); color: #fff; }
  .main-nav .nav-profile-item { margin-top: auto; }
  main { padding-left: 148px; }
}
@media (max-width: 899px) {
  .ads-form { display: block; }
  .ads-form .pv-banner { max-width: 440px; margin: 16px auto; }
}

/* ব্যাচ ২৭খ: সব ড্যাশবোর্ড পেজ একই মাঝখানের কলামে — হোম, হিসাব,
   গল্প, বিজ্ঞাপন, চিঠি, লেখক সব এক প্রস্থে, ডেস্কটপে সাইডবারের
   পরের জায়গার ঠিক মাঝখানে (বাঁয়ে চাপা/ডানে খালি নয়), মোবাইলে
   পর্দার মাঝখানে। বিজ্ঞাপনের প্রতিটি অংশ — ট্যাব, তালিকা, ফর্ম,
   ছবি যোগের জায়গা, প্রিভিউ — একই কলামে মাঝখানে। */
main, main.wide { width: 100%; max-width: 1060px;
  margin-left: auto; margin-right: auto; box-sizing: border-box; }
@media (min-width: 900px) {
  main, main.wide { width: min(1060px, calc(100vw - 196px));
    margin-left: max(156px, calc(156px + (100vw - 156px - min(1060px, calc(100vw - 196px))) / 2));
    margin-right: auto; padding-left: 16px; padding-right: 16px; }
}
.ads-page, .ads-composer, .ads-sec, .ads-tabs, .ads-form {
  width: 100%; max-width: 1060px; margin-left: auto; margin-right: auto; }
.ads-form .file-drop, .ads-form .file-picked, .ads-house-form .file-drop,
.ads-house-form .file-picked { margin-left: auto; margin-right: auto;
  text-align: center; }
.ads-form .pv-banner, .ads-sec .pv-banner { margin-left: auto; margin-right: auto; }
@media (min-width: 900px) {
  .ads-form > .pv-banner { margin-left: 0; margin-right: 0; }
}
.story-toggle, .story-search, .writer-grid, .writers-toolbar {
  margin-left: auto; margin-right: auto; }

/* ——— ব্যাচ ২৮: গল্পের টগল/সার্চ সরু মাঝখানে, ডেস্কটপে ← হোম
   নেই (সাইডবারে হোম আছে; মোবাইলে থাকে), বিজ্ঞাপন প্রিভিউ
   ফর্মের মাথার সঙ্গে এক লাইনে, ছবি-যোগ ছোট সরু মাঝখানে,
   সব অংশ সমান সামঞ্জস্যপূর্ণ। ——— */
@media (min-width: 900px) {
  .story-toggle { max-width: 420px; margin-left: auto; margin-right: auto; }
  .sl-tools { max-width: 560px; margin-left: auto; margin-right: auto; }
  .page-back-home { display: none; }
  .ads-form > .ads-preview { grid-column: 2; grid-row: 1 / span 20;
    align-self: start; position: sticky; top: 96px; margin-top: 22px;
    width: 100%; max-width: 400px; }
}
.ads-preview .pv-feedhead { padding: 0 4px 10px; margin: 0; }
.ads-preview .pv-banner { margin: 0; width: 100%; max-width: 400px; }
@media (max-width: 899px) {
  .ads-preview { max-width: 440px; margin: 16px auto; }
  .ads-preview .pv-banner { max-width: 440px; }
}
.ads-form .file-drop, .ads-house-form .file-drop {
  max-width: 360px; margin-left: auto; margin-right: auto;
  padding: 18px 14px 16px; }
.ads-form .file-drop .fd-ic svg, .ads-house-form .file-drop .fd-ic svg {
  width: 24px; height: 24px; }
.ads-form .file-picked, .ads-house-form .file-picked {
  max-width: 360px; margin-left: auto; margin-right: auto; }
.ads-form .ad-size-note, .ads-house-form .ad-size-note {
  text-align: center; }
.ads-sec-head, .ads-tabs, .ads-composer, .ads-house-form {
  width: 100%; max-width: 1060px; margin-left: auto; margin-right: auto; }
.ads-house-form { max-width: 640px; }
.ads-form > button[type=submit] { justify-self: center;
  display: block; margin-left: auto; margin-right: auto; }

/* ——— ব্যাচ ২৯: প্রিভিউ ফর্মের একদম ওপরের লাইনে (নতুন বিজ্ঞাপন
   শিরোনামের সঙ্গে এক লাইনে, ডানে ওপরে ফাঁকা নয়), কত দিন ঘর
   পুরো মাপের (আগে নম্বর-ঘরে প্রস্থ/প্যাডিং ছিল না বলে ছোট ভাঙা
   লাগত) মোট টাকার সঙ্গে ফাঁক রেখে, গল্পের সব অংশ একই 640px
   মাঝখানের কলামে। ——— */
@media (min-width: 900px) {
  .ads-form-admin > .ads-preview { margin-top: -57px; }
  .stories-head, .stories-toggle, .stories-tools, .stories-pane {
    width: 100%; max-width: 640px;
    margin-left: auto; margin-right: auto; }
  .stories-head { justify-content: space-between; }
  .stories-pane .story-list-row { padding-left: 4px; padding-right: 4px; }
}
.days-field input[type=number] { width: 200px; max-width: 55%;
  min-height: 48px; padding: 11px 14px; font: inherit; font-size: 1rem;
  vertical-align: middle; }
.days-field .bk-amt { display: inline-flex; align-items: center;
  min-height: 48px; margin: 0 0 0 16px; vertical-align: middle;
  white-space: nowrap; }

/* ——— ব্যাচ ৩০: ছবি যোগের বাক্স ফর্মের ঘরগুলোর সমান প্রস্থে
   (আগে 360px সরু হয়ে মাঝখানে ছোট লাগত)। বাছাই-করা ছবির
   সারিও একই প্রস্থে। ——— */
.ads-form .file-drop, .ads-house-form .file-drop,
.ads-form .file-picked, .ads-house-form .file-picked {
  width: 100%; max-width: none; box-sizing: border-box;
  margin-left: 0; margin-right: 0; }

/* ——— ব্যাচ ৩০ অডিট: সেটিংসের শতাংশ ঘর পুরো মাপের (আগে ছোট
   ভাঙা, সংরক্ষণ বোতাম পাশে চেপে ছিল), স্টুডিওর শিরোনাম/ফেরা
   ফর্মের 640px কলামের সঙ্গে এক লাইনে, প্রকাশ বার কভার/প্রিভিউ
   ঢেকে রাখে না (নিচে ফাঁক)। ——— */
input[name=vat_rate], input[name=site_share_rate] {
  width: 200px; max-width: 100%; min-height: 48px;
  padding: 11px 14px; font: inherit; font-size: 1rem; display: block; }
input[name=site_share_rate] + button[type=submit] {
  display: block; margin-top: 22px; }
@media (min-width: 900px) {
  main:has(.card.studio) .page-back, .studio-head {
    width: 100%; max-width: 640px;
    margin-left: auto; margin-right: auto; }
}
.card.studio form { padding-bottom: 96px; }

/* ——— ব্যাচ ৩১: ডেস্কটপে হোম গল্প পেজের প্রস্থে (640px কলাম)
   মাঝখানে — আগে হোম/হিসাব/লেখক/অনুমোদন/চিঠি/সেটিংস/গল্প পেজ
   1060px ছড়ানো ছিল, গল্প পেজ 640px, মাপ মিলত না। এখন সব
   ড্যাশবোর্ড পেজ একই 640px মাঝখানের কলামে (main 672px,
   দুই পাশে 16px প্যাডিং), সাইডবারের পরের জায়গার ঠিক মাঝখানে।
   শুধু বিজ্ঞাপন 1060px থাকে — ফর্ম বাঁয়ে, প্রিভিউ ডানে লাগে।
   মোবাইলে আগের মতো পুরো প্রস্থ। হোমের নিচের ফাঁকও কমানো। ——— */
@media (min-width: 900px) {
  main, main.wide { width: min(672px, calc(100vw - 196px));
    max-width: 672px;
    margin-left: max(156px, calc(156px + (100vw - 156px - min(672px, calc(100vw - 196px))) / 2));
    margin-right: auto; padding-left: 16px; padding-right: 16px;
    padding-bottom: 16px; }
  main:has(.ads-page), main:has(.ads-composer) {
    width: min(1060px, calc(100vw - 196px)); max-width: 1060px;
    margin-left: max(156px, calc(156px + (100vw - 156px - min(1060px, calc(100vw - 196px))) / 2)); }
  .adm-home { gap: 12px; }
  .home-essentials { padding: 16px 18px; }
  .adm-home .home-essentials { margin-bottom: 0; }
  .demo-strip { margin-bottom: 0; }
}
@media print {
  main, main.wide { width: auto; max-width: none;
    margin-left: auto; margin-right: auto; }
}

/* ——— ব্যাচ ৩২: বিজ্ঞাপন মোবাইলে ← হোম নেই (নিচের মেনুতে হোম
   আছেই), ফর্মের সব ঘর আগে, প্রিভিউ সবার পরে (আগে ছবি যোগের
   পরেই প্রিভিউ এসে ঘরগুলো নিচে ঢাকা পড়ত)। স্টুডিও মোবাইলে
   ← হোম ছোট; ডেস্কটপে সাইডবার থাকে, প্রকাশ বার ঘরের ওপর
   উঠে ঢাকে না (স্থির, ফর্মের শেষে)। ——— */
main:has(.ads-page) .page-back-home { display: none; }
@media (max-width: 899px) {
  .ads-form { display: flex; flex-direction: column; }
  .ads-form > .ads-preview { order: 10; width: 100%; }
  .ads-form > button[type=submit] { order: 11; }
  body:has(.card.studio) .main-nav,
  body:has(.card.studio) .more-sheet { display: none !important; }
  main:has(.card.studio) .page-back { margin: 0 0 8px; }
  main:has(.card.studio) .back-btn { padding: 4px 11px;
    font-size: .8rem; gap: 4px; min-height: 0; margin-top: 0; }
  main:has(.card.studio) .back-btn svg { width: 17px; height: 12px; }
}
@media (min-width: 900px) {
  .studio-foot { position: static; }
  .card.studio form { padding-bottom: 24px; }
}

/* ——— ব্যাচ ৩৩: বিজ্ঞাপন মোবাইলে লিংকসহ ফর্মের ঘরে চাপ দিলে
   ব্রাউজার ঘরটা স্ক্রিনের একদম নিচে এনে নিচের মেনুর নিচে ঢেকে
   ফেলত (পেজের নিচের ফাঁক ঠিক থাকলেও)। ঘরগুলোতে scroll-margin
   দিলে ফোকাস/স্ক্রলে ঘর মেনুর ওপরে থামে, ঢাকা পড়ে না। ——— */
@media (max-width: 899px) {
  .ads-form input, .ads-form select, .ads-form textarea,
  .ads-form button, .ads-form .field, .ads-form .switch-row {
    scroll-margin-top: 72px;
    scroll-margin-bottom: calc(92px + env(safe-area-inset-bottom)); }
}

/* ——— ব্যাচ ৩৫ (জাকিয়ার মতামত ২০২৬-১২-২৫): বিজ্ঞাপন অন্য পেজের
   একই 640px মাঝখানের মাপে (আগে 1060px চওড়া), প্রিভিউ একই
   কলামে ফর্মের পরে, যোগ করুন সবার শেষে; লেখার স্টুডিও আর
   চিঠি আরও স্মার্ট/সুন্দর — একটাই নরম পৃষ্ঠ, ভেতরে পাতলা লাইন,
   ডবল কার্ড নয়, ডার্ক নিরপেক্ষ কালো-ধূসর। ——— */
@media (min-width: 900px) {
  main:has(.ads-page), main:has(.ads-composer) {
    width: min(672px, calc(100vw - 196px)); max-width: 672px;
    margin-left: max(156px, calc(156px + (100vw - 156px - min(672px, calc(100vw - 196px))) / 2)); }
}
.ads-page, .ads-composer, .ads-sec, .ads-tabs, .ads-form,
.ads-sec-head, .ads-house-form {
  width: 100%; max-width: 640px; margin-left: auto; margin-right: auto; }
.ads-page > .sec-head h2 { font-size: 1.35rem; color: var(--maroon); }
html[data-theme="dark"] .ads-page > .sec-head h2 { color: #fff; }
.ads-tabs { gap: 5px; border-bottom: none; border-radius: 999px;
  background: rgba(244,156,187,.18); padding: 5px; margin: 6px auto 22px; }
html[data-theme="dark"] .ads-tabs { background: rgba(255,255,255,.07); }
.ads-tab { flex: 1 1 0; border-bottom: none; border-radius: 999px;
  margin-bottom: 0; padding: 9px 4px; min-height: 44px;
  text-align: center; font-size: .94rem; }
.ads-tabs .ads-tab.active { background: var(--primary); color: #fff;
  border-bottom-color: transparent;
  box-shadow: 0 5px 16px rgba(221,45,74,.32); }
.ads-form { display: flex; flex-direction: column; }
.ads-form > * { min-width: 0; }
.ads-form .field { margin-top: 18px; width: 100%; }
.ads-form input[type=text], .ads-form input[type=tel],
.ads-form select, .ads-form textarea, .ads-form .dd,
.ads-form .dd-btn, .ads-form .file-drop, .ads-form .file-picked {
  width: 100%; box-sizing: border-box; }
.ads-form .field > label { color: var(--maroon); font-size: .9rem;
  letter-spacing: .3px; }
html[data-theme="dark"] .ads-form .field > label { color: var(--tint); }
.ads-form input[type=text], .ads-form input[type=tel],
.ads-form select, .ads-form textarea {
  min-height: 52px; border-radius: 14px; border-color: var(--line);
  background: rgba(255,255,255,.72); }
html[data-theme="dark"] .ads-form input[type=text],
html[data-theme="dark"] .ads-form input[type=tel],
html[data-theme="dark"] .ads-form select,
html[data-theme="dark"] .ads-form textarea {
  background: rgba(255,255,255,.06); }
.ads-form .file-drop, .ads-house-form .file-drop {
  border: 1.5px dashed var(--tint); border-radius: 20px;
  background: rgba(244,156,187,.10); padding: 26px 16px 22px; }
html[data-theme="dark"] .ads-form .file-drop,
html[data-theme="dark"] .ads-house-form .file-drop {
  background: rgba(255,255,255,.04); }
.ads-form .switch-row { margin: 0; padding: 15px 2px;
  border-top: 1px solid var(--line); }
.ads-form > .ads-preview, .ads-form.ads-form-admin > .ads-preview {
  order: 10; position: static; width: 100%; max-width: 640px;
  margin: 30px auto 2px; }
.ads-preview::before { content: "প্রিভিউ"; display: block;
  font-size: .82rem; font-weight: 700; letter-spacing: 1.2px;
  color: var(--primary); margin: 0 2px 12px; }
.ads-preview .pv-feedhead { padding: 0 2px 10px; }
.ads-preview .pv-banner { width: 100%; max-width: none; margin: 0;
  border-radius: 20px; box-shadow: 0 10px 28px rgba(136,13,30,.10); }
.ads-preview .pv-media { aspect-ratio: 1200 / 628; }
.ads-form > button[type=submit] { order: 11; align-self: center;
  min-width: 230px; min-height: 54px; border-radius: 999px;
  margin-top: 24px; font-size: 1.02rem;
  box-shadow: 0 8px 22px rgba(221,45,74,.28); }
@media (max-width: 520px) {
  .ads-tab { font-size: .86rem; padding: 9px 2px; }
  .ads-form > button[type=submit] { width: 100%; }
}

/* লেখার স্টুডিও — একটাই নরম কাচ-পৃষ্ঠ, ভেতরে শান্ত লাইন */
.studio-head { align-items: center; margin-bottom: 16px; }
.studio-head h2 { font-size: 1.35rem; color: var(--maroon); }
html[data-theme="dark"] .studio-head h2 { color: #fff; }
.studio-head::after { content: ""; flex: 1; height: 1px;
  background: var(--line); }
.card.studio { background: var(--glass); border: 1px solid var(--line);
  border-radius: 24px; padding: 26px 28px 10px;
  box-shadow: 0 12px 34px rgba(136,13,30,.08);
  backdrop-filter: blur(12px) saturate(1.25);
  -webkit-backdrop-filter: blur(12px) saturate(1.25); }
.card.studio label { color: var(--primary); font-size: .8rem;
  font-weight: 700; letter-spacing: 1px; margin: 20px 0 2px; }
.card.studio form > label:first-of-type { margin-top: 2px; }
.card.studio input[name=title] { font-size: 1.85rem; line-height: 1.4;
  padding: 6px 2px 12px; border-bottom: 2px solid var(--tint); }
.card.studio input[name=title]:focus { border-bottom-color: var(--primary); }
.card.studio .studio-meta { gap: 0 24px; }
.card.studio textarea { min-height: 42dvh; margin-top: 8px;
  padding: 18px; border: 1px solid transparent; border-radius: 18px;
  background: rgba(244,156,187,.08); line-height: 2; }
.card.studio textarea:focus { border-color: var(--tint);
  background: rgba(255,255,255,.72); }
html[data-theme="dark"] .card.studio textarea {
  background: rgba(255,255,255,.04); }
html[data-theme="dark"] .card.studio textarea:focus {
  background: rgba(255,255,255,.06); border-color: rgba(255,255,255,.22); }
.card.studio .file-drop { border: 1.5px dashed var(--tint);
  border-radius: 18px; background: rgba(244,156,187,.08);
  padding: 20px 14px; }
html[data-theme="dark"] .card.studio .file-drop {
  background: rgba(255,255,255,.04); }
.card.studio .cv-preview { margin-top: 18px; padding-top: 16px; }
.studio-foot { display: flex; align-items: center; gap: 14px;
  margin-top: 22px; padding: 14px 2px calc(12px + env(safe-area-inset-bottom)); }
.studio-foot .wc-row { margin: 0 auto 0 0; padding: 5px 14px;
  border-radius: 999px; background: rgba(244,156,187,.18);
  color: var(--maroon); font-weight: 700; }
html[data-theme="dark"] .studio-foot .wc-row {
  background: rgba(255,255,255,.07); color: var(--tint); }
.studio-foot .btn-solid { min-width: 200px; min-height: 52px;
  box-shadow: 0 8px 22px rgba(221,45,74,.28); }
@media (max-width: 640px) {
  .card.studio { padding: 20px 18px 6px; border-radius: 20px; }
  .card.studio input[name=title] { font-size: 1.55rem; }
  .card.studio textarea { min-height: 36dvh; padding: 14px; }
  .studio-foot .btn-solid { min-width: 0; }
}

/* চিঠি — কাগজের মতো একেকটা নরম পৃষ্ঠ, একমুখী, উত্তর-চিহ্ন নেই */
.letters-sec { max-width: 640px; margin-left: auto; margin-right: auto;
  padding: 4px 0; }
.letters-sec .sec-head { margin-bottom: 16px; }
.letters-sec .sec-head svg { width: 21px; height: 21px; padding: 9px;
  box-sizing: content-box; border-radius: 50%;
  background: rgba(244,156,187,.28); color: var(--primary); }
html[data-theme="dark"] .letters-sec .sec-head svg {
  background: rgba(255,255,255,.08); }
.letters-sec .sec-head h2 { font-size: 1.35rem; color: var(--maroon); }
html[data-theme="dark"] .letters-sec .sec-head h2 { color: #fff; }
.letter-stack { display: grid; gap: 14px; }
.letter-paper { background: var(--glass); border: 1px solid var(--line);
  border-left: 3px solid var(--tint);
  border-radius: 6px 20px 20px 20px; padding: 18px 20px 16px;
  box-shadow: 0 8px 26px rgba(136,13,30,.07);
  backdrop-filter: blur(12px) saturate(1.25);
  -webkit-backdrop-filter: blur(12px) saturate(1.25); }
.letter-paper:last-child { border-bottom: 1px solid var(--line); }
.letter-head { gap: 13px; }
.letter-head .avatar { width: 44px; height: 44px;
  box-shadow: 0 0 0 2px var(--tint); }
.letter-who b { color: var(--maroon); font-size: 1.03rem; }
html[data-theme="dark"] .letter-who b { color: #fff; }
.letter-who .meta { font-size: .82rem; margin-top: 1px; }
.letter-text { margin-top: 13px; line-height: 1.95; }
.letter-paper .letter-story { display: inline-block; margin-top: 13px;
  padding: 3px 13px; border-radius: 999px;
  background: rgba(244,156,187,.22); color: var(--maroon);
  font-weight: 600; }
html[data-theme="dark"] .letter-paper .letter-story {
  background: rgba(255,255,255,.07); color: var(--tint); }
.letter-empty { background: var(--glass); border: 1px dashed var(--tint);
  border-radius: 20px; padding: 36px 18px; }
@media (max-width: 520px) {
  .letter-paper { padding: 16px 16px 14px; }
  .letter-stack { gap: 12px; }
}

/* ব্যাচ ৩৬: লেখক হোন ছবির বাক্স অনেক ছোট ও হালকা;
   স্টুডিওর বাইরের বড় কার্ড নেই (ডাবল কার্ড ভাব যাবে) —
   ভেতরের লেখার জায়গা আর কভার আগের মতোই গোছানো। */
.join-photo-box { max-width: 176px; padding: 14px 12px;
  border-width: 1px; border-color: var(--tint); border-radius: 18px;
  background: rgba(244,156,187,.07); }
.join-photo-box:hover, .join-photo-box.drag {
  background: rgba(244,156,187,.13); }
html[data-theme="dark"] .join-photo-box { background: rgba(255,255,255,.04);
  border-color: rgba(255,255,255,.22); }
.join-photo-ph { gap: 6px; }
.join-photo-ph svg { width: 22px; height: 22px; }
.join-photo-ph small { font-size: .8rem; line-height: 1.5; }
.join-photo-pick { padding: 7px 18px; font-size: .88rem; }
.card.studio { background: transparent; border: none; box-shadow: none;
  backdrop-filter: none; -webkit-backdrop-filter: none;
  border-radius: 0; padding: 2px 2px 6px; }
@media (max-width: 640px) {
  .card.studio { padding: 2px 2px 6px; border-radius: 0; }
}
.card.studio .cover-field { background: transparent; border: none;
  box-shadow: none; padding: 0; margin-top: 0; }

"""

def _icon(paths, size=15):
    return ('<svg viewBox="0 0 24 24" width="%d" height="%d" fill="none" stroke="currentColor" '
            'stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">%s</svg>'
            % (size, size, paths))


# নেভিগেশনের আইকন — শুধু নিচের পিলের জন্য। ইউজারের নিজের ছবি থেকে আঁকা:
# পালক (লেখার স্টুডিও), লেখার লাইনসহ খোলা বই (গল্পের তালিকা), ভরাট বাড়ি
# (হোম) — জেনেরিক Material আইকন নয়। ভরা (filled), fill="currentColor"
# — নেভ আইকন — ইউজারের নিজের ডিজাইন থেকে নেওয়া। হোম আর গল্পের তালিকা
# Share.icon.svg শিটের প্রথম দুই আইকন (বাড়ি, চেকলিস্ট-টাইল); লেখার
# স্টুডিও Edit-dark.svg-র এডিট আইকন (গোল ফ্রেমে তির্যক পেন্সিল);
# বিজ্ঞাপন মেগাফোন — লুনার পছন্দ, হোমের স্টাইলের ভাই। চারটেই ভরাট,
# একই ওজন, একই গোল কোণ — এক সেট। প্রতিটি আইকনের পেছনে তার বাইরের
# আকৃতির হালকা ব্লার করা রোজ-গ্রেডিয়েন্ট বর্ডার (ইউজারের SVG-র
# বর্ডার-ইফেক্ট; গ্রেডিয়েন্ট আমাদের প্যালেটের — গাঢ় রোজ → রোজ →
# নরম রোজ; আইকনের নিজের রং (নীল/সবুজ/ধূসর) কখনো ব্যবহার হয় না)।
# বর্ডার হালকা রাখা হয়েছে (অস্বচ্ছতা ০.৫৫, ব্লার ১.১) — ভারী রেখা নয়,
# নরম আভা। আইকন fill="currentColor" — নেভে গোলাপি, সক্রিয় পিলে
# সাদা, hover/tap-এ পার্পেল। কাটা অংশ (টাইলের চেক/লাইন)
# fill-rule="evenodd"; ফ্রেম+পেন্সিল আর মেগাফোনের জোড়া অংশ nonzero —
# evenodd দিলে জোড়া জায়গায় ফুটো হয়ে যেত। টাইলের চেক/লাইন আসল
# ডিজাইনের চেয়ে একটু মোটা করা হয়েছে — আসল রেখা ২০px-এ প্রায়
# অদৃশ্য হয়ে যেত। Share আইকন (শিটের শেষটি) আপাতত বসানো হয়নি —
# ভবিষ্যতের জন্য রাখা। নীল বইয়ের PNG আর নীল বাড়ির PNG ব্যবহার
# করা হয়নি — দুটোই SVG শিট দিয়ে বদলানো হয়েছে।
# আইকন পরিষ্কার কালো, ধার তীক্ষ্ণ — পেছনে ব্লার/গ্রেডিয়েন্ট হ্যালো নেই
# (নূরের রিভিউ ২০২৬-১২-২৩: লাল আভা আর মাঝখানের ফাঁকে লাল ভরাট যাবে না)।
NAV_DEFS = ""


def _nav_icon(paths, size=20, halo=None, rule='evenodd'):
    # halo আর্গুমেন্ট পুরনো ডাকের জন্য রাখা, ব্যবহার হয় না — আইকন একটাই
    # পরিষ্কার আকৃতি, মাঝখানের ফাঁক (evenodd) একদম খালি থাকে।
    rule_attr = ' fill-rule="evenodd"' if rule == 'evenodd' else ''
    return ('<svg viewBox="0 0 24 24" width="%d" height="%d" fill="currentColor" '
            'aria-hidden="true"><path%s d="%s"/></svg>' % (size, size, rule_attr, paths))


# Home আইকন — হুবহু ইউজারের Share.icon.svg থেকে নেওয়া (উপরের সারির ১ম
# আইকন, G12 গ্রুপের path, class st2): চওড়া গোল ছাদ, গোল চূড়া, নিচে
# মাঝখানে খিলান-কাটা দরজা, গোল কোণা। পাথের ডেটা একটাও বদলানো হয়নি —
# শুধু 24x24 viewBox-এ rescale/translate করা হয়েছে। রং শুধু গোলাপি
# (fill="currentColor" — নেভে গোলাপি, সক্রিয় পিলে সাদা); নীল/টিল নয়।
# আউটলাইন বাড়ির ছবি ইউজার বাতিল করেছে — ওটা কখনো ব্যবহার হবে না।
NAV_HOME = _nav_icon('M 13.55 15.89 C 12.77 15.12 11.61 15.03 10.73 15.65 C 10.07 16.13 9.66 16.88 9.65 17.70 L 9.65 21.60 C 9.64 22.95 8.60 24.00 7.25 24.00 L 4.94 23.99 C 2.27 23.99 0.24 21.71 0.24 19.12 L 0.24 10.75 C 0.24 9.17 1.03 7.83 2.22 6.85 L 8.41 1.75 C 10.46 0.06 13.47 0.00 15.53 1.71 L 22.02 7.06 C 23.10 7.96 23.75 9.32 23.75 10.74 L 23.76 19.12 C 23.76 21.71 21.73 23.99 19.06 23.99 L 16.74 24.00 C 15.40 24.00 14.36 22.95 14.35 21.60 L 14.35 17.70 C 14.34 17.01 14.05 16.38 13.55 15.89 L 13.55 15.89 L 13.55 15.89 Z')
NAV_BOOK = _nav_icon('M6.5 0.2 L17.5 0.2 Q23.8 0.2 23.8 6.5 L23.8 17.5 Q23.8 23.8 17.5 23.8 L6.5 23.8 Q0.2 23.8 0.2 17.5 L0.2 6.5 Q0.2 0.2 6.5 0.2 Z M4.92 8.58 L6.08 7.62 L6.98 8.72 L5.82 9.68 Z M6.94 9.72 L5.86 8.68 L8.46 5.98 L9.54 7.02 Z M4.92 16.68 L6.08 15.72 L6.98 16.82 L5.82 17.78 Z M6.94 17.82 L5.86 16.78 L8.46 14.08 L9.54 15.12 Z M12.0 7.6 h6.6 a0.7 0.7 0 0 1 0 1.4 h-6.6 a0.7 0.7 0 0 1 0 -1.4 Z M12.0 15.7 h6.6 a0.7 0.7 0 0 1 0 1.4 h-6.6 a0.7 0.7 0 0 1 0 -1.4 Z', halo='M6.5 0.2 L17.5 0.2 Q23.8 0.2 23.8 6.5 L23.8 17.5 Q23.8 23.8 17.5 23.8 L6.5 23.8 Q0.2 23.8 0.2 17.5 L0.2 6.5 Q0.2 0.2 6.5 0.2 Z')
NAV_EDIT = _nav_icon('M15.089,20.431h-6.821c-2.497,0-4.518-2.022-4.518-4.518v-6.821c0-2.497,2.022-4.518,4.518-4.518h2.885c0.368,0,0.669,0.301,0.669,0.669h0c0,0.368-0.301,0.669-0.669,0.669h-2.885c-1.754,0-3.18,1.426-3.18,3.18v6.821c0,1.754,1.426,3.18,3.18,3.18h6.821c1.754,0,3.18-1.426,3.18-3.18v-3.615c0-0.368,0.301-0.669,0.669-0.669h0c0.368,0,0.669,0.301,0.669,0.669v3.615c0,2.497-2.022,4.518-4.518,4.518Z M8.676,11.588l7.269-7.283c0.475-0.475,1.111-0.737,1.787-0.737s1.305,0.261,1.78,0.737c0.475,0.475,0.737,1.111,0.737,1.78s-0.261,1.305-0.737,1.78l-7.269,7.269-3.521,0.04-0.047-3.595h0v0.006ZM9.587,14.293l2.283-0.027,5.543-5.536-2.323-2.323-5.529,5.5360.027,2.349h0ZM18.035,8.107l0.857-0.856c0.643-0.643,0.643-1.687,0-2.323-0.308-0.308-0.723-0.482-1.165-0.482s-0.85,0.167-1.165,0.482l-0.857,0.856,2.323,2.323h0.007Z', halo='M15.089,20.431h-6.821c-2.497,0-4.518-2.022-4.518-4.518v-6.821c0-2.497,2.022-4.518,4.518-4.518h2.885c0.368,0,0.669,0.301,0.669,0.669h0c0,0.368-0.301,0.669-0.669,0.669h-2.885c-1.754,0-3.18,1.426-3.18,3.18v6.821c0,1.754,1.426,3.18,3.18,3.18h6.821c1.754,0,3.18-1.426,3.18-3.18v-3.615c0-0.368,0.301-0.669,0.669-0.669h0c0.368,0,0.669,0.301,0.669,0.669v3.615c0,2.497-2.022,4.518-4.518,4.518Z', rule='nonzero')

def _heart(filled):
    """কমেন্টের লাইক-চিপের হার্ট — লাইক থাকলে ভরা গোলাপি, না থাকলে শুধু রেখা।"""
    path = ('<path d="M20.84 4.61a5.5 5.5 0 0 0-7.78 0L12 5.67l-1.06-1.06a5.5 5.5 0 0 0-7.78 '
            '7.78l1.06 1.06L12 21.23l7.78-7.78 1.06-1.06a5.5 5.5 0 0 0 0-7.78z"/>')
    if filled:
        return ('<svg viewBox="0 0 24 24" width="15" height="15" fill="currentColor" '
                'aria-hidden="true">' + path + '</svg>')
    return ('<svg viewBox="0 0 24 24" width="15" height="15" fill="none" stroke="currentColor" '
            'stroke-width="2" stroke-linecap="round" stroke-linejoin="round" '
            'aria-hidden="true">' + path + '</svg>')
# বিজ্ঞাপন নেভ আইকন — ৫ নম্বর মিনিমাল লাইন মেগাফোন (MEGAPHONE-এর মতোই),
# evenodd — ভেতরের ফাঁকা জায়গাগুলো (ঘণ্টার ভেতর, হাতল) ফাঁকাই থাকে।
NAV_ADS = _nav_icon('M16.66 0.93 L16.35 1.15 L15.49 2.43 L15.49 2.84 L15.79 3.10 L16.11 3.08 L16.35 2.86 L17.17 1.65 L17.26 1.22 L16.98 0.96 L16.68 0.93 Z M11.97 2.67 L11.51 2.85 L11.11 3.32 L11.02 3.64 L11.04 4.87 L10.81 5.80 L10.22 6.96 L9.13 8.38 L7.91 9.46 L6.88 10.12 L2.32 12.44 L1.72 13.00 L1.36 13.50 L1.11 14.03 L0.92 14.80 L0.92 15.51 L1.08 16.24 L1.45 16.99 L1.83 17.47 L2.48 18.01 L3.28 18.37 L4.01 18.51 L5.45 18.39 L8.19 22.60 L8.55 22.93 L9.05 23.11 L9.62 23.07 L10.03 22.88 L10.36 22.53 L10.52 22.07 L10.36 21.05 L8.99 18.15 L10.06 17.31 L10.15 17.06 L10.10 16.27 L11.19 15.95 L12.42 15.77 L14.75 15.84 L15.61 16.07 L16.30 16.39 L17.44 17.28 L17.98 17.48 L18.39 17.44 L18.78 17.23 L19.18 16.60 L19.11 15.87 L16.81 10.97 L17.29 10.54 L17.63 9.95 L17.68 9.42 L17.49 8.85 L17.12 8.39 L16.75 8.18 L16.36 8.09 L15.46 8.13 L13.12 3.16 L12.65 2.76 L11.99 2.67 Z M12.10 3.46 L11.84 3.68 L11.79 5.14 L11.52 6.19 L10.63 7.85 L9.95 8.67 L8.96 9.60 L6.02 11.65 L6.05 11.91 L8.07 16.16 L9.28 15.68 L11.01 15.18 L12.28 14.97 L13.68 14.93 L15.07 15.09 L16.02 15.36 L17.03 15.89 L17.78 16.50 L18.26 16.59 L18.38 16.31 L18.22 15.87 L12.64 4.00 L12.41 3.57 L12.13 3.46 Z M20.90 6.45 L19.34 7.40 L19.23 7.74 L19.42 8.09 L19.85 8.16 L21.37 7.19 L21.50 6.99 L21.41 6.67 L21.15 6.47 L20.92 6.45 Z M16.14 8.89 L15.87 9.01 L16.46 10.19 L16.79 9.86 L16.85 9.42 L16.64 9.05 L16.16 8.89 Z M5.15 11.92 L2.69 13.17 L2.22 13.64 L1.83 14.37 L1.72 15.40 L2.11 16.54 L2.69 17.19 L3.46 17.60 L3.87 17.69 L4.74 17.64 L7.35 16.56 L5.16 11.93 Z M21.15 13.86 L20.92 13.95 L20.73 14.23 L20.73 14.48 L20.95 14.75 L22.50 15.18 L23.03 15.05 L23.12 14.64 L22.93 14.34 L21.17 13.86 Z M9.19 16.57 L8.42 16.92 L8.62 17.30 L9.29 17.01 L9.20 16.58 Z M7.66 17.28 L6.19 17.99 L8.76 22.01 L9.07 22.27 L9.48 22.25 L9.74 21.94 L9.70 21.55 L7.67 17.29 Z')

# থিম টগল আইকন — ইউজারের custom-theme.svg (দ্বিতীয় আইকন: এক আইকনে
# দুই রঙের সূর্য) — আকৃতি হুবহু, রং শুধু আমাদের প্যালেটে: বাম অর্ধেক
# গাঢ় রোজ, ডান অর্ধেক নরম রোজ; কমলা/কালো নয়।
# থিম টগল আইকন — ইউজারের light-mode.svg-র সূর্যের আসল path হুবহু
# (আকৃতি একদম তেমনই, রং শুধু currentColor = আমাদের গোলাপি প্যালেট; কমলা/
# কালো ব্যাকগ্রাউন্ড নয়, লাল বোতাম নয়)। একটাই আইকন, সব পেজে একই — চাপলেই
# ডার্ক মোড হয়। /join-এ এই বোতাম থাকে না (bare পেজ) — আর /join ও /login
# পেজে ডার্ক মোড একদমই থাকে না: ফর্মের পেজ আর লগইন পেজ, তাই সবসময়
# হালকা/সাদা। page() bare পেজে THEME_JS বসায় না, data-theme সরিয়ে দেয়;
# সংরক্ষিত পছন্দ ছোঁয়া হয় না — অন্য পেজে ডার্ক মোড আগের মতোই থাকে।
THEME_ICON = ('<svg viewBox="0 0 640 640" aria-hidden="true">'
    '<path d="M476.48,340.27c30.72-13.03,64.48-20.27,99.95-20.27h0c-33.53,0-65.53-6.47-94.87-18.19-10.44-4.17-13.07-17.69-4.95-25.47,22.82-21.85,50.06-39.84,81.15-52.4h0c-31.08,12.56-63.18,18.54-94.78,18.67-11.24.05-18.74-11.51-14.13-21.76,12.97-28.81,31.49-55.7,55.61-78.99h0c-24.12,23.29-51.63,40.86-80.88,52.82-10.4,4.25-21.69-3.65-21.25-14.88,1.23-31.57,8.33-63.44,21.97-94.07h0c-14.43,32.4-34.77,60.31-59.18,83.07-7.93,7.4-20.61,4.7-24.85-5.28-13.03-30.72-20.27-64.48-20.27-99.95h0c0,33.53-6.47,65.53-18.19,94.87-4.17,10.44-17.69,13.07-25.47,4.95-21.85-22.82-39.84-50.06-52.4-81.15h0c12.56,31.08,18.54,63.18,18.67,94.78.05,11.24-11.51,18.74-21.76,14.13-28.81-12.97-55.7-31.49-78.99-55.61h0c23.29,24.12,40.86,51.63,52.82,80.88,4.25,10.41-3.65,21.69-14.88,21.25-31.57-1.23-63.44-8.33-94.07-21.97h0c32.4,14.43,60.31,34.78,83.07,59.18,7.4,7.93,4.7,20.61-5.28,24.85-30.72,13.03-64.48,20.27-99.95,20.27h0c33.53,0,65.53,6.47,94.87,18.19,10.44,4.17,13.07,17.69,4.95,25.47-22.82,21.85-50.06,39.84-81.15,52.4h0c31.08-12.56,63.18-18.54,94.78-18.67,11.24-.05,18.74,11.51,14.13,21.76-12.97,28.81-31.49,55.7-55.61,78.99h0c24.12-23.29,51.63-40.86,80.88-52.82,10.4-4.25,21.69,3.65,21.25,14.88-1.23,31.57-8.33,63.44-21.97,94.07h0c14.43-32.4,34.77-60.31,59.18-83.07,7.93-7.4,20.61-4.7,24.85,5.28,13.03,30.72,20.27,64.48,20.27,99.95h0c0-33.53,6.47-65.53,18.19-94.87,4.17-10.44,17.69-13.07,25.47-4.95,21.85,22.82,39.84,50.06,52.4,81.15h0c-12.56-31.08-18.54-63.18-18.67-94.78-.05-11.24,11.51-18.74,21.76-14.13,28.81,12.97,55.7,31.49,78.99,55.61h0c-23.29-24.12-40.86-51.63-52.82-80.88-4.25-10.4,3.65-21.69,14.88-21.25,31.57,1.23,63.44,8.33,94.07,21.97h0c-32.4-14.43-60.31-34.78-83.07-59.18-7.4-7.93-4.7-20.61,5.28-24.85ZM320,454.23c-74.13,0-134.23-60.09-134.23-134.23s60.09-134.23,134.23-134.23,134.23,60.09,134.23,134.23-60.09,134.23-134.23,134.23Z" fill="currentColor"/></svg>')

THEME_JS = """
(function () {
  var key = 'shobder-shohor-theme';
  var root = document.documentElement;
  try { if (localStorage.getItem(key) === 'dark') root.setAttribute('data-theme', 'dark'); } catch (e) {}
  document.querySelectorAll('.theme-toggle, [data-theme-toggle]').forEach(function (b) {
    b.addEventListener('click', function () {
      var dark = root.getAttribute('data-theme') !== 'dark';
      if (dark) root.setAttribute('data-theme', 'dark'); else root.removeAttribute('data-theme');
      try { localStorage.setItem(key, dark ? 'dark' : 'light'); } catch (e) {}
    });
  });
})();
"""


# প্রোফাইল নেভ — আইকন নয়, সরাসরি ছোট প্রোফাইল ছবি (ইউজারের সিদ্ধান্ত
# 2026-12-04): নেভে লগইন করা মানুষের ছবির বৃত্ত দেখা যায়; ছবি না
# থাকলে নামের প্রথম অক্ষরের গোলাপি বৃত্ত। user-light.svg-র প্রোফাইল
# সেটিং আইকন (মানুষ + ডানে সেটিংস স্লাইডার) আর ব্যবহার হচ্ছে না।
# PROFILE_AVATAR চিহ্নটি page()-এ ছবি দিয়ে বদলে যায়।


ICON_HOME = _icon('<path d="M3 9l9-7 9 7v11a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z"/><path d="M9 22V12h6v10"/>')
ICON_BOOK = _icon('<path d="M2 3h6a4 4 0 0 1 4 4v14a3 3 0 0 0-3-3H2z"/><path d="M22 3h-6a4 4 0 0 0-4 4v14a3 3 0 0 1 3-3h7z"/>')
ICON_PEN = _icon('<path d="M12 20h9"/><path d="M16.5 3.5a2.121 2.121 0 0 1 3 3L7 19l-4 1 1-4L16.5 3.5z"/>')
ICON_CHAT = _icon('<path d="M21 11.5a8.38 8.38 0 0 1-.9 3.8 8.5 8.5 0 0 1-7.6 4.7 8.38 8.38 0 0 1-3.8-.9L3 21l1.9-5.7a8.38 8.38 0 0 1-.9-3.8 8.5 8.5 0 0 1 4.7-7.6 8.38 8.38 0 0 1 3.8-.9h.5a8.48 8.48 0 0 1 8 8v.5z"/>')
ICON_TAG = _icon('<path d="M20.59 13.41l-7.17 7.17a2 2 0 0 1-2.83 0L2 12V2h10l8.59 8.59a2 2 0 0 1 0 2.82z"/><circle cx="7" cy="7" r="1.4"/>')
ICON_IMG = _icon('<rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><path d="M21 15l-5-5L5 21"/>', 20)
# মেগাফোন — গেটওয়ের ব্যানার ফলব্যাকের মতোই; ছবি না থাকলে প্রিভিউতে এটাই দেখায়।
# বিজ্ঞাপন আইকন — ব্যবহারকারীর বাছাই করা ৫ নম্বর: মিনিমাল লাইন মেগাফোন
# (স্টক ছবি থেকে ট্রেস করা — ঘণ্টা + হাতল + ৩টি রেখা)। সাদা, গোলাপির ওপরে;
# সাউন্ড/স্পিকার নয়, বিজ্ঞাপন বোঝায়।
MEGAPHONE = ('<svg viewBox="0 0 24 24" fill="#fff" aria-hidden="true">'
             '<path fill-rule="evenodd" d="M16.66 0.93 L16.35 1.15 L15.49 2.43 L15.49 2.84 L15.79 3.10 L16.11 3.08 L16.35 2.86 L17.17 1.65 L17.26 1.22 L16.98 0.96 L16.68 0.93 Z M11.97 2.67 L11.51 2.85 L11.11 3.32 L11.02 3.64 L11.04 4.87 L10.81 5.80 L10.22 6.96 L9.13 8.38 L7.91 9.46 L6.88 10.12 L2.32 12.44 L1.72 13.00 L1.36 13.50 L1.11 14.03 L0.92 14.80 L0.92 15.51 L1.08 16.24 L1.45 16.99 L1.83 17.47 L2.48 18.01 L3.28 18.37 L4.01 18.51 L5.45 18.39 L8.19 22.60 L8.55 22.93 L9.05 23.11 L9.62 23.07 L10.03 22.88 L10.36 22.53 L10.52 22.07 L10.36 21.05 L8.99 18.15 L10.06 17.31 L10.15 17.06 L10.10 16.27 L11.19 15.95 L12.42 15.77 L14.75 15.84 L15.61 16.07 L16.30 16.39 L17.44 17.28 L17.98 17.48 L18.39 17.44 L18.78 17.23 L19.18 16.60 L19.11 15.87 L16.81 10.97 L17.29 10.54 L17.63 9.95 L17.68 9.42 L17.49 8.85 L17.12 8.39 L16.75 8.18 L16.36 8.09 L15.46 8.13 L13.12 3.16 L12.65 2.76 L11.99 2.67 Z M12.10 3.46 L11.84 3.68 L11.79 5.14 L11.52 6.19 L10.63 7.85 L9.95 8.67 L8.96 9.60 L6.02 11.65 L6.05 11.91 L8.07 16.16 L9.28 15.68 L11.01 15.18 L12.28 14.97 L13.68 14.93 L15.07 15.09 L16.02 15.36 L17.03 15.89 L17.78 16.50 L18.26 16.59 L18.38 16.31 L18.22 15.87 L12.64 4.00 L12.41 3.57 L12.13 3.46 Z M20.90 6.45 L19.34 7.40 L19.23 7.74 L19.42 8.09 L19.85 8.16 L21.37 7.19 L21.50 6.99 L21.41 6.67 L21.15 6.47 L20.92 6.45 Z M16.14 8.89 L15.87 9.01 L16.46 10.19 L16.79 9.86 L16.85 9.42 L16.64 9.05 L16.16 8.89 Z M5.15 11.92 L2.69 13.17 L2.22 13.64 L1.83 14.37 L1.72 15.40 L2.11 16.54 L2.69 17.19 L3.46 17.60 L3.87 17.69 L4.74 17.64 L7.35 16.56 L5.16 11.93 Z M21.15 13.86 L20.92 13.95 L20.73 14.23 L20.73 14.48 L20.95 14.75 L22.50 15.18 L23.03 15.05 L23.12 14.64 L22.93 14.34 L21.17 13.86 Z M9.19 16.57 L8.42 16.92 L8.62 17.30 L9.29 17.01 L9.20 16.58 Z M7.66 17.28 L6.19 17.99 L8.76 22.01 L9.07 22.27 L9.48 22.25 L9.74 21.94 L9.70 21.55 L7.67 17.29 Z"/></svg>')

# প্রতিক্রিয়া — ফেসবুকের আকৃতি, গোলাপি প্যালেটে ব্যাজ।
# Like = গাঢ় গোলাপি বৃত্ত #DD2D4A + সাদা থাম্ব, Love = একই বৃত্ত + সাদা হার্ট,
# LIKE_OFF = চাপা-না-হওয়া অবস্থার আউটলাইন থাম্ব; applySaved পছন্দের ব্যাজ
# বোতামে বসিয়ে দেয়। COMMENT/SHARE = currentColor, CSS থেকে রং নেয়।
ICON_DEFS_SVG = """<svg id="shobder-icon-defs" width="0" height="0" style="position:absolute" aria-hidden="true"><defs><style xmlns="http://www.w3.org/2000/svg">
      .st0 {
        fill: #20023b;
      }

      .st1 {
        fill: #f9f9fa;
      }

      .st2 {
        fill: url(#linear-gradient2);
      }

      .st3 {
        fill: url(#linear-gradient10);
      }

      .st4 {
        fill: url(#linear-gradient21);
      }

      .st5 {
        fill: url(#linear-gradient1);
      }

      .st6 {
        fill: url(#linear-gradient9);
      }

      .st7 {
        fill: #1f013a;
      }

      .st8 {
        fill: url(#linear-gradient18);
      }

      .st9 {
        fill: #F26A8D;
      }

      .st10 {
        fill: url(#linear-gradient23);
      }

      .st11 {
        fill: url(#linear-gradient8);
      }

      .st12 {
        fill: #20023c;
      }

      .st13 {
        fill: url(#linear-gradient11);
      }

      .st14 {
        fill: url(#linear-gradient16);
      }

      .st15 {
        fill: url(#linear-gradient22);
      }

      .st16 {
        fill: url(#linear-gradient19);
      }

      .st17 {
        fill: url(#linear-gradient12);
      }

      .st18 {
        fill: #1f0139;
      }

      .st19 {
        fill: url(#linear-gradient7);
      }

      .st20 {
        fill: url(#linear-gradient20);
      }

      .st21 {
        fill: url(#linear-gradient4);
      }

      .st22 {
        fill: #333;
      }

      .st23 {
        fill: #efefef;
      }

      .st24 {
        fill: url(#linear-gradient14);
      }

      .st25 {
        fill: url(#linear-gradient5);
      }

      .st26 {
        fill: url(#linear-gradient3);
      }

      .st27 {
        fill: #ebebeb;
      }

      .st28 {
        fill: url(#linear-gradient15);
      }

      .st29 {
        fill: #f9f8f9;
      }

      .st30 {
        fill: #f24395;
      }

      .st31 {
        fill: url(#linear-gradient17);
      }

      .st32 {
        fill: url(#linear-gradient6);
      }

      .st33 {
        fill: #ececec;
      }

      .st34 {
        fill: #20023a;
      }

      .st35 {
        fill: #fefefe;
      }

      .st36 {
        fill: url(#linear-gradient13);
      }

      .st37 {
        fill: url(#linear-gradient);
      }

      .st38 {
        fill: #fdfefe;
      }

      .st39 {
        fill: #fdfdfd;
      }
    </style>
    <linearGradient xmlns="http://www.w3.org/2000/svg" id="linear-gradient" x1="8986.03" y1="988.94" x2="9788.3" y2="988.94" gradientUnits="userSpaceOnUse">
      <stop offset=".01" stop-color="#DD2D4A" />
      <stop offset="1" stop-color="#880D1E" />
    </linearGradient>
    <linearGradient xmlns="http://www.w3.org/2000/svg" id="linear-gradient1" x1="5979.03" y1="530.13" x2="5543.02" y2="1418" gradientTransform="translate(2384.5087 -3778.8418) rotate(45)" gradientUnits="userSpaceOnUse">
      <stop offset=".01" stop-color="#af1f8e" />
      <stop offset="1" stop-color="#7e0f91" />
    </linearGradient>
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient2" x1="5123.39" y1="-618.87" x2="4742.82" y2="41.04" gradientTransform="translate(-390.8315 1277.7103)" xlink:href="#linear-gradient1" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" id="linear-gradient3" x1="6563.73" y1="969.31" x2="7366" y2="969.31" gradientUnits="userSpaceOnUse">
      <stop offset=".01" stop-color="#3d0153" />
      <stop offset="1" stop-color="#992c70" />
    </linearGradient>
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient4" x1="6852.79" y1="975.75" x2="7349.06" y2="975.75" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient5" x1="6579.58" y1="844.75" x2="7323.09" y2="844.75" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient6" x1="6765.81" y1="1133.44" x2="6884.97" y2="1133.44" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient7" x1="8039.77" y1="1082.2" x2="8577.15" y2="1082.2" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient8" x1="7774.88" y1="924.79" x2="8378.21" y2="924.79" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient9" x1="3003.52" y1="989.68" x2="3802.67" y2="989.68" gradientTransform="matrix(1,0,0,1,0,0)" xlink:href="#linear-gradient1" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient10" x1="1934.36" y1="985.81" x2="2730.46" y2="985.81" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient11" y1="2259.52" y2="2259.52" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient12" x1="780.27" y1="988.94" x2="1730.54" y2="988.94" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient13" x1="780.27" y1="2259.52" x2="1730.54" y2="2259.52" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient14" x1="5979.03" y1="1800.71" y2="2688.59" gradientTransform="translate(3282.9503 -3406.6951) rotate(45)" xlink:href="#linear-gradient1" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient15" x1="5123.39" y1="651.71" x2="4742.82" y2="1311.63" gradientTransform="translate(-390.8315 1277.7103)" xlink:href="#linear-gradient1" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient16" y1="2239.9" y2="2239.9" xlink:href="#linear-gradient3" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient17" x1="6852.79" y1="2246.34" x2="7349.06" y2="2246.34" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient18" x1="6579.58" y1="2115.33" x2="7323.09" y2="2115.33" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient19" x1="6765.81" y1="2404.03" x2="6884.97" y2="2404.03" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient20" x1="8039.77" y1="2352.79" x2="8577.15" y2="2352.79" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient21" x1="7774.88" y1="2195.38" x2="8378.21" y2="2195.38" xlink:href="#linear-gradient" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient22" x1="3003.52" y1="2260.27" x2="3802.67" y2="2260.27" gradientTransform="matrix(1,0,0,1,0,0)" xlink:href="#linear-gradient1" />
    <linearGradient xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" id="linear-gradient23" x1="1934.36" y1="2256.4" x2="2730.46" y2="2256.4" xlink:href="#linear-gradient" />
  </defs></svg>"""
# ব্যাচ ১৪ (নূর): রিঅ্যাকশন আইকন শুধু ভেতরেরটুকু, বাইরের গোল ডিস্ক নেই;
# ভেতরের পথ তার দেওয়া আর্টেরই হুবহু। রিঅ্যাকশন না থাকলে লাইক আউটলাইন।
ICON_REACT_LOVE = """<svg class="react-ic-svg react-love" viewBox="5321.75 553.97 863.96 867.96" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg">
    <circle class="st5" cx="5753.72" cy="988.94" r="401.14" transform="translate(985.9423 4358.1469) rotate(-45)" />
    <path class="st35" d="M5679.83,819.79c29.68,12.07,52.33,31.81,68.9,63.59,139.5-195.16,366,43.07,152.99,228.47-35.4,35.13-112.05,100.81-151.72,131.34-76.6-65.46-181.66-136.69-226.64-229.45-47.31-106.46,34.81-238.07,156.47-193.94Z" />
  </g>
  </svg>"""
# ভালোবাসার ছোট ভরা লাভ — star_icon-2 শিটের Love হার্টের একই পথ,
# শুধু হার্টটুকু, গোলাপি ভরা (আউটলাইন নয়); ভালোবাসার সংখ্যার পাশে বসে।
ICON_LOVE_HEART = """<svg class="love-ic" viewBox="5321.75 553.97 863.96 867.96" aria-hidden="true"><path d="M5679.83,819.79c29.68,12.07,52.33,31.81,68.9,63.59,139.5-195.16,366,43.07,152.99,228.47-35.4,35.13-112.05,100.81-151.72,131.34-76.6-65.46-181.66-136.69-226.64-229.45-47.31-106.46,34.81-238.07,156.47-193.94Z" /></svg>"""
ICON_REACT_LIKE = """<svg class="react-ic-svg react-like" viewBox="4294 705 500 500" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg">
    <path class="st39" d="M4741.98,1103.07c.38,17.14.6,32.07-8.71,44.27-6.89,9.03-19.95,17.07-35.95,18.41-69.96,5.87-218.77-2.69-221.69-34.97-5.88-65.25-5.05-128.85-1.98-193.44,35-29.39,68.62-58.08,87.14-99.55l17.17-77.47c3.69-16.65,20.32-19.16,36.29-16.56,37.03,6.03,28.17,94.99,12.32,157.1,36.39-2.4,67.33-.04,99.33,9.49,25.97,8.64,32.75,37.68,18.11,63.14,22.29,19.59,23.52,43.86,5.63,66.38,13.52,21.22,14.2,45.5-7.67,63.21Z" />
    <path class="st38" d="M4460.44,1127.9c.03,15.3-9.13,25.87-22.44,25.61l-112.03-2.2-.82-238.7c43.43-5.58,82.43-4.24,123.96-.7,7.83.67,10.91,15.6,10.93,22.25l.4,193.74Z" />
  </g>
  </svg>"""
ICON_REACT_SAD = """<svg class="react-ic-svg react-sad" viewBox="2969.86 557.97 863.96 863.96" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg">
      <ellipse class="st6" cx="3403.09" cy="989.68" rx="399.57" ry="399.61" />
      <path class="st9" d="M3698.71,1231.54c-15.59,23.73-43.68,32.99-70.76,27.67-24.42-4.8-45.07-23.37-52.68-49.94-5.55-19.35-2.54-39.57,5.87-58.43,14.22-31.9,33.44-60.29,53.94-88.43,1.77-2.43,5.56-3.92,7.51-3.85,11.95.42,48.53,65.56,59.48,89.95,12.14,27.05,13.63,57.17-3.36,83.03Z" />
      <path class="st34" d="M3485,1193.07c-17.91-26.15-48.37-40.94-78.9-40.97-30.93-.03-61.28,14.24-79.26,40.56-7.44,10.88-17.63,16-30.93,11.35-8.66-3.03-19.82-16.22-13.53-28.42,22.7-44.04,67.83-73.49,118.36-75.04,53.64-1.65,102.76,27.84,128.06,74.05,6.37,11.63-3.23,24.62-11.41,28.53-13.6,6.5-24.7,1.14-32.38-10.07Z" />
      <path class="st34" d="M3655.24,846.63c16.4.14,23.9,13.5,22.15,26.5-1.83,13.65-12.95,20.53-27.5,20.22-48.02-1-94.61-14.08-132.42-43.3-9.16-7.08-13.45-16.71-10.52-25.79,3.71-11.49,13.84-17.6,25.76-16.04,13.36,1.75,41.1,37.72,122.53,38.4Z" />
      <path class="st34" d="M3163.42,893.57c-16.07.19-26.42-8.73-27.02-22.27-.56-12.73,9.23-24.89,23.5-24.65,42.09.71,81.32-11.76,114.9-35.55,10.27-7.28,24.91-1.18,29.73,7.22,6.22,10.84,3.59,22.5-6.6,30.6-37.86,30.07-84.69,44.05-134.51,44.65Z" />
      <g>
        <ellipse class="st18" cx="3578.38" cy="990.59" rx="82.44" ry="82.45" />
        <circle class="st1" cx="3575.81" cy="953.03" r="22.77" />
      </g>
      <g>
        <ellipse class="st18" cx="3235.87" cy="990.66" rx="82.4" ry="82.4" />
        <circle class="st29" cx="3233.26" cy="953.19" r="22.87" />
      </g>
    </g>
    </svg>"""
ICON_REACT_HAHA = """<svg class="react-ic-svg react-haha" viewBox="1901.91 561.97 859.96 847.96" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg">
      <path class="st3" d="M2477.09,1352.82c-456.59,155.87-756.85-417.39-353.86-692.7,491.75-296.51,884.39,462.87,353.86,692.7Z" />
      <path class="st12" d="M2589.27,897.06c12.42,6.78,12.94,22.91,6.91,32.69-6.82,11.07-20.11,14.47-32.63,8.6-42.89-20.09-86.96-34.4-133.8-42.79-10.28-1.84-16.3-11.4-17.04-19.96-.87-10.16,4.35-18.12,13.75-23.14l128.87-68.71c13.24-7.06,28.25-3.14,34.66,9.74,5.91,11.85,2.23,25.99-10.83,33.13l-69.73,38.1c27.46,8.84,53.66,18.05,79.83,32.35Z" />
      <path class="st0" d="M2115.52,941.05c-15.77,8.09-32.41,3.66-37.97-11.59-5.64-15.47,3.26-28.67,18.29-34.73l72.06-29.05-66.04-32.11c-13.75-6.69-22.37-17.63-17.77-32.7,3.81-12.49,19.63-21.78,33.42-14.64l133.04,68.86c9.38,4.85,12.76,14.96,10.73,24.51-1.8,8.51-8.53,15.41-18.79,17.36-44.22,8.43-86.09,23.11-126.98,44.09Z" />
      <g>
        <path class="st7" d="M2222.86,1229.45c-24.19-13.89-43.52-28.47-61.67-48.58-38.25-42.39-62.14-95.39-68.98-152.47-1.51-12.62,5.94-24.35,17.74-27.73,149.77-42.86,304.02-48.74,454.49-8.06,11.9,3.22,18.82,12.67,17.89,24.92-7.53,98.44-67.57,183.89-158.18,222.89-65.32,28.12-138.87,24.88-201.29-10.97Z" />
        <path class="st30" d="M2491.49,1174.04c-85.9,84.16-209.02,92.83-300.38,9.63,46.54-79.96,148.34-105.18,231.15-67.63,28.12,12.75,51.6,31.32,69.23,58Z" />
      </g>
    </g>
  </svg>"""
ICON_REACT_ANGRY = """<svg class="react-ic-svg react-angry" viewBox="2969.86 557.97 863.96 863.96" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg"><ellipse class="st6" cx="3403.09" cy="989.68" rx="399.57" ry="399.61" /><path class="st34" d="M3120,845 L3362,928 L3342,978 L3100,895 Z" /><path class="st34" d="M3686,845 L3444,928 L3464,978 L3706,895 Z" /><ellipse class="st18" cx="3235.87" cy="1005" rx="70" ry="70" /><ellipse class="st18" cx="3578.38" cy="1005" rx="70" ry="70" /><path class="st34" d="M3485,1225c-17.91-26.15-48.37-40.94-78.9-40.97-30.93-.03-61.28,14.24-79.26,40.56-7.44,10.88-17.63,16-30.93,11.35-8.66-3.03-19.82-16.22-13.53-28.42,22.7-44.04,67.83-73.49,118.36-75.04,53.64-1.65,102.76,27.84,128.06,74.05,6.37,11.63-3.23,24.62-11.41,28.53-13.6,6.5-24.7,1.14-32.38-10.07Z" /></g></svg>"""
ICON_REACT_LIKE_OFF = ICON_REACT_LIKE.replace('class="react-ic-svg react-like"', 'class="react-ic-svg react-like-off"')
COMMENT_SVG = """<svg viewBox="7741.64 637.97 867.96 703.97" width="20" height="20" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg">
    <path class="st19" d="M8499.05,1261l-392.06-2.71c-46.06-.32-74.18-46.54-65.74-85.63l270.82-2.62c59.01-.57,116.39-56.93,116.98-115.54l2-198.15,60.3-1.67c44.59-1.24,85.3,28.88,85.36,75.15l.44,379.95c-33.55-13.38-50.68-28.93-78.1-48.77Z" />
    <g>
      <path class="st11" d="M8298.25,1118.38l-423.03,2.78c-34.35,7.44-60.5,41.92-99.47,60.32l-.87-424.03c-.08-40.1,27.01-87.84,70.23-87.98l448.55-1.38c39.77-.12,82.78,29.49,82.99,70.77l1.56,297.03c.23,44.48-30.61,82.16-79.96,82.48Z" />
      <circle class="st27" cx="8219.96" cy="894.61" r="36.36" />
      <circle class="st33" cx="7942.33" cy="894.59" r="36.04" />
      <path class="st23" d="M8070.1,861.02c21.66-8.53,42.26,8.27,46.49,26.26,3.82,16.23-5.18,36.72-27.27,44.72-12.82,4.65-30.88-5.31-40.73-23.97-7.11-13.47-3.41-37.19,21.51-47.01Z" />
    </g>
  </g>
  </svg>"""
SHARE_SVG = """<svg class="share-ic-svg" viewBox="6533.69 653.97 863.96 631.97" width="20" height="20" aria-hidden="true"><g xmlns="http://www.w3.org/2000/svg">
    <path d="M6720.18,1293.55h-9.17c1.81-4.93,6.61-12.3,10.22-16.22.96-1.05,5.66-.64,6.04.62.31,1.02.29,3.74-.34,4.76l-6.75,10.84Z" />
    <path class="st26" d="M6738.91,1090.39l-1.39-18.55-1.17-15.39-1.42-20.49-1.04-15.53-2.43-22.46-21.75-20.99-26.9-25.61-25.61-24.35-24.42-23.06-31.98-30.75-28.75-27.74c-3.26-3.14-9.79-5.72-8.01-12.01,2.88-2.82,9.7-3.37,14.68-4.29l239.86-44.48,179.48-33.32,193.54-35.8,167.68-31.24,5.39.93c1.37.24,1.69,4.01.94,5.86l-153.38,380.67-57.65,143.58-15.46,37.39c-3.36,3.65-9.07-.05-12.06-1.98l-18.34-11.79-208.89-135.18c-4.71-3.05-7.39-3.2-11.72.56l-108.11,93.88-21.93,19.41c-1.71,1.52-4.55,3.44-6.47,2.86-1.71-.51-3.63-4.26-3.76-6.19l-1.44-22.05-1.19-16.63-1.16-12.82-1.36-19.28-1.37-20.44-1.21-16.66-1.2-16.04ZM6802.36,1167.58l64.72-56.2,17.9-17.1-16.74-10.73c-7.23-4.63-14.14-9.74-22.53-13.76l-54.81,90.79-15.4,26.56c6.15.52,8.09-2.97,11.5-5.98l15.36-13.58Z" />
    <path class="st21" d="M7134.8,1241c-1.13,2.8-7.81.74-8.78-1.15-55.86-35.8-215.34-139.18-273.22-176.71,57.57-36.17,437.47-329.95,496.27-353.99-66.25,165.32-147.54,366.15-214.26,531.85Z" />
    <path class="st25" d="M6703.71,959.32c-39.82-37.6-84.44-80.39-124.12-118.09,220.35-51.6,517.78-96.05,743.51-141.42-182.66,98.07-395.58,194.69-581.02,289-9.38,6.62-32.02-26.37-38.37-29.49Z" />
    <path class="st32" d="M6802.36,1167.58l-15.36,13.58c-3.41,3.02-12.33,10.43-21.19,15.93l25.09-36.5,54.81-90.79c8.38,4.02,15.3,9.13,22.53,13.76l16.74,10.73-17.9,17.1-64.72,56.2Z" />
  </g>
  </svg>"""

# পাঠকের পরিচয় — নাম দেওয়া পাঠক = মানুষ-আইকন (গোলাপি), বেনামে
# পাঠক = একই মানুষ-আইকন + মুখের জায়গায় প্রশ্নবোধক চিহ্ন।
# চূড়ান্ত দুটি আইকন ব্যবহারকারী এখনো বাছেননি — এই জোড়াটি অস্থায়ী,
# বাছাইয়ের পর এখানেই বদলানো যাবে।
ICON_PERSON = ('<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="8" r="4.2" fill="#DD2D4A"/><path d="M4.5 20.5 C4.5 15.5 8 13.5 12 13.5 C16 13.5 19.5 15.5 19.5 20.5 Z" fill="#DD2D4A"/></svg>')
ICON_ANON = ('<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="8" r="4.2" fill="#F26A8D"/><path d="M4.5 20.5 C4.5 15.5 8 13.5 12 13.5 C16 13.5 19.5 15.5 19.5 20.5 Z" fill="#F26A8D"/><text x="12" y="11" text-anchor="middle" font-size="8" font-weight="700" fill="#fff">?</text></svg>')

# গল্পের তালিকা আর ড্যাশবোর্ডের নেভে নেই — পাঠকের তালিকা এখন গেটওয়েতে
# (গেটওয়ের নিচের পিলে "গল্পের তালিকা")। গল্প পরিচালনা (সম্পাদনা/মোছা/
# নতুন গল্প) /manage/stories-এ থাকে — NAV_BOOK আইকনের সংজ্ঞা রেখে দেওয়া
# হয়েছে, ব্যবস্থাপনার পাতায় ভবিষ্যতে লাগতে পারে।
def _simple_nav_icon(paths):
    return ('<svg viewBox="0 0 24 24" width="21" height="21" fill="none" '
            'stroke="currentColor" stroke-width="2" stroke-linecap="round" '
            'stroke-linejoin="round" aria-hidden="true">' + paths + '</svg>')


NAV_COIN = _simple_nav_icon(
    '<circle cx="12" cy="12" r="9"/><path d="M12 7v10M15 9.2c-.7-1-4.6-1.2-4.6.8'
    ' 0 2.7 5.2 1.3 5.2 3.4 0 2.1-4.2 1.9-5 .7"/>')
NAV_CHECK = _simple_nav_icon(
    '<circle cx="12" cy="12" r="9"/><path d="m8.5 12.5 2.5 2.5 5-5.5"/>')
NAV_MORE = _simple_nav_icon(
    '<circle cx="5" cy="12" r="1.6" fill="currentColor"/><circle cx="12" cy="12" '
    'r="1.6" fill="currentColor"/><circle cx="19" cy="12" r="1.6" fill="currentColor"/>')
# চিঠি আইকন — ইউজারের দেওয়া messaging.svg (দুটো বুদবুদ) হুবহু আকৃতি,
# বদলানো/নতুন করে আঁকা নয়; রং শুধু প্যালেটে (সামনে গাঢ়, পেছনে হালকা)।
LETTER_ICON = ('<svg viewBox="0 0 24 24" width="21" height="21" fill="currentColor" aria-hidden="true">'
    '<path d="M15.2 2.4c.75.04 1.4.7 1.5 1.44l.01 5.98c-.12.91-.71 1.5-1.62 1.62l-7.9.02c-.19-.02-.34.03-.46.13l-3.32 4.41c-.41.41-1.01.31-1.14-.26V3.94c.01-.77.7-1.51 1.48-1.54z"/>'
    '<path opacity=".55" d="M21.6 8.2l-.01 11.85c-.03.83-.79 1.59-1.64 1.51H8.85c-.91.07-1.56-.7-1.72-1.54l-.01-5.86c.13-.89.68-1.46 1.56-1.65l7.96-.01c.19.02.35-.03.48-.14l3.39-4.48c.37-.33.98-.2 1.06.31z"/></svg>')
NAV_LETTER = LETTER_ICON
NAV_PEOPLE = _simple_nav_icon(
    '<circle cx="9" cy="8" r="3.5"/><path d="M3 20c.8-3.2 3.2-5 6-5s5.2 1.8 6 5"/>'
    '<path d="M16 5.2a3.5 3.5 0 0 1 0 5.9M18.5 15.4c1.5.8 2.4 2.3 2.8 4.6"/>')

NAV = [
    ("/", "হোম", "হোম", NAV_HOME),
    ("/write", "লেখার স্টুডিও", "লেখা", NAV_EDIT),
    ("/ads", "বিজ্ঞাপন", "বিজ্ঞাপন", NAV_ADS),
]

# রোল অনুযায়ী মেনু (নতুন থিম ২০২৬-১২-২৩) — মোবাইলে নিচে,
# কম্পিউটারে বামে সরু। হোমের অংশগুলো ?section= দিয়ে খোলে,
# পুরনো ঠিকানা সবই আগের মতো চলে।
NAV_ADMIN = [
    ("/", "হোম", "হোম", NAV_HOME),
    ("/?section=approve", "অনুমোদন", "অনুমোদন", NAV_CHECK),
    ("/writers", "লেখক", "লেখক", NAV_PEOPLE),
    ("/?section=earn", "হিসাব", "হিসাব", NAV_COIN),
    ("#more", "আরও", "আরও", NAV_MORE),
]
NAV_WRITER = [
    ("/", "হোম", "হোম", NAV_HOME),
    ("/?section=stories", "আমার গল্প", "আমার গল্প", NAV_BOOK),
    ("/write", "লেখার স্টুডিও", "লেখার স্টুডিও", NAV_EDIT),
    ("/?section=earn", "হিসাব", "হিসাব", NAV_COIN),
    ("#profile", "প্রোফাইল", "প্রোফাইল", "PROFILE_AVATAR"),
]


def _current_photo():
    """আসল প্রোফাইল ছবি — সেশনে না থাকলে (পুরনো সেশন) ডেটা থেকে নাও,
    যাতে ছবি থাকতে অক্ষরের অ্যাভাটার না দেখায়।"""
    photo = (session.get("writer_photo") or "").strip()
    if photo:
        return photo
    u = session_user()
    if not u:
        return ""
    try:
        data = load_data()
        if u["role"] == "admin":
            photo = ((data.get("settings", {}) or {}).get("admin_photo") or "").strip()
        else:
            for w in data.get("users", []):
                if str(w.get("id")) == str(u["id"]):
                    photo = (w.get("photo") or "").strip()
                    break
    except Exception:
        photo = ""
    if photo:
        session["writer_photo"] = photo
    return photo


def _nav_avatar_html():
    """নেভের প্রোফাইল ছবি — লেখকের ছবি থাকলে ছবি, না থাকলে নামের প্রথম অক্ষর।"""
    u = session_user() or {}
    photo = _current_photo()
    name = (u.get("name") or "অ্যাডমিন").strip() or "অ্যাডমিন"
    if photo:
        return (f'<img class="nav-avatar" src="{escape(photo)}" alt="" '
                f'onerror="this.style.display=\'none\';'
                f'this.nextElementSibling.style.display=\'inline-flex\'">'
                f'<span class="nav-avatar-initial" style="display:none">{escape(name[:1])}</span>')
    return f'<span class="nav-avatar-initial">{escape(name[:1])}</span>'


AVATAR_COLORS = ["#DD2D4A", "#c49a3c", "#F26A8D", "#7a5c8a", "#b0703c", "#5f7a54", "#4a6b8a"]


def avatar(name):
    name = (name or "পাঠক").strip() or "পাঠক"
    color = AVATAR_COLORS[sum(name.encode("utf-8")) % len(AVATAR_COLORS)]
    return (f'<span class="avatar" style="background:{color}">'
            f'{escape(name[:1])}</span>')


# কমেন্ট পাতার অবতার — শুধু সাইটের নিজের প্যালেটের রং (রোজ #DD2D4A,
# রোজ-সফট #F26A8D, সোনালি #c49a3c)। avatar()-এর বাকি রং (বেগুনি/সবুজ/
# নীল/বাদামি) এই পাতায় ব্যবহৃত হয় না — রঙের নিয়ম: সাইটের রং স্থির,
# বাইরে থেকে আসা কোনো রং নেওয়া যাবে না।
CM_AVATAR_COLORS = ["#DD2D4A", "#F26A8D", "#c49a3c"]


def avatar_cm(name):
    name = (name or "পাঠক").strip() or "পাঠক"
    color = CM_AVATAR_COLORS[sum(name.encode("utf-8")) % len(CM_AVATAR_COLORS)]
    return (f'<span class="avatar" style="background:{color}">'
            f'{escape(name[:1])}</span>')


def commenter_avatar(name, role="", photo=""):
    """কমেন্ট/রিপ্লাইয়ের পাশের অবতার — লেখক/অ্যাডমিনের ছবি বা
    অক্ষর; নাম দেওয়া পাঠকের গোলাপি মানুষ-আইকন; বেনামে পাঠকের
    মানুষ+? আইকন।"""
    name = (name or "").strip()
    if role in ("writer", "admin"):
        if photo:
            return (f'<span class="avatar avatar-photo"><img src="{escape(photo)}" alt="" '
                    f'onerror="this.style.display=\'none\';'
                    f'this.nextElementSibling.style.display=\'inline-flex\'">'
                    f'<span class="avatar-initial" style="display:none">{escape((name or "লেখক")[:1])}</span></span>')
        return avatar_cm(name or "লেখক")
    if name:
        return f'<span class="avatar avatar-ic">{ICON_PERSON}</span>'
    return f'<span class="avatar avatar-ic">{ICON_ANON}</span>'


def _comment_photo(c, s, data):
    """কমেন্ট/রিপ্লাইয়ের লেখক/অ্যাডমিনের ছবি — কমেন্টকারীর নাম
    দিয়ে লেখকদের তালিকা থেকে খোঁজা হয়; পাঠকের ছবি নেই। জমা role
    নামের সঙ্গে না মিললে ছবিও মেলে না (ব্যাজের মতোই যাচাই)।"""
    role = _validated_comment_role(c, s)
    if not role:
        return ""
    name = (c.get("name", "") or "").strip()
    if role == "writer" and _author_names_match(name, s.get("author", "")):
        return s.get("author_photo", "") or ""
    for u in data.get("users", []):
        if role == "admin" and u.get("role") == "admin":
            return (u.get("photo") or "").strip()
        if role == "writer" and _norm_name(u.get("name", "")) == _norm_name(name):
            return (u.get("photo") or "").strip()
    return ""


# কভার আর্ট — বইয়ের মলাটের মতো গ্রেডিয়েন্ট + বড় অক্ষর। ধরন অনুযায়ী রং বদলায়।
COVER_VARIANTS = ["", "cv-1", "cv-2", "cv-3"]


def cover_variant(story):
    key = (story.get("genre", "") + str(story.get("id", 0))).encode("utf-8")
    return COVER_VARIANTS[sum(key) % len(COVER_VARIANTS)]


def cover_initial(story):
    title = (story.get("title") or "শ").strip()
    return title[:1] or "শ"


def story_cover(story):
    return (story.get("cover") or "").strip()


def cloudinary_thumb(url, width):
    """Cloudinary ছবির ছোট কপি — /image/upload/ এর পরে f_auto,q_auto,w_<width>
    বসিয়ে দেয়। Cloudinary নয় এমন লিংক, আর আগেই ছোট করা লিংক, যেমন
    আছে তেমনই থাকে — তাই ভুল লিংকে ছবি ভাঙে না।"""
    u = (url or "").strip()
    if not u or "res.cloudinary.com" not in u:
        return u
    marker = "/image/upload/"
    i = u.find(marker)
    if i < 0:
        return u
    rest = u[i + len(marker):]
    if not (rest.startswith("v") and rest[1:].split("/", 1)[0].isdigit()):
        return u  # আগেই ট্রান্সফর্ম আছে
    return u[:i + len(marker)] + "f_auto,q_auto,w_%d/" % width + rest


def cover_thumb(story):
    cv = story_cover(story)
    if cv:
        return f'<img class="cover-img-thumb" src="{escape(cloudinary_thumb(cv, 200))}" alt="">'
    return (f'<span class="cover cover-thumb {cover_variant(story)}">'
            f'<span>{escape(cover_initial(story))}</span></span>')


def bn_num(n):
    return str(n).translate(str.maketrans("0123456789", "০১২৩৪৫৬৭৮৯"))


def _episode_count_meta(s, sep=" · "):
    """শিরোনামেই পর্ব নম্বর থাকলে (রক্তজবা রাজনীতি — পর্ব ১০) মেটায় আবার
    অধ্যায়-সংখ্যা (প্রতিটা গল্পে ১) দেখালে সব সারিতে ‘পর্ব ১’ লাগে —
    তখন বাদ। শিরোনামে পর্ব না থাকলে আসল পর্ব সংখ্যা।"""
    import re as _re
    if _re.search(r"পর্ব\s*[০-৯0-9]", s.get("title") or ""):
        return ""
    return f"পর্ব {bn_num(len(s.get('chapters', []) or []))}{sep}"


def _episode_label_title(story_title, chapter_title):
    """গল্প+পর্বের যুক্ত শিরোনামে ‘পর্ব’ দুবার নয়: গল্পের শিরোনামেই
    ‘— পর্ব ১০’ থাকলে আর পর্বের নাম ‘পর্ব ১১’ হলে ফল
    ‘রক্তজবা রাজনীতি — পর্ব ১১’ (আগের পর্ব-নম্বর বাদ)। পর্বের নাম
    গল্পের শিরোনামে আগেই থাকলে শিরোনামই থাকে।"""
    import re as _re
    story = (story_title or "").strip()
    chapter = (chapter_title or "").strip()
    if not chapter:
        return story
    if not story or chapter in story:
        return story or chapter
    if _re.search(r"পর্ব\s*[০-৯0-9]", chapter):
        base = _re.sub(r"\s*[—–-]\s*পর্ব\s*[০-৯0-9]+\s*$", "", story)
        if base == story:
            base = _re.sub(r"\s+পর্ব\s*[০-৯0-9]+\s*$", "", story)
        if base and base != story:
            return f"{base} — {chapter}"
    return f"{story} — {chapter}"


def _profile_dropdown_html():
    """প্রোফাইল ড্রপডাউন — ওপর থেকে নামে; ছবি + নাম + জিমেইল, আর
    তার নিচেই WhatsApp-এর মতো ছবি বাছাই/ক্রপ লাইব্রেরির অপশন।
    আলাদা কোনো প্রোফাইল পেজ নেই — এটাই প্রোফাইল।"""
    u = session_user()
    if not u:
        return ""
    if u["role"] == "admin":
        _sn = (session.get("writer_name") or "").strip()
        name = _sn if _sn and _sn != "অ্যাডমিন" else "অ্যাডমিন"
        email, role_lbl = admin_email(), "অ্যাডমিন"
    else:
        name = session.get("writer_name") or ""
        email, role_lbl = session.get("user_email") or "", "লেখক"
    photo = _current_photo()
    # ছবির পাঁচটা অপশনই সবসময় থাকে (মেশানো হয় না); ছবি না থাকলে
    # "ছবি দেখুন" শুধু নিষ্ক্রিয় থাকে।
    view_row = ('<button type="button" class="pd-opt" data-pd="view"'
                + ("" if photo else " disabled") + '>'
                '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M1 12s4-8 11-8 11 8 11 8-4 8-11 8-11-8-11-8z"/><circle cx="12" cy="12" r="3"/></svg>ছবি দেখুন</button>')
    role_html = (f'<span class="pd-role">{role_lbl}</span>'
                 if role_lbl and role_lbl != name else "")
    settings_row = backup_row = ""
    if u["role"] == "admin":
        settings_row = (
            '<a class="pd-opt" href="/admin/settings">'
            '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" aria-hidden="true"><circle cx="12" cy="12" r="3"/><path d="M19 12a7 7 0 0 0-.1-1.2l2-1.6-2-3.4-2.4 1a7 7 0 0 0-2-1.2L14 3h-4l-.5 2.6a7 7 0 0 0-2 1.2l-2.4-1-2 3.4 2 1.6A7 7 0 0 0 5 12c0 .4 0 .8.1 1.2l-2 1.6 2 3.4 2.4-1a7 7 0 0 0 2 1.2L10 21h4l.5-2.6a7 7 0 0 0 2-1.2l2.4 1 2-3.4-2-1.6c.1-.4.1-.8.1-1.2z"/></svg>'
            'সেটিংস</a>')
        backup_row = (
            '<button type="button" class="pd-opt" id="backupBtn">'
            '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M21 12a9 9 0 1 1-2.6-6.4"/><path d="M21 3v6h-6"/></svg>'
            'ব্যাকআপ নিন</button>')
    return f"""
<div class="profile-drop" id="profileDrop" hidden>
  <form method="post" action="/profile" enctype="multipart/form-data">
    <button type="button" class="pd-x" id="profileDropClose" aria-label="বন্ধ করুন">×</button>
    <div class="pd-head">{_photo_field_html(photo, name)}
      <span class="pd-id"><b>{escape(name)}</b>{role_html}</span>
    </div>
    <button type="button" class="pd-change" id="pdChangeBtn" aria-expanded="false" aria-controls="pdPhotoOpts">ছবি বদলান</button>
    <div class="pd-opts pd-photo-opts" id="pdPhotoOpts" hidden>
      {view_row}
      <button type="button" class="pd-opt" data-pd="gallery" title="আগের ছবির লাইব্রেরি থেকে বাছুন" aria-label="ছবি বেছে নিন — আগের ছবির লাইব্রেরি থেকে"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><path d="M21 15l-5-5L5 21"/></svg>ছবি বেছে নিন</button>
      <button type="button" class="pd-opt" data-pd="browse" title="ফোন বা কম্পিউটারের ফাইল থেকে বাছুন" aria-label="ব্রাউজার থেকে বাছুন — ফাইল থেকে"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"/></svg>ব্রাউজার থেকে বাছুন</button>
      <button type="button" class="pd-opt" data-pd="camera"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M23 19a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4l2-3h6l2 3h4a2 2 0 0 1 2 2z"/><circle cx="12" cy="13" r="4"/></svg>ছবি তুলুন</button>
      <button type="button" class="pd-opt danger" data-pd="remove"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 6h18M8 6V4a1 1 0 0 1 1-1h6a1 1 0 0 1 1 1v2m3 0v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6"/></svg>সরান</button>
    </div>
  </form>
  <div class="pd-opts pd-rows">
    <button type="button" class="pd-opt theme-toggle-row" data-theme-toggle><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M2 12h2M20 12h2M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4"/></svg>থিম বদলান</button>
    {settings_row}
    {backup_row}
    <a class="pd-opt danger" href="/logout"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h4"/><path d="m16 17 5-5-5-5M21 12H9"/></svg>লগআউট</a>
  </div>
  <span class="adm-backup-ok" id="backupOk" hidden>ব্যাকআপ হয়েছে</span>
</div>
"""


PROFILE_DROP_JS = """
(function () {
  var drop = document.getElementById('profileDrop');
  var more = document.getElementById('moreSheet');
  var moreBtn = document.getElementById('moreBtn');
  function closeProfile() {
    if (drop) drop.hidden = true;
    document.querySelectorAll('[data-profile-open]').forEach(function (b) {
      b.setAttribute('aria-expanded', 'false'); });
  }
  function openProfile() {
    if (!drop) return;
    if (more) more.hidden = true;
    drop.hidden = false;
    document.querySelectorAll('[data-profile-open]').forEach(function (b) {
      b.setAttribute('aria-expanded', 'true'); });
  }
  document.querySelectorAll('[data-profile-open]').forEach(function (btn) {
    btn.addEventListener('click', function (e) {
      e.stopPropagation();
      if (drop && drop.hidden) openProfile(); else closeProfile();
    });
  });
  var x = document.getElementById('profileDropClose');
  if (x) x.addEventListener('click', closeProfile);
  var chg = document.getElementById('pdChangeBtn');
  var popts = document.getElementById('pdPhotoOpts');
  if (chg && popts) chg.addEventListener('click', function () {
    popts.hidden = !popts.hidden;
    chg.setAttribute('aria-expanded', popts.hidden ? 'false' : 'true');
    chg.classList.toggle('open', !popts.hidden);
  });
  if (moreBtn && more) {
    moreBtn.addEventListener('click', function (e) {
      e.stopPropagation();
      more.hidden = !more.hidden;
      moreBtn.setAttribute('aria-expanded', more.hidden ? 'false' : 'true');
    });
  }
  document.addEventListener('click', function (e) {
    if (drop && !drop.hidden && !drop.contains(e.target)
        && !e.target.closest('[data-profile-open]')) closeProfile();
    if (more && !more.hidden && !more.contains(e.target)
        && e.target !== moreBtn && !moreBtn.contains(e.target)) more.hidden = true;
  });
  document.addEventListener('keydown', function (e) {
    if (e.key === 'Escape') { closeProfile(); if (more) more.hidden = true; }
  });
  if (drop) drop.querySelectorAll('[data-pd]').forEach(function (b) {
    b.addEventListener('click', function () {
      var cropper = drop.querySelector('.cropper');
      var act = b.getAttribute('data-pd');
      if (!cropper || !window.__cropLib) return;
      if (act === 'view') window.__cropLib.view(cropper);
      else if (act === 'remove') window.__cropLib.remove(cropper);
      else window.__cropLib.pick(cropper, act);
    });
  });
  // ব্যাকআপ (অ্যাডমিন, প্রোফাইলে) — চাপলেই হয়, সফল বার্তা আগে লুকানো।
  var bb = document.getElementById('backupBtn');
  if (bb) bb.addEventListener('click', function () {
    var ok = document.getElementById('backupOk');
    bb.disabled = true;
    function showDone(done) {
      if (ok) { ok.hidden = false;
        ok.textContent = done ? 'ব্যাকআপ হয়েছে' : 'হয়নি, আবার চেষ্টা করো'; }
      bb.disabled = false;
    }
    function tryOnce(retry) {
      fetch('/admin/backup-now', {method: 'POST', credentials: 'same-origin'})
        .then(function (r) { return r.json(); })
        .then(function (d) {
          if (d && d.ok) showDone(true);
          else if (retry) setTimeout(function () { tryOnce(false); }, 1200);
          else showDone(false);
        }).catch(function () {
          if (retry) setTimeout(function () { tryOnce(false); }, 1200);
          else showDone(false);
        });
    }
    tryOnce(true);
  });
  // TrxID চাপলেই কপি (ভালোবাসার বিবরণে)।
  document.querySelectorAll('[data-copy]').forEach(function (b) {
    b.addEventListener('click', function () {
      var v = b.getAttribute('data-copy') || '';
      function done() { b.textContent = 'কপি হয়েছে'; }
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(v).then(done).catch(function () {});
      }
    });
  });
})();
"""


# ফিরে যাওয়ার তীর — ব্যবহারকারীর back_arrow.svg, হুবহু (গ্রেডিয়েন্ট
# #DD2D4A→#880D1E)। প্রতিটি পাতার ওপরে এই একটাই বোতাম; চাপলে আগের
# ঘরে ফেরে (history.back), ইতিহাস না থাকলে দেওয়া ঠিকানায় যায়।
BACK_ARROW_SVG = (
    '<svg viewBox="165 970 870 610" aria-hidden="true"><defs>'
    '<linearGradient id="backGrad" x1="171.4" y1="1275.87" x2="1026.23" y2="1275.87" '
    'gradientUnits="userSpaceOnUse"><stop offset=".01" stop-color="#DD2D4A"/>'
    '<stop offset="1" stop-color="#880D1E"/></linearGradient></defs>'
    '<path fill="url(#backGrad)" d="M402.69,1338.92l152.31,154.41c15.67,15.88,13.82,60.74,1.35,77.33-13.29,17.67,66.49,31.02-83.43,14.61l-245.59-237.94c-20.27-19.64-78.45-66.26-46.59-97.54l276.11-271.06c24.76-24.31,64.99-25.27,88.64-7.7,25.53,18.97,29.35,67.58,7.66,89.69l-147.76,150.66,557.98,1.34c28.97.07,60.14,28.81,62.6,52.72,3.33,32.42-25.29,72.43-61.26,72.49l-562.02.98Z"/></svg>'
)


def _back_button(back, has_sidebar=False):
    """ফিরে যাওয়ার বোতাম — back = (ঠিকানা, নাম)। চাপলে আগের ঘরে
    ফেরে; ইতিহাস না থাকলে ঠিকানায় যায়। হোমে বোতাম লাগে না।"""
    if not back:
        return ""
    url, label = back
    _cls = "page-back page-back-home" if (has_sidebar and label == "হোম") else "page-back"
    # বাইরের ঠিকানা (পাঠকের সাইট) হলে সরাসরি সেখানেই ফেরে —
    # history.back নয়, নইলে ড্যাশবোর্ডের ভেতরেই ঘুরতে থাকে।
    if url.startswith("http"):
        _onclick = f"location.href = '{escape(url)}';"
    else:
        _onclick = (f"if (history.length > 1) {{ history.back(); }} "
                    f"else {{ location.href = '{escape(url)}'; }}")
    return (f'<div class="{_cls}"><button type="button" class="back-btn" '
            f'onclick="{_onclick}">'
            f'{BACK_ARROW_SVG}{escape(label)}</button></div>')


def _section_arg():
    """হোমের কোন অংশ খোলা — ?section= থেকে (মেনু/অপেক্ষার সারি)।"""
    try:
        return (request.args.get("section") or "").strip()
    except Exception:
        return ""


LOVE_CSS = '/* ভালোবাসা গেজ লোডিং — জাকিয়ার ছবির হুবহু উপরের অংশ, নিচের পিন নেই */\n.love-loading{text-align:center;margin:24px auto}\n.love-gauge{position:relative;width:190px;max-width:62vw;aspect-ratio:329/216;margin:0 auto}\n.love-gauge img{position:absolute;inset:0;width:100%;height:100%;display:block}\n.love-gauge .gauge-needle-img{transform-origin:49.8% 81.5%;animation:gauge-sweep 1.5s ease-in-out infinite alternate}\n@keyframes gauge-sweep{from{transform:rotate(0deg)}to{transform:rotate(148deg)}}\nhtml[data-theme="dark"] .love-gauge .gauge-needle-img{filter:drop-shadow(0 0 1.5px rgba(255,255,255,.85))}\n.love-loading-label{color:var(--muted,#8a6a72);font-size:.9rem;margin-top:2px}\n@media (prefers-reduced-motion:reduce){.love-gauge .gauge-needle-img{animation:none}}\n\n#loveLoading{position:fixed;inset:0;z-index:9999;display:none;align-items:center;justify-content:center;background:rgba(255,247,249,.72);backdrop-filter:blur(3px)}\n#loveLoading.on{display:flex}\nhtml[data-theme="dark"] #loveLoading{background:rgba(10,10,12,.72)}\n'
LOVE_OVERLAY = '<div id="loveLoading" aria-hidden="true"><div class="love-loading" role="status" aria-label="লোড হচ্ছে"><div class="love-gauge" aria-hidden="true"><img alt="" src="data:image/png;base64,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"><img class="gauge-needle-img" alt="" src="data:image/png;base64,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"></div><div class="love-loading-label">লোড হচ্ছে…</div></div></div>'
LOVE_JS = "(function(){var ov=document.getElementById('loveLoading');if(!ov)return;\nfunction show(){ov.classList.add('on');ov.setAttribute('aria-hidden','false');}\nfunction hide(){ov.classList.remove('on');ov.setAttribute('aria-hidden','true');}\nwindow.__loveLoading={show:show,hide:hide};\nwindow.addEventListener('pageshow',hide);\ndocument.addEventListener('click',function(e){var a=e.target.closest&&e.target.closest('a[href]');if(!a)return;\n var h=a.getAttribute('href');if(!h||h.charAt(0)==='#'||a.target==='_blank'||a.hasAttribute('download'))return;\n try{var u=new URL(a.href,location.href);if(u.origin!==location.origin)return;\n if(u.pathname===location.pathname&&u.search===location.search)return;}catch(_){return;}\n show();},true);\ndocument.addEventListener('submit',function(e){setTimeout(function(){if(!e.defaultPrevented)show();},0);});\nif(window.fetch){var of=window.fetch;window.fetch=function(){show();\n return of.apply(this,arguments).then(function(r){hide();return r;},function(err){hide();throw err;});};}\n})();\n"


def page(title, active, body, bare=False, wide=False, back=None, hide_nav=False):
    # রোল অনুযায়ী মেনু — লগইন ছাড়া মেনু থাকে না (লগইন পাতা)।
    # স্টুডিওতে নিচের মেনু থাকে না (hide_nav)।
    if is_admin():
        nav_items = NAV_ADMIN
    elif session_user():
        nav_items = NAV_WRITER
    else:
        nav_items = []
    section = _section_arg()
    # কোন মেনু-আইটেম সক্রিয়: হোমের অংশ হলে সেই অংশের আইটেম,
    # গল্প/বিজ্ঞাপন পাতায় "আরও", লেখকের পাতায় "লেখক"।
    active_href = active
    if active == "/" and section:
        active_href = "/?section=" + section
        if section in ("love", "withdraw"):
            active_href = "/?section=earn"
        if section in ("letters", "stories") and is_admin():
            active_href = "#more"
        if section == "notices":
            active_href = "/"
    elif active in ("/ads", "/manage/stories") and is_admin():
        active_href = "#more"
    nav_parts = []
    for href, label, short, icon in nav_items:
        cls = "active" if href == active_href else ""
        if href == "#profile":
            nav_parts.append(
                '<button type="button" class="nav-profile-btn nav-profile-item ' + cls + '" '
                'data-profile-open aria-haspopup="true" aria-expanded="false">'
                + _nav_avatar_html()
                + f'<span class="lbl-long">{label}</span></button>')
        elif href == "#more":
            nav_parts.append(
                '<button type="button" class="nav-profile-btn nav-more-btn ' + cls + '" '
                'id="moreBtn" aria-haspopup="true" aria-expanded="false">'
                + icon + f'<span class="lbl-long">{label}</span></button>')
        else:
            nav_parts.append(
                f'<a href="{href}" class="{cls}">{icon}'
                f'<span class="lbl-long">{label}</span></a>')
# কম্পিউটারে বাম মেনুতে পুরো তালিকা একসঙ্গে, "আরও" নেই; মোবাইলে
    # এই বাড়তি আইটেমগুলো লুকানো, "আরও" শিটেই থাকে।
    if is_admin():
        _desk = [("/write", "লেখার স্টুডিও", NAV_EDIT),
                 ("/manage/stories", "গল্প", NAV_BOOK),
                 ("/ads", "বিজ্ঞাপন", NAV_ADS),
                 ("/?section=letters", "চিঠি", NAV_LETTER)]
    elif session_user():
        _desk = [("/?section=letters", "চিঠি", NAV_LETTER)]
    else:
        _desk = []
    _desk_parts = []
    for _href, _label, _icon in _desk:
        _cls = "active" if _href in (active, active_href) else ""
        _desk_parts.append(
            f'<a href="{_href}" class="nav-desktop-only {_cls}">{_icon}'
            f'<span class="lbl-long">{_label}</span></a>')
    if is_admin():
        _desk_parts.append(
            '<button type="button" class="nav-profile-btn nav-profile-item nav-desktop-only" '
            'data-profile-open aria-haspopup="true" aria-expanded="false">'
            + _nav_avatar_html() + '<span class="lbl-long">প্রোফাইল</span></button>')
    # বাড়তি আইটেম "আরও"/প্রোফাইলের আগে বসে — ক্রম ঠিক থাকে।
    nav = "".join(nav_parts[:-1] + _desk_parts + nav_parts[-1:]) if nav_parts else ""
    msgs = get_flashed_messages()
    toast_html = ""
    if msgs:
        inner = "".join('<div class="toast">' + str(escape(m)) + "</div>" for m in msgs)
        toast_html = '<div class="toasts">' + inner + "</div><script>" + TOAST_JS + "</script>"
    u = session_user()
    # পাতলা হেডার: বামে শব্দের শহর, ডানে থিম + প্রোফাইল ছবি।
    # লগআউট/ছবি বদলানো/ব্যাকআপ প্রোফাইলের ভেতরে।
    if bare:
        header_html = ('<header class="site-head"><h1>শব্দের শহর</h1></header>')
    else:
        profile_btn = ""
        if u:
            profile_btn = (
                '<button type="button" class="head-profile-btn" id="profileBtn" '
                'data-profile-open aria-label="প্রোফাইল" aria-haspopup="true" '
                'aria-expanded="false">' + _nav_avatar_html() + '</button>')
        header_html = (
            '<header class="site-head"><h1><a href="/">শব্দের শহর</a></h1>'
            '<span class="head-actions">'
            '<button type="button" class="theme-toggle" aria-label="থিম বদলান" '
            'title="থিম বদলান">' + THEME_ICON + '</button>'
            + profile_btn + '</span></header>')
    # আরও শিট (অ্যাডমিন): গল্প, বিজ্ঞাপন, চিঠি, প্রোফাইল।
    more_html = ""
    if is_admin() and not bare and not hide_nav:
        more_html = (
            '<div class="more-sheet" id="moreSheet" hidden>'
            f'<a class="more-item" href="/manage/stories">{NAV_BOOK}গল্প</a>'
            f'<a class="more-item" href="/ads">{NAV_ADS}বিজ্ঞাপন</a>'
            f'<a class="more-item" href="/?section=letters">{NAV_LETTER}চিঠি</a>'
            '<button type="button" class="more-item" data-profile-open>'
            + _nav_avatar_html() + 'প্রোফাইল</button></div>')
    nav_html = (f'<nav class="main-nav" aria-label="মূল মেনু">{NAV_DEFS}{nav}</nav>'
                if (nav_items and not bare and not hide_nav) else "")
    wide_cls = ' class="wide"' if wide else ""
    return f"""<!DOCTYPE html>
<html lang="bn">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} — শব্দের শহর</title>
<link href="https://fonts.googleapis.com/css2?family=Noto+Serif+Bengali:wght@400;600;700&display=swap" rel="stylesheet">
<style>{CSS}</style><style>{LOVE_CSS}</style>
</head>
<body>
{ICON_DEFS_SVG}
{toast_html}
{LOVE_OVERLAY}
{header_html}
<main{wide_cls}>{_back_button(back, bool(nav_items and not bare and not hide_nav))}{body}</main>
{nav_html}
{more_html}
{_profile_dropdown_html() if not bare else ""}
{CROP_OVERLAYS}
<script>{PROFILE_DROP_JS}</script>
<script>{DD_JS}</script>
<script>{CROP_JS}</script>
<script>{REACT_JS}</script>
<script>{PW_EYE_JS}</script>
{'<script>document.documentElement.removeAttribute("data-theme");</script>' if bare else f'<script>{THEME_JS}</script>'}
<script>{LOVE_JS}</script>
</body>
</html>"""


# পাসওয়ার্ড চোখ — প্রতিটি পাসওয়ার্ড ঘরের পাশে চোখ বোতাম; চাপলে লেখা
# পাসওয়ার্ড দেখা যায়, আবার চাপলে লুকিয়ে যায়। সব পাসওয়ার্ড ঘরে আপনাআপনি বসে।
PW_EYE_JS = """
(function() {
  function addEye(inp) {
    if (inp.parentElement && inp.parentElement.classList.contains('pw-wrap')) return;
    var wrap = document.createElement('span');
    wrap.className = 'pw-wrap';
    inp.parentNode.insertBefore(wrap, inp);
    wrap.appendChild(inp);
    var btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'pw-eye';
    btn.setAttribute('aria-label', 'পাসওয়ার্ড দেখুন');
    btn.innerHTML = '<svg class="eye-on" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M2 12s3.5-7 10-7 10 7 10 7-3.5 7-10 7-10-7-10-7z"/><circle cx="12" cy="12" r="3"/></svg><svg class="eye-off" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M17.94 17.94A10.07 10.07 0 0 1 12 20c-6.5 0-10-8-10-8a18.45 18.45 0 0 1 5.06-6.06M9.9 4.24A9.12 9.12 0 0 1 12 4c6.5 0 10 8 10 8a18.5 18.5 0 0 1-2.16 3.19M14.12 14.12a3 3 0 1 1-4.24-4.24"/><line x1="1" y1="1" x2="23" y2="23"/></svg>';
    btn.addEventListener('click', function() {
      var show = inp.type === 'password';
      inp.type = show ? 'text' : 'password';
      btn.classList.toggle('showing', show);
      btn.setAttribute('aria-label', show ? 'পাসওয়ার্ড লুকান' : 'পাসওয়ার্ড দেখুন');
    });
    wrap.appendChild(btn);
  }
  function init() {
    document.querySelectorAll('input[type=password]').forEach(addEye);
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
"""

# টোস্ট ফিডব্যাক — কাজ শেষ হলে নরম বার্তা দেখিয়ে নিজে মিলিয়ে যায়।
TOAST_JS = """
setTimeout(function() {
  var ts = document.querySelectorAll('.toast');
  ts.forEach(function(t) { t.style.opacity = '0'; t.style.transform = 'translateY(8px)'; });
  setTimeout(function() {
    ts.forEach(function(t) { t.remove(); });
  }, 400);
}, 2800);
"""

# কাস্টম ড্রপডাউন — সব <select>-কে গোলাপি/পার্পেল নিজের মেনুতে বদলায়।
# আসল select লুকিয়ে থাকে কিন্তু ফর্মে তার মানই জমা হয়, তাই পুরনো
# change-লিসেনার (বিজ্ঞাপন আইকন প্রিভিউ ইত্যাদি) আগের মতোই চলে।
DD_JS = """
(function () {
  function closeAll(except) {
    document.querySelectorAll('.dd.open').forEach(function (d) {
      if (d !== except) d.classList.remove('open');
    });
  }
  document.querySelectorAll('select').forEach(function (sel) {
    var wrap = document.createElement('div');
    wrap.className = 'dd';
    sel.parentNode.insertBefore(wrap, sel);
    wrap.appendChild(sel);
    var btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'dd-btn';
    btn.innerHTML = '<span class="dd-label"></span><span class="dd-chev"><svg width="12" height="8" viewBox="0 0 12 8" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M1 1l5 5 5-5"/></svg></span>';
    var list = document.createElement('div');
    list.className = 'dd-list';
    Array.prototype.forEach.call(sel.options, function (opt) {
      var row = document.createElement('div');
      row.className = 'dd-opt' + (opt.selected ? ' sel' : '');
      row.textContent = opt.textContent;
      row.setAttribute('data-value', opt.value);
      row.addEventListener('click', function () {
        sel.value = opt.value;
        btn.querySelector('.dd-label').textContent = opt.textContent;
        list.querySelectorAll('.dd-opt').forEach(function (r) { r.classList.remove('sel'); });
        row.classList.add('sel');
        wrap.classList.remove('open');
        sel.dispatchEvent(new Event('change', { bubbles: true }));
      });
      list.appendChild(row);
    });
    var cur = sel.options[sel.selectedIndex];
    btn.querySelector('.dd-label').textContent = cur ? cur.textContent : '';
    btn.addEventListener('click', function (e) {
      e.stopPropagation();
      var wasOpen = wrap.classList.contains('open');
      closeAll();
      if (!wasOpen) wrap.classList.add('open');
    });
    wrap.appendChild(btn);
    wrap.appendChild(list);
  });
  document.addEventListener('click', function () { closeAll(); });
  document.addEventListener('keydown', function (e) { if (e.key === 'Escape') closeAll(); });
})();
"""

# চওড়া ক্রপ (১২০০×৬২৮) বোতাম — বিজ্ঞাপন আর ফিডের কভারের ছবির
# বাক্সে। চাপলে window.__cropLib.cropBoxWide বাক্সের ছবিটা চওড়া করে
# কাটে; ছবি বাছলেই প্রিভিউ JS বোতামটা দেখায়। আইকন /join-এর
# "ক্রপ করুন" বোতামেরই (কাটার চিহ্ন), শুধু এই বোতামে বসানো।
CROP_WIDE_BTN_SVG = ('<svg viewBox="0 0 24 24" width="15" height="15" fill="none" '
                     'stroke="currentColor" stroke-width="2" stroke-linecap="round" '
                     'stroke-linejoin="round" aria-hidden="true">'
                     '<path d="M6 2v14a2 2 0 0 0 2 2h14"/>'
                     '<path d="M2 6h14a2 2 0 0 1 2 2v14"/></svg>')


def _crop_wide_btn(btn_id):
    """চওড়া ক্রপের বোতাম — বাক্সের file input-টাই কাটা ছবি পায়।"""
    return ('<button type="button" class="crop-open-btn crop-wide-btn" id="' + btn_id + '" '
            'style="display:none" onclick="window.__cropLib && window.__cropLib.cropBoxWide('
            "this.closest('.field, .cover-field'))\">" + CROP_WIDE_BTN_SVG + 'ক্রপ করুন</button>')


# প্রোফাইল ছবি ক্রপার — মোবাইল (Amar Khata) ফ্লোয়ের ওয়েব রূপ, আরও উন্নত:
# গ্যালারি/ক্যামেরা → টেনে বসানো + জুম (পিঞ্চ/হুইল/কিবোর্ড) → 512×512 JPEG 0.86
# → photo_file হিসেবে জমা হয়, তারপর আগের মতোই Cloudinary-তে যায়।
# ছোট ছবি আপস্কেল হয়, বড় ছবির কাজের কপি 1600px-এ নামিয়ে আনা হয়।
# আবেদন ফর্মের NID/মোবাইল যাচাই — লাইভে, জমা দেওয়ার আগেই। সার্ভারের
# নিয়মের সঙ্গে এক: NID ১০/১৩/১৭ সংখ্যা, মোবাইল ১১ সংখ্যা ০১ দিয়ে শুরু।
# বাংলা সংখ্যাও চলে। ভুল হলে ঘরের নিচে লাল নির্দেশনা, জমা আটকে যায়।
JOIN_JS = """
(function () {
  var form = document.getElementById('joinForm');
  if (!form) return;
  var BN = '০১২৩৪৫৬৭৮৯';
  function norm(v) { return (v || '').replace(/[০-৯]/g, function (d) { return String(BN.indexOf(d)); }).replace(/[^0-9]/g, ''); }
  function okNid(v) { var d = norm(v); return d.length === 10 || d.length === 13 || d.length === 17; }
  function okMob(v) { var d = norm(v); return d.length === 11 && d.slice(0, 2) === '01'; }
  function setErr(input, msg) {
    input.classList.add('field-err');
    input.setAttribute('aria-invalid', 'true');
    var next = input.nextElementSibling;
    if (next && next.classList.contains('err-msg')) { next.textContent = msg; return; }
    var p = document.createElement('p');
    p.className = 'err-msg'; p.textContent = msg;
    input.parentNode.insertBefore(p, input.nextSibling);
  }
  function clearErr(input) {
    input.classList.remove('field-err');
    input.removeAttribute('aria-invalid');
    var next = input.nextElementSibling;
    if (next && next.classList.contains('err-msg')) next.remove();
  }
  function check(input, ok, msg) { if (ok(input.value)) { clearErr(input); return true; } setErr(input, msg); return false; }
  var nid = form.querySelector('input[name="nid"]');
  var mob = form.querySelector('input[name="mobile"]');
  if (nid) nid.addEventListener('input', function () { if (nid.value.trim()) check(nid, okNid, 'NID ১০, ১৩ বা ১৭ সংখ্যার হতে হবে'); });
  if (mob) mob.addEventListener('input', function () { if (mob.value.trim()) check(mob, okMob, 'মোবাইল ১১ সংখ্যার হতে হবে, ০১ দিয়ে শুরু'); });
  form.addEventListener('submit', function (e) {
    var bad = null;
    if (nid && nid.value.trim() && !check(nid, okNid, 'NID ১০, ১৩ বা ১৭ সংখ্যার হতে হবে')) bad = nid;
    if (mob && !check(mob, okMob, 'মোবাইল ১১ সংখ্যার হতে হবে, ০১ দিয়ে শুরু')) bad = bad || mob;
    if (bad) { e.preventDefault(); bad.focus(); }
  });
})();
"""


CROP_JS = """
(function () {
  var MAX = 15 * 1024 * 1024;
  var BN = '০১২৩৪৫৬৭৮৯';
  function bn(n) { return String(n).replace(/[0-9]/g, function (d) { return BN[+d]; }); }
  function $(id) { return document.getElementById(id); }
  var menu = $('cropMenu'), viewer = $('cropViewer'), modal = $('cropModal');
  if (!menu || !viewer || !modal) return;
  var stage = $('cropStage'), stageImg = $('cropImg'), prevImg = $('cropPrevImg'),
      prevSq = $('cropPrevSq'), prevCi = $('cropPrevCi'),
      sizeEl = $('cropSize'), zoomEl = $('cropZoom'), zoomPct = $('cropZoomPct'),
      errEl = $('cropErr');
  var active = null;          // বর্তমান .cropper
  var work = null;            // {cv, w, h} কাজের কপি (সর্বোচ্চ 1600px)
  var fileName = 'profile.jpg';
  var zoom = 1, off = { x: 0, y: 0 }, stageW = 0, stageH = 0, cropRatio = 1;
  var pointers = new Map(), pinch = null, drag = null, lastTap = 0, sizeTimer = null;

  function show(el) { el.style.display = ''; }
  function hide(el) { el.style.display = 'none'; }
  function toast(msg, opts) {
    var box = document.querySelector('.toasts');
    if (!box) { box = document.createElement('div'); box.className = 'toasts'; document.body.appendChild(box); }
    var t = document.createElement('div'); t.className = 'toast';
    t.textContent = msg;
    var ms = (opts && opts.ms) || 2800, timer = null;
    function dismiss() { if (timer) clearTimeout(timer); t.style.opacity = '0'; setTimeout(function () { t.remove(); }, 400); }
    if (opts && opts.action) {
      var b = document.createElement('button'); b.type = 'button'; b.textContent = opts.action;
      b.addEventListener('click', function () { dismiss(); if (opts.onAction) opts.onAction(); });
      t.appendChild(b);
    }
    box.appendChild(t);
    timer = setTimeout(dismiss, ms);
    return dismiss;
  }
  function hasPhoto() {
    if (!active) return false;
    var fi = active.querySelector('.crop-file');
    return !!(active.getAttribute('data-photo') || (fi && fi.files && fi.files.length));
  }
  function photoURL() {
    if (!active) return '';
    var fi = active.querySelector('.crop-file');
    if (fi && fi.files && fi.files.length) return URL.createObjectURL(fi.files[0]);
    return active.getAttribute('data-photo') || '';
  }
  function setAvatar(url) {
    var img = active.querySelector('.crop-avatar-img');
    var init = active.querySelector('.crop-avatar-initial');
    if (img) {
      if (url) { img.src = url; img.style.display = ''; }
      else { img.removeAttribute('src'); img.style.display = 'none'; }
    }
    if (init) init.style.display = url ? 'none' : '';
    // /join ও এডিটের ছবির বাক্সের প্রিভিউ (বর্গাকার) — ক্রপের পর এটাই বদলায়।
    var box = active.querySelector('.join-photo-box');
    if (box) {
      var pv = box.querySelector('img');
      if (pv && url) pv.src = url;
      if (url) box.classList.add('has-photo'); else box.classList.remove('has-photo');
    }
  }
  function openMenu(cropper) {
    active = cropper;
    var has = hasPhoto();
    menu.querySelector('[data-act="view"]').style.display = has ? '' : 'none';
    menu.querySelector('[data-act="remove"]').style.display = has ? '' : 'none';
    // ছোট পপওভার — চাপ দেওয়া অ্যাভাটারের পাশেই বসে, জায়গাতেই থাকে।
    // আগে বটম-শিট ছিল বলে স্ক্রিনের একদম নিচে খুলত, তাই "অনেক নিচে
    // নিয়ে যায়" মনে হতো; এখন অ্যাভাটারের rect থেকে বসানো হয়,
    // খোলা বা বন্ধের সময় পেজ একদম স্ক্রল হয় না।
    var btn = cropper.querySelector('.crop-avatar');
    var r = btn ? btn.getBoundingClientRect() : null;
    var sheet = menu.querySelector('.crop-sheet');
    show(menu);
    // মোবাইলে বটম শিট (CSS-ই বসায়) — কম্পিউটারেই শুধু অ্যাভাটারের
    // পাশে পপওভার হিসেবে বসানো হয়।
    if (window.innerWidth > 640) {
      var w = sheet.offsetWidth, h = sheet.offsetHeight;
      var vw = window.innerWidth, vh = window.innerHeight;
      var left = r ? r.left : 8;
      var top = r ? r.bottom + 8 : 8;
      if (left + w > vw - 8) left = vw - w - 8;
      if (left < 8) left = 8;
      if (top + h > vh - 8) top = Math.max(8, (r ? r.top - h - 8 : 8));
      if (top < 8) top = 8;
      sheet.style.left = left + 'px';
      sheet.style.top = top + 'px';
    } else {
      sheet.style.left = ''; sheet.style.top = '';
    }
  }
  function closeMenu() { hide(menu); }
  // পপওভার অ্যাভাটারের পাশে বাঁধা — পেজ স্ক্রল/রিসাইজ হলে বন্ধ হয়ে
  // যায়, যাতে ভুল জায়গায় ভেসে না থাকে।
  window.addEventListener('scroll', function () { if (menu.style.display !== 'none') closeMenu(); }, true);
  window.addEventListener('resize', function () { closeMenu(); });
  menu.addEventListener('click', function (e) {
    if (e.target === menu) { closeMenu(); return; }
    var b = e.target.closest('[data-act], .crop-cancel');
    if (!b) return;
    var act = b.getAttribute('data-act');
    closeMenu();
    if (!act) return;
    if (act === 'gallery') active.querySelector('.crop-file').click();
    else if (act === 'browse') active.querySelector('.crop-browse').click();
    else if (act === 'camera') active.querySelector('.crop-cam').click();
    else if (act === 'view') openViewer();
    else if (act === 'remove') removePhoto();
  });
  function openViewer() {
    var url = photoURL();
    if (!url) return;
    viewer.querySelector('img').src = url;
    show(viewer);
  }
  viewer.querySelector('.crop-view-close').addEventListener('click', function () { hide(viewer); });
  viewer.querySelector('.crop-view-change').addEventListener('click', function () { hide(viewer); if (active) openMenu(active); });
  viewer.addEventListener('click', function (e) { if (e.target === viewer) hide(viewer); });
  var removeTimer = null;
  function cancelPendingRemove() {
    if (removeTimer) { clearTimeout(removeTimer); removeTimer = null; }
  }
  function removePhoto() {
    if (!active) return;
    var fi = active.querySelector('.crop-file');
    var rem = active.querySelector('input[name="remove_photo"]');
    var oldPhoto = active.getAttribute('data-photo') || '';
    var pf = active.closest('#profileDrop form');
    // প্রোফাইল ড্রপডাউন: সঙ্গে সঙ্গে মুছে যায়, কিন্তু সার্ভারে
    // জমা হয় ৬ সেকেন্ড পর — এর মধ্যে "ফিরিয়ে নিন" চাপলে আগের
    // ছবি ফিরে আসে, সার্ভারে কিছুই যায় না। কনফার্ম ডায়ালগ নেই।
    if (pf) {
      cancelPendingRemove();
      if (fi) fi.value = '';
      if (rem) rem.value = '1';
      active.setAttribute('data-photo', '');
      setAvatar('');
      toast('ছবি সরানো হয়েছে', { ms: 6000, action: 'ফিরিয়ে নিন',
        onAction: function () {
          cancelPendingRemove();
          if (rem) rem.value = '';
          active.setAttribute('data-photo', oldPhoto);
          setAvatar(oldPhoto);
        } });
      removeTimer = setTimeout(function () {
        removeTimer = null;
        var fd = new FormData(pf);
        fetch(pf.action, { method: 'POST', body: fd, headers: { 'X-Requested-With': 'fetch' } })
          .then(function (r) { return r.json(); })
          .then(function (d) {
            if (d && d.ok) { toast('ছবি সরানো হয়েছে'); }
            else {
              if (rem) rem.value = '';
              active.setAttribute('data-photo', oldPhoto);
              setAvatar(oldPhoto);
              toast('ছবিটি সরানো যায়নি, আবার চেষ্টা করো');
            }
          })
          .catch(function () {
            if (rem) rem.value = '';
            active.setAttribute('data-photo', oldPhoto);
            setAvatar(oldPhoto);
            toast('ছবিটি সরানো যায়নি, আবার চেষ্টা করো');
          });
      }, 6000);
      return;
    }
    if (fi) fi.value = '';
    if (rem) rem.value = '1';
    active.setAttribute('data-photo', '');
    setAvatar('');
    toast('ছবি সরানো হয়েছে');
  }
  function loadFile(file, ratio) {
    cancelPendingRemove();
    var limit = ratio ? MAX : 8 * 1024 * 1024;
    if (file.size > limit) { toast('ছবিটি বড় — ' + (ratio ? '১৫' : '৮') + ' MB-এর কম আকারের ছবি বেছে নিন।'); return; }
    fileName = (file.name || 'profile').replace(/\\.[^.]+$/, '') + '.jpg';
    var url = URL.createObjectURL(file);
    var im = new Image();
    im.onload = function () { openCrop(im, url, ratio); };
    im.onerror = function () { URL.revokeObjectURL(url); toast('এই ধরনের ছবি চলবে না — JPG বা PNG দিন।'); };
    im.src = url;
  }
  function openCrop(im, url, ratio) {
    cropRatio = ratio || 1;
    modal.classList.toggle('crop-wide', cropRatio > 1);
    modal.classList.toggle('crop-light', cropRatio <= 1);
    // নমুনার কার্ড — মোবাইলে নিচ থেকে ওঠা কার্ড, কম্পিউটারে
    // অ্যাভাটারের নিচে তীরসহ ছোট পপওভার (একই লেআউট স্কেল নয়)।
    modal.classList.remove('crop-anchored');
    modal.style.left = ''; modal.style.top = '';
    if (cropRatio <= 1 && window.innerWidth > 640 && active) {
      var btn = active.querySelector('.crop-avatar');
      var r = btn ? btn.getBoundingClientRect() : null;
      if (r) {
        modal.classList.add('crop-anchored');
        var mw = Math.min(window.innerWidth * 0.92, 360);
        var left = Math.max(8, Math.min(r.left + r.width / 2 - mw / 2, window.innerWidth - mw - 8));
        var top = r.bottom + 12;
        if (top + 520 > window.innerHeight - 8) top = Math.max(8, r.top - 520 - 12);
        modal.style.left = left + 'px';
        modal.style.top = top + 'px';
        modal.style.setProperty('--arrow-x', Math.max(16, Math.min(mw - 24, r.left + r.width / 2 - left - 7)) + 'px');
      }
    }
    var W = im.naturalWidth || im.width, H = im.naturalHeight || im.height;
    if (!W || !H) { URL.revokeObjectURL(url); toast('ছবিটি খোলা যায়নি — অন্য ছবি দিন।'); return; }
    var scale = Math.min(1, 1600 / Math.max(W, H));
    var cv = document.createElement('canvas');
    cv.width = Math.max(1, Math.round(W * scale));
    cv.height = Math.max(1, Math.round(H * scale));
    var ctx = cv.getContext('2d');
    ctx.imageSmoothingQuality = 'high';
    ctx.drawImage(im, 0, 0, cv.width, cv.height);
    URL.revokeObjectURL(url);
    work = { cv: cv, w: cv.width, h: cv.height };
    zoom = 1; off = { x: 0, y: 0 };
    stageImg.src = cv.toDataURL('image/jpeg', 0.92);
    prevImg.src = stageImg.src;
    if (prevSq) prevSq.src = stageImg.src;
    if (prevCi) prevCi.src = stageImg.src;
    if (errEl) { errEl.textContent = ''; errEl.classList.remove('show'); }
    show(modal);
    requestAnimationFrame(function () {
      stageW = stage.clientWidth || 272;
      stageH = stage.clientHeight || stageW;
      update();
      stage.focus();
    });
  }
  function base() { return Math.max(stageW / work.w, stageH / work.h) * zoom; }
  function clampOff() {
    var b = base();
    var mx = Math.max(0, (work.w * b - stageW) / 2);
    var my = Math.max(0, (work.h * b - stageH) / 2);
    off.x = Math.max(-mx, Math.min(mx, off.x));
    off.y = Math.max(-my, Math.min(my, off.y));
  }
  function update() {
    if (!work) return;
    clampOff();
    var b = base();
    var dw = work.w * b, dh = work.h * b;
    var tf = function (el, w, h, k) {
      if (!el) return;
      el.style.width = w + 'px'; el.style.height = h + 'px';
      el.style.transform = 'translate(calc(-50% + ' + (off.x * k) + 'px), calc(-50% + ' + (off.y * k) + 'px))';
    };
    tf(stageImg, dw, dh, 1);
    var pw = (prevImg.parentElement && prevImg.parentElement.clientWidth) || 64;
    var k = pw / stageW;
    tf(prevImg, dw * k, dh * k, k);
    var sq = (prevSq && prevSq.parentElement && prevSq.parentElement.clientWidth) || 56;
    var ks = sq / stageW;
    tf(prevSq, dw * ks, dh * ks, ks);
    var ci = (prevCi && prevCi.parentElement && prevCi.parentElement.clientWidth) || 36;
    var kc = ci / stageW;
    tf(prevCi, dw * kc, dh * kc, kc);
    zoomEl.value = String(zoom);
    zoomEl.style.setProperty('--fill', ((zoom - 1) / 3 * 100) + '%');
    if (zoomPct) zoomPct.textContent = bn(Math.round(zoom * 100)) + '%';
    scheduleSize();
  }
  function setZoom(z) { zoom = Math.max(1, Math.min(4, z)); update(); }
  function cropRect() {
    var b = base();
    var cw = Math.min(work.w, stageW / b), ch = Math.min(work.h, stageH / b);
    var ox = Math.max(0, Math.min(work.w - cw, (work.w - cw) / 2 - off.x / b));
    var oy = Math.max(0, Math.min(work.h - ch, (work.h - ch) / 2 - off.y / b));
    return { x: ox, y: oy, w: cw, h: ch };
  }
  function exportBlob(cb) {
    var r = cropRect();
    var cv = document.createElement('canvas');
    cv.width = cropRatio > 1 ? 1200 : 512;
    cv.height = cropRatio > 1 ? 628 : 512;
    var ctx = cv.getContext('2d');
    ctx.imageSmoothingQuality = 'high';
    ctx.drawImage(work.cv, r.x, r.y, r.w, r.h, 0, 0, cv.width, cv.height);
    cv.toBlob(function (blob) { cb(blob); }, 'image/jpeg', 0.86);
  }
  function scheduleSize() {
    clearTimeout(sizeTimer);
    sizeTimer = setTimeout(function () {
      if (!work) return;
      exportBlob(function (blob) {
        if (!blob) return;
        var kb = Math.max(1, Math.round(blob.size / 1024));
        sizeEl.textContent = (cropRatio > 1 ? '১২০০×৬২৮' : '৫১২×৫১২') + ' • ' + bn(kb) + ' KB';
      });
    }, 250);
  }
  stage.addEventListener('pointerdown', function (e) {
    e.preventDefault();
    stage.classList.add('dragging');
    try { stage.setPointerCapture(e.pointerId); } catch (err) {}
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (pointers.size === 2) {
      var pts = Array.from(pointers.values());
      pinch = { d: Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y), zoom: zoom };
      drag = null;
    } else {
      drag = { x: e.clientX, y: e.clientY, ox: off.x, oy: off.y };
    }
  });
  stage.addEventListener('pointermove', function (e) {
    if (!pointers.has(e.pointerId)) return;
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (pinch && pointers.size === 2) {
      var pts = Array.from(pointers.values());
      var d = Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y);
      if (d > 0) setZoom(pinch.zoom * d / pinch.d);
    } else if (drag) {
      off.x = drag.ox + (e.clientX - drag.x);
      off.y = drag.oy + (e.clientY - drag.y);
      update();
    }
  });
  stage.addEventListener('pointerup', function (e) {
    var moved = drag ? Math.hypot(e.clientX - drag.x, e.clientY - drag.y) : 0;
    pointers.delete(e.pointerId);
    if (pointers.size < 2) pinch = null;
    if (pointers.size === 0) {
      stage.classList.remove('dragging');
      var now = Date.now();
      if (moved < 10 && now - lastTap < 300) { zoom = 1; off = { x: 0, y: 0 }; update(); lastTap = 0; }
      else lastTap = now;
      drag = null;
    }
  });
  stage.addEventListener('pointercancel', function (e) {
    pointers.delete(e.pointerId);
    stage.classList.remove('dragging');
    pinch = null; drag = null;
  });
  stage.addEventListener('dblclick', function () { zoom = 1; off = { x: 0, y: 0 }; update(); });
  stage.addEventListener('wheel', function (e) {
    e.preventDefault();
    setZoom(zoom * Math.exp(-e.deltaY * 0.0012));
  }, { passive: false });
  stage.addEventListener('keydown', function (e) {
    var step = e.shiftKey ? 2 : 10, used = true;
    if (e.key === 'ArrowLeft') off.x -= step;
    else if (e.key === 'ArrowRight') off.x += step;
    else if (e.key === 'ArrowUp') off.y -= step;
    else if (e.key === 'ArrowDown') off.y += step;
    else if (e.key === '+' || e.key === '=') setZoom(zoom + 0.1);
    else if (e.key === '-' || e.key === '_') setZoom(zoom - 0.1);
    else if (e.key === 'Enter') { saveCrop(); return; }
    else if (e.key === 'Escape') { closeCrop(); return; }
    else used = false;
    if (used) { e.preventDefault(); update(); }
  });
  zoomEl.addEventListener('input', function () { setZoom(parseFloat(zoomEl.value) || 1); });
  modal.querySelectorAll('[data-zoom]').forEach(function (b) {
    b.addEventListener('click', function () { setZoom(zoom + (b.getAttribute('data-zoom') === '+' ? 0.1 : -0.1)); });
  });
  function closeCrop() {
    if (modal.style.display === 'none') return;
    hide(modal);
    modal.classList.remove('crop-wide', 'crop-light', 'crop-anchored', 'crop-uploading');
    modal.style.left = ''; modal.style.top = '';
    modal.style.removeProperty('--arrow-x');
    cropRatio = 1;
    work = null;
    pointers.clear(); pinch = null; drag = null;
    if (stage) stage.classList.remove('dragging');
  }
  function setNavAvatar(url) {
    var img = document.querySelector('.nav-avatar');
    var init = document.querySelector('.nav-avatar-initial');
    if (img) {
      if (url) { img.src = url; img.style.display = ''; }
      else { img.removeAttribute('src'); img.style.display = 'none'; }
    }
    if (init) init.style.display = url ? 'none' : '';
  }
  function showCropErr(msg) {
    if (errEl) { errEl.textContent = msg; errEl.classList.add('show'); }
    else toast(msg);
  }
  function saveCrop() {
    if (!work || !active) return;
    var btn = modal.querySelector('[data-crop="save"]');
    var pf = active.closest('#profileDrop form');
    btn.disabled = true; btn.textContent = 'উঠছে…';
    modal.classList.add('crop-uploading');
    exportBlob(function (blob) {
      if (!blob) {
        btn.disabled = false; btn.textContent = 'সংরক্ষণ করুন';
        modal.classList.remove('crop-uploading');
        showCropErr('ছবিটি ওঠেনি, আবার চেষ্টা করো');
        return;
      }
      // প্রোফাইল ড্রপডাউন: সরাসরি fetch-এ Cloudinary-তে জমা হয় —
      // পাতা রিলোড হয় না, ব্যর্থ হলে একই ক্রপ রেখে আবার চেষ্টা করা যায়।
      if (pf) {
        cancelPendingRemove();
        var fd = new FormData();
        fd.append('photo_file', new File([blob], fileName, { type: 'image/jpeg' }));
        fetch('/profile', { method: 'POST', body: fd, headers: { 'X-Requested-With': 'fetch' } })
          .then(function (r) { return r.json(); })
          .then(function (d) {
            btn.disabled = false; btn.textContent = 'সংরক্ষণ করুন';
            modal.classList.remove('crop-uploading');
            if (d && d.ok && d.photo) {
              var rem = active.querySelector('input[name="remove_photo"]');
              if (rem) rem.value = '';
              active.setAttribute('data-photo', d.photo);
              setAvatar(d.photo);
              setNavAvatar(d.photo);
              closeCrop();
              toast('ছবি বদলে গেছে');
            } else {
              showCropErr((d && d.error) || 'ছবিটি ওঠেনি, আবার চেষ্টা করো');
            }
          })
          .catch(function () {
            btn.disabled = false; btn.textContent = 'সংরক্ষণ করুন';
            modal.classList.remove('crop-uploading');
            showCropErr('ছবিটি ওঠেনি, আবার চেষ্টা করো');
          });
        return;
      }
      btn.disabled = false; btn.textContent = 'সংরক্ষণ করুন';
      modal.classList.remove('crop-uploading');
      if (!window.DataTransfer) { toast('এই ব্রাউজারে ক্রপ চলে না — সরাসরি ছবি যোগ করুন।'); return; }
      var f = new File([blob], fileName, { type: 'image/jpeg' });
      var dt = new DataTransfer(); dt.items.add(f);
      // প্রোফাইল ক্রপারের .crop-file, /join-এডিটের বাক্সের photo_file,
      // আর বিজ্ঞাপন/কভারের বাক্সের file input — যেটা আছে সেটাতেই কাটা
      // ছবিটা বসে; change ছড়িয়ে দিলে বাক্সের প্রিভিউটাও বদলে যায়।
      var fi = active.querySelector('.crop-file')
        || active.querySelector('input[name="photo_file"]')
        || active.querySelector('input[type="file"]');
      if (fi) {
        fi._cropSaved = true;
        fi.files = dt.files;
        try { fi.dispatchEvent(new Event('change', { bubbles: true })); } catch (e) {}
      }
      var rem = active.querySelector('input[name="remove_photo"]');
      if (rem) rem.value = '';
      var url = URL.createObjectURL(blob);
      active.setAttribute('data-photo', url);
      setAvatar(url);
      closeCrop();
    });
  }
  modal.querySelectorAll('[data-crop]').forEach(function (b) {
    b.addEventListener('click', function () {
      var a = b.getAttribute('data-crop');
      if (a === 'close') closeCrop();
      else if (a === 'reset') { zoom = 1; off = { x: 0, y: 0 }; update(); }
      else if (a === 'save') saveCrop();
    });
  });
  document.addEventListener('keydown', function (e) {
    if (e.key === 'Escape') { closeCrop(); closeMenu(); hide(viewer); }
  });
  // প্রোফাইল ড্রপডাউনের অপশনগুলো সরাসরি লাইব্রেরি চালায় —
  // মাঝখানে আর কোনো মেনু খোলে না।
  window.__cropLib = {
    pick: function (cropper, kind) {
      active = cropper;
      var sel = kind === 'camera' ? '.crop-cam' : kind === 'browse' ? '.crop-browse' : '.crop-file';
      var inp = cropper.querySelector(sel);
      if (inp) inp.click();
    },
    view: function (cropper) { active = cropper; openViewer(); },
    remove: function (cropper) { active = cropper; removePhoto(); },
    // /join ও এডিটের ছবির বাক্সের জন্য বর্গাকার ক্রপ: বাক্সের এখনকার
    // ছবি (নতুন বাছা ফাইল, না থাকলে আগের ছবির লিংক) ক্রপ মোডালে খোলে;
    // মোডালে জুম (ছোট-বড়) আর টেনে বসানো (কাটা) যায়; "ছবি ব্যবহার
    // করুন" চাপলে কাটা ৫১২×৫১২ ছবিটা বাক্সের ফাইলে বসে — ফর্ম জমা
    // দিলে সেটাই Cloudinary-তে ওঠে, প্রোফাইলে সেটাই দেখায়।
    cropBox: function (box) {
      if (!box) return;
      active = box;
      var fi = box.querySelector('input[name="photo_file"]');
      var f = fi && fi.files && fi.files[0];
      if (f) { loadFile(f); return; }
      var img = box.querySelector('.join-photo-box img');
      var url = (img && img.getAttribute('src')) || box.getAttribute('data-photo') || '';
      if (!url) { toast('প্রথমে ছবি বেছে নিন।'); return; }
      var im = new Image();
      im.crossOrigin = 'anonymous';
      im.onload = function () { openCrop(im, url); };
      im.onerror = function () { toast('এই ছবি ক্রপ করা যাচ্ছে না — নতুন ছবি বেছে নিন।'); };
      im.src = url;
    },
    // চওড়া (১২০০×৬২৮) ক্রপ — বিজ্ঞাপন আর ফিডের কভারের জন্য। বর্গাকার
    // প্রোফাইল ক্রপ (cropBox) ছোঁয়া হয় না; একই মোডাল, শুধু অনুপাত
    // আর বেরোনো ছবির মাপ বদলায়। বাক্সে নতুন ফাইল থাকলে সেটা, না
    // থাকলে বাক্সের data-photo-র ছবিটা কাটে।
    cropBoxWide: function (box) {
      if (!box) return;
      active = box;
      var fi = box.querySelector('input[type="file"]');
      var f = fi && fi.files && fi.files[0];
      if (f) { loadFile(f, 1200 / 628); return; }
      var url = box.getAttribute('data-photo') || '';
      if (!url) { toast('প্রথমে ছবি বেছে নিন।'); return; }
      var im = new Image();
      im.crossOrigin = 'anonymous';
      im.onload = function () { openCrop(im, url, 1200 / 628); };
      im.onerror = function () { toast('এই ছবি ক্রপ করা যাচ্ছে না — নতুন ছবি বেছে নিন।'); };
      im.src = url;
    }
  };
  document.querySelectorAll('.cropper').forEach(function (c) {
    var fileIn = c.querySelector('.crop-file');
    var camIn = c.querySelector('.crop-cam');
    var browseIn = c.querySelector('.crop-browse');
    var pick = function (input) {
      input.addEventListener('change', function () {
        /* saveCrop-এর কাটা ছবি বসানো — এটা আসল বাছাই নয়, ফাইল
           মুছে ক্রপার আবার খুললে চলবে না; ফাইলটা জমার জন্য থাকে। */
        if (input._cropSaved) { input._cropSaved = false; return; }
        var f = input.files && input.files[0];
        input.value = '';
        if (f) loadFile(f);
      });
    };
    pick(fileIn); pick(camIn); if (browseIn) pick(browseIn);
    c.querySelector('.crop-avatar').addEventListener('click', function () { openMenu(c); });
    var form = c.closest('form');
    if (form) form.addEventListener('submit', function () {
      var fi = c.querySelector('.crop-file');
      if (fi && fi.files && fi.files.length) {
        var btn = form.querySelector('button[type="submit"]');
        if (btn) { btn.disabled = true; btn.textContent = 'সংরক্ষণ হচ্ছে…'; }
      }
    });
  });
})();
"""

CROP_OVERLAYS = """
<div class="crop-scrim" id="cropMenu" style="display:none">
  <div class="crop-sheet" role="dialog" aria-label="প্রোফাইল ছবি">
    <div class="crop-grabber"></div>
    <div class="crop-sheet-head"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M23 19a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4l2-3h6l2 3h4a2 2 0 0 1 2 2z"/><circle cx="12" cy="13" r="4"/></svg><p class="crop-sheet-title">ছবি বদলান</p><button type="button" class="crop-sheet-x" data-act="close" aria-label="বন্ধ করুন">×</button></div>
    <button type="button" class="crop-act" data-act="view"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M1 12s4-8 11-8 11 8 11 8-4 8-11 8-11-8-11-8z"/><circle cx="12" cy="12" r="3"/></svg>ছবি দেখুন</button>
    <button type="button" class="crop-act" data-act="gallery" title="আগের ছবির লাইব্রেরি থেকে বাছুন" aria-label="ছবি বেছে নিন — আগের ছবির লাইব্রেরি থেকে"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><path d="M21 15l-5-5L5 21"/></svg>ছবি বেছে নিন</button>
    <button type="button" class="crop-act" data-act="browse" title="ফোন বা কম্পিউটারের ফাইল থেকে বাছুন" aria-label="ব্রাউজার থেকে বাছুন — ফাইল থেকে"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"/></svg>ব্রাউজার থেকে বাছুন</button>
    <button type="button" class="crop-act" data-act="camera"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M23 19a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4l2-3h6l2 3h4a2 2 0 0 1 2 2z"/><circle cx="12" cy="13" r="4"/></svg>ছবি তুলুন</button>
    <button type="button" class="crop-act danger" data-act="remove"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 6h18M8 6V4a1 1 0 0 1 1-1h6a1 1 0 0 1 1 1v2m3 0v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6"/></svg>ছবি সরান</button>
    <button type="button" class="crop-cancel">বাতিল</button>
  </div>
</div>
<div class="crop-viewer" id="cropViewer" style="display:none">
  <button type="button" class="crop-view-close" aria-label="বন্ধ করুন">×</button>
  <img src="" alt="প্রোফাইল ছবি">
  <button type="button" class="crop-view-change">ছবি পরিবর্তন</button>
</div>
<div class="crop-modal" id="cropModal" style="display:none">
  <div class="crop-head">
    <svg class="crop-cam-ic" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M23 19a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4l2-3h6l2 3h4a2 2 0 0 1 2 2z"/><circle cx="12" cy="13" r="4"/></svg>
    <div class="crop-head-t"><b>ছবি বদলান</b></div>
    <button type="button" class="crop-x" data-crop="close" aria-label="বন্ধ করুন">×</button>
    <button type="button" class="crop-reset" data-crop="reset">রিসেট</button>
  </div>
  <div class="crop-body">
    <div class="crop-wrap">
      <div class="crop-stage" id="cropStage" tabindex="0" aria-label="ছবি ক্রপ করুন — টেনে বসান, জুম করুন"><img id="cropImg" alt=""><div class="crop-ring"></div><div class="crop-grid"></div></div>
      <div class="crop-side">
        <div class="crop-preview"><img id="cropPrevImg" alt=""></div>
        <p class="crop-size" id="cropSize"></p>
      </div>
      <p class="crop-prev-label">এভাবে দেখাবে</p>
      <div class="crop-prev-row">
        <div class="crop-prev-sq"><img id="cropPrevSq" alt=""></div>
        <div class="crop-prev-ci"><img id="cropPrevCi" alt=""></div>
      </div>
      <p class="crop-hint">টেনে সরান • দুই আঙুলে বড়-ছোট করুন</p>
      <p class="crop-err" id="cropErr"></p>
    </div>
    <div class="crop-zoomrow"><span>জুম</span><span id="cropZoomPct">১০০%</span></div>
    <div class="crop-zoomctl"><button type="button" data-zoom="-" aria-label="জুম কমান">−</button><input type="range" id="cropZoom" min="1" max="4" step="0.1" value="1" aria-label="জুম"><button type="button" data-zoom="+" aria-label="জুম বাড়ান">＋</button></div>
  </div>
  <div class="crop-foot"><button type="button" class="crop-cancelbtn" data-crop="close">বাতিল</button><button type="button" class="crop-savebtn" data-crop="save">সংরক্ষণ করুন</button></div>
</div>
"""

# গল্পের তালিকায় খোঁজা — টাইপ করলেই কার্ড ছাঁকা হয় (সার্ভারে যাওয়ার দরকার নেই)।
STORY_SEARCH_JS = """
function storySearchInit() {
  var input = document.getElementById('storySearch');
  if (!input) return;
  input.addEventListener('input', function() {
    var q = input.value.trim().toLowerCase();
    var cards = document.querySelectorAll('.story-item');
    var any = false;
    cards.forEach(function(c) {
      var show = !q || c.textContent.toLowerCase().indexOf(q) !== -1;
      c.style.display = show ? '' : 'none';
      if (show) any = true;
    });
    var empty = document.getElementById('searchEmpty');
    if (empty) empty.style.display = any ? 'none' : 'block';
  });
}
document.addEventListener('DOMContentLoaded', storySearchInit);
"""

# কমেন্টে উত্তর — ওই কমেন্টের নিচের উত্তর-ঘরটা খুলে ফোকাস করে।
# রিপ্লাই সেখানেই জমা হয়, থ্রেড হিসেবে; মূল কমেন্ট-বক্সে আর @নাম বসে না।
COMMENT_JS = """
function replyTo(idx, name) {
  var form = document.getElementById('reply-form-' + idx);
  if (!form) return;
  var show = form.style.display === 'none';
  form.style.display = show ? '' : 'none';
  if (show) {
    var box = form.querySelector('textarea');
    if (box) box.focus();
    form.scrollIntoView({behavior: 'smooth', block: 'center'});
  }
}
"""


# প্রতিক্রিয়া — চেপে ধরলে (মোবাইল) বা হোভারে (কম্পিউটার) পিকার খোলে;
# পছন্দ localStorage-এ মনে থাকে, পরের বার বোতামে সেই প্রতিক্রিয়াই দেখায়।
REACT_JS = """
(function () {
  var KEY = 'shobder-shohor-react-';
  var NAMES = {like: 'Like', sad: 'Sad', haha: 'Haha', angry: 'Angry'};
  function bn(n) { return String(n).replace(/\\d/g, function (d) { return '০১২৩৪৫৬৭৮৯'[+d]; }); }
  function escapeHtml(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;')
      .replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;');
  }
  function setPicked(wrap, kind) {
    if (!NAMES[kind]) return;
    var sid = wrap.getAttribute('data-story');
    var pick = wrap.querySelector('[data-react-pick="' + kind + '"]');
    var ic = wrap.querySelector('[data-react-ic]');
    if (pick && ic) ic.innerHTML = pick.innerHTML;
    ['love', 'like', 'sad', 'haha', 'angry'].forEach(function (k) { wrap.classList.remove('reacted-' + k); });
    wrap.classList.add('reacted-' + kind);
    try { localStorage.setItem(KEY + sid, kind); } catch (e) {}
  }
  function applySaved(wrap) {
    var sid = wrap.getAttribute('data-story');
    var kind = null;
    try { kind = localStorage.getItem(KEY + sid); } catch (e) {}
    if (kind === 'love') kind = 'like'; if (kind && NAMES[kind]) setPicked(wrap, kind);
  }
  function closePickers() {
    document.querySelectorAll('.react-wrap.open').forEach(function (w) {
      w.classList.remove('open');
    });
  }
  function closeWho() {
    document.querySelectorAll('.react-who:not([hidden])').forEach(function (b) {
      b.hidden = true;
    });
  }
  function renderCounts(wrap, reactions) {
    var box = wrap.querySelector('.react-counts');
    if (!box) return;
    var order = ['love', 'like', 'sad', 'haha', 'angry'];
    var html = '';
    order.forEach(function (k) {
      var n = reactions[k] || 0;
      if (!n) return;
      var pick = wrap.querySelector('[data-react-pick="' + k + '"]');
      var old = box.querySelector('[data-rc="' + k + '"] svg');
      var ic = pick ? pick.innerHTML : (old ? old.outerHTML : '');
      html += '<span class="rc" data-rc="' + k + '">' + ic + '<b>' + bn(n) + '</b></span>';
    });
    box.innerHTML = html || '<span class="rc-total">০</span>';
  }
  function renderWho(box, wrap, d) {
    var order = [['love', 'Love'], ['like', 'Like'], ['sad', 'Sad'], ['haha', 'Haha'], ['angry', 'Angry']];
    var html = '';
    order.forEach(function (pair) {
      var k = pair[0], label = pair[1];
      var n = (d.reactions && d.reactions[k]) || 0;
      if (!n) return;
      var pick = wrap.querySelector('[data-react-pick="' + k + '"]');
      var old = wrap.querySelector('[data-rc="' + k + '"] svg');
      var ic = pick ? pick.innerHTML : (old ? old.outerHTML : '');
      html += '<div class="rw-kind">' + ic + '<b>' + bn(n) + '</b><span>' + label + '</span></div>';
      var names = (d.names && d.names[k]) || [];
      names.forEach(function (nm) {
        html += '<div class="rw-name">' + escapeHtml(nm) + '</div>';
      });
    });
    box.innerHTML = html;
  }
  document.querySelectorAll('.react-wrap').forEach(function (wrap) {
    var ic0 = wrap.querySelector('[data-react-ic]');
    if (ic0) wrap.dataset.offIcon = ic0.innerHTML;
    applySaved(wrap);
    var sid = wrap.getAttribute('data-story');
    wrap.querySelectorAll('[data-react-pick]').forEach(function (b) {
      b.addEventListener('click', function () {
        var kind = b.getAttribute('data-react-pick');
        var prev = null;
        try { prev = localStorage.getItem(KEY + sid); } catch (e) {}
        var f = b.closest('form');
        var ki = f ? f.querySelector('input[name="kind"]') : null;
        if (prev === kind) {
          /* একইটা আবার — তুলে নেওয়া */
          try { localStorage.removeItem(KEY + sid); } catch (e) {}
          if (ki) ki.value = '';
        } else {
          try { localStorage.setItem(KEY + sid, kind); } catch (e) {}
          if (ki) ki.value = kind;
        }
      });
    });
    /* প্রতিক্রিয়া জমা — পাতা না বদলে, সঙ্গে সঙ্গে। না হলে
       আগের মতো ফর্ম জমা হয় (পাতা বদলে যায়)। */
    wrap.querySelectorAll('form').forEach(function (form) {
      form.addEventListener('submit', function (e) {
        e.preventDefault();
        var kindInput = form.querySelector('input[name="kind"]');
        var kind = kindInput ? kindInput.value : 'like';
        fetch(form.action, {
          method: 'POST', body: new FormData(form),
          headers: {'X-Requested-With': 'XMLHttpRequest'},
          credentials: 'same-origin'
        }).then(function (r) { return r.json(); }).then(function (d) {
          if (d && d.ok) {
            if (d.kind) { setPicked(wrap, d.kind); }
            else {
              var ic2 = wrap.querySelector('[data-react-ic]');
              if (ic2 && wrap.dataset.offIcon) ic2.innerHTML = wrap.dataset.offIcon;
              ['love', 'like', 'sad', 'haha', 'angry'].forEach(function (k) { wrap.classList.remove('reacted-' + k); });
            }
            var total = wrap.querySelector('.react-count');
            if (total) total.textContent = bn(d.likes || 0);
            renderCounts(wrap, d.reactions || {});
            closePickers();
          } else {
            form.submit();
          }
        }).catch(function () { form.submit(); });
      });
    });
    /* মোবাইলে চেপে ধরা (long-press) — পিকার খোলে, Like জমা হয় না।
       আগের কোডে touchstart-এর ভেতরে preventDefault চলত দেরিতে,
       তাই চাপ ধরে রাখলেও Like-ই জমা হতো; এখন click-এ আটকানো হয়। */
    var btn = wrap.querySelector('[data-react-btn]');
    var timer = null;
    var longPressed = false;
    if (btn) {
      btn.addEventListener('touchstart', function () {
        longPressed = false;
        timer = setTimeout(function () {
          timer = null;
          longPressed = true;
          closePickers();
          wrap.classList.add('open');
        }, 450);
      }, {passive: true});
      ['touchend', 'touchmove', 'touchcancel'].forEach(function (ev) {
        btn.addEventListener(ev, function () {
          if (timer) { clearTimeout(timer); timer = null; }
        });
      });
      btn.addEventListener('click', function (e) {
        if (longPressed) {
          longPressed = false;
          e.preventDefault();
          e.stopPropagation();
          return;
        }
        var prev = null;
        try { prev = localStorage.getItem(KEY + sid); } catch (err) {}
        var f = btn.closest('form');
        var ki = f ? f.querySelector('input[name="kind"]') : null;
        if (prev === 'like') {
          try { localStorage.removeItem(KEY + sid); } catch (err) {}
          if (ki) ki.value = '';
        } else {
          try { localStorage.setItem(KEY + sid, 'like'); } catch (err) {}
          if (ki) ki.value = 'like';
        }
      });
    }
  });
  /* কে কী প্রতিক্রিয়া দিয়েছে — সংখ্যায় চাপলে ফেসবুক-ধরনের বিবরণ। */
  document.querySelectorAll('[data-react-who]').forEach(function (b) {
    b.addEventListener('click', function (e) {
      e.stopPropagation();
      var wrap = b.closest('.react-wrap');
      var box = wrap ? wrap.querySelector('[data-react-who-box]') : null;
      if (!box) return;
      if (!box.hidden) { box.hidden = true; return; }
      var sid = wrap.getAttribute('data-story');
      fetch('/api/stories/' + sid + '/reactions', {credentials: 'same-origin'})
        .then(function (r) { return r.json(); })
        .then(function (d) {
          if (d && d.ok) {
            renderWho(box, wrap, d);
            closePickers();
            closeWho();
            box.hidden = false;
          }
        })
        .catch(function () {});
    });
  });
  document.addEventListener('click', function (e) {
    if (!e.target.closest('.react-wrap')) { closePickers(); closeWho(); }
  });
  document.querySelectorAll('[data-comment-focus]').forEach(function (b) {
    b.addEventListener('click', function () {
      var box = document.getElementById('comment-form');
      if (!box) {
        var post = b.closest('.feed-post');
        if (post) box = post.querySelector('.cbox');
      }
      if (box) {
        box.scrollIntoView({behavior: 'smooth', block: 'center'});
        var ta = box.querySelector('textarea');
        if (ta) ta.focus();
      }
    });
  });
  document.querySelectorAll('[data-share-link]').forEach(function (b) {
    b.addEventListener('click', function () {
      var url = window.location.href;
      var done = function () {
        var old = b.textContent;
        b.textContent = 'কপি হয়েছে';
        setTimeout(function () { b.textContent = old; }, 1600);
      };
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(url).then(done, done);
      } else {
        var ta = document.createElement('textarea');
        ta.value = url; document.body.appendChild(ta); ta.select();
        try { document.execCommand('copy'); } catch (e) {}
        document.body.removeChild(ta); done();
      }
    });
  });
})();
"""

# লেখার স্টুডিও — লেখা বাড়লে ঘর নিজে বড় হয়, নিচে শব্দ-সংখ্যা (Ghost/Substack ধাঁচ)।
WRITE_JS = r"""
function studioInit() {
  var ta = document.querySelector('.card.studio textarea');
  var wc = document.getElementById('wordCount');
  if (!ta) return;
  function grow() { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 'px'; }
  function count() {
    if (!wc) return;
    var w = ta.value.trim().split(/\s+/).filter(Boolean).length;
    wc.textContent = String(w).replace(/\d/g, function(d) { return '০১২৩৪৫৬৭৮৯'[+d]; }) + ' শব্দ';
  }
  ta.addEventListener('input', function() { grow(); count(); });
  grow(); count();
  // খসড়া অটোসেভ — এই ব্রাউজারেই (localStorage) সত্যিই সেভ হলেই
  // "সেভ হয়েছে" দেখায়; প্রকাশ/জমা দিলে খসড়া মুছে যায়।
  var form = ta.closest('form');
  var note = document.getElementById('studioSaveNote');
  if (!form) return;
  var key = 'shobder-shohor-draft:' + location.pathname;
  var fields = form.querySelectorAll(
    'input[name=title], select[name=genre], input[name=chapter_title],'
    + ' textarea[name=chapter_text], input[name=text]');
  try {
    var saved = JSON.parse(localStorage.getItem(key) || 'null');
    if (saved) fields.forEach(function (f) {
      if (!f.value && saved[f.name]) f.value = saved[f.name];
    });
    grow(); count();
    fields.forEach(function (f) {
      f.dispatchEvent(new Event('input', { bubbles: true }));
    });
  } catch (e) {}
  var timer = null;
  function saveDraft() {
    var data = {};
    fields.forEach(function (f) { data[f.name] = f.value; });
    try {
      localStorage.setItem(key, JSON.stringify(data));
      if (note) note.textContent = 'সেভ হয়েছে';
    } catch (e) {
      if (note) note.textContent = '';
    }
  }
  fields.forEach(function (f) {
    f.addEventListener('input', function () {
      if (note) note.textContent = '';
      clearTimeout(timer); timer = setTimeout(saveDraft, 600);
    });
    f.addEventListener('change', saveDraft);
  });
  form.addEventListener('submit', function () {
    try { localStorage.removeItem(key); } catch (e) {}
  });
}
document.addEventListener('DOMContentLoaded', studioInit);
"""

# কভার প্রিভিউ — ফিডের গল্প যেমন দেখাবে, ঠিক তেমন: কভার, নাম, লেখক,
# তারপর গল্পের লেখার শুরু (বাইলাইন বাদে, বহমান অনুচ্ছেদে);
# "আরও পড়ুন"-এ চাপ দিলে পুরো লেখা খোলে।
# টাইপ করলেই লাইভ আপডেট হয়; ছবি বদলানো/সরানোও সঙ্গে সঙ্গে দেখা যায়।
COVER_JS = r"""
function cvBylineSplit(text) {
  var lines = (text || '').split(/\n/);
  var i = 0;
  while (i < lines.length && !lines[i].trim()) i++;
  function isByline(s) {
    if (s.indexOf('লেখা:') === 0) return true;
    if (s.indexOf('❌') === 0 || s.indexOf('⛔') === 0) return true;
    if (s.indexOf('পর্ব') === 0 && s.indexOf(':') !== -1) {
      var rest = s.slice(4).replace(/^[\s-]*/, '');
      if (rest && '০১২৩৪৫৬৭৮৯0123456789'.indexOf(rest[0]) !== -1) return true;
    }
    return false;
  }
  var by = [];
  while (i < lines.length && by.length < 6) {
    var s = lines[i].trim();
    if (!s || !isByline(s)) break;
    by.push(s); i++;
  }
  return { byline: by, rest: lines.slice(i) };
}
function cvParagraphs(text) {
  var rest = cvBylineSplit(text).rest;
  var paras = [], cur = [];
  rest.forEach(function(l) {
    var s = l.trim();
    if (s) cur.push(s);
    else if (cur.length) { paras.push(cur.join(' ')); cur = []; }
  });
  if (cur.length) paras.push(cur.join(' '));
  return paras;
}
/* প্রিভিউর লাইন-নিয়ম — ফিডের মতোই: প্রতি লাইনে ~৩৯ বাংলা অক্ষর
   (অক্ষরই শুধু — স্পেস, আকার-রসিকার, বিরামচিহ্ন গোনায় ধরে না);
   ২য় লাইনে দুই শব্দের ফাঁকা + "আরও পড়ুন"-এর জায়গা রাখা হয়। */
function cvLetters(s) {
  return String(s || '').replace(/[\s\u0964\u0965,.;:!?'"\u201c\u201d\u2018\u2019\u2014\u2013\-()\[\]{}]/g, '').replace(/[\u09be-\u09cc\u0981-\u0983\u09bc\u09cd\u200c\u200d]/g, '').length;
}
function cvTwoLines(text) {
  var paras = cvParagraphs(text);
  var lines = [], cur = '', curN = 0, more = false;
  function target(idx) { return idx === 0 ? 39 : 24; }
  for (var pi = 0; pi < paras.length && !more; pi++) {
    var words = paras[pi].split(/\s+/).filter(Boolean);
    for (var wi = 0; wi < words.length; wi++) {
      var w = words[wi], wl = cvLetters(w);
      if (cur && curN + wl > target(lines.length)) {
        lines.push(cur); cur = ''; curN = 0;
        if (lines.length === 2) { more = true; break; }
      }
      cur = cur ? cur + ' ' + w : w;
      curN += wl;
    }
    if (more) break;
    if (pi < paras.length - 1 && cur) {
      lines.push(cur); cur = ''; curN = 0;
      if (lines.length === 2) { more = true; break; }
    }
  }
  if (cur) lines.push(cur);
  return { lines: lines.slice(0, 2), hasMore: more };
}
function cvExcerpt(text) {
  var r = cvTwoLines(text);
  return { text: r.lines.join('\n'), hasMore: r.hasMore };
}
function coverPreviewInit() {
  var pv = document.getElementById('cvPreview');
  if (!pv) return;
  var file = document.getElementById('coverFile');
  var rmFlag = document.getElementById('coverRemove');
  var picked = document.getElementById('coverPicked');
  var thumb = document.getElementById('coverThumb');
  var nameEl = document.getElementById('coverName');
  var rmBtn = document.getElementById('coverRemoveBtn');
  var img = document.getElementById('cvImg');
  var titleEl = document.getElementById('cvTitle');
  var metaEl = document.getElementById('cvMeta');
  var textEl = document.getElementById('cvExcerpt');
  var fullEl = document.getElementById('cvFull');
  var moreBtn = document.getElementById('cvMore');
  var baseCover = pv.getAttribute('data-cover') || '';
  var expanded = false;
  function fullText() {
    var ta = document.getElementById('chapterText');
    if (ta) return ta.value;
    var h = document.getElementById('cvFullText');
    return h ? h.textContent : '';
  }
  function currentSrc() {
    if (window._cvFileSrc) return window._cvFileSrc;
    if (rmFlag && rmFlag.value === '1') return '';
    return baseCover;
  }
  function showMedia(src) {
    if (!img) return;
    if (src) {
      img.onerror = function() { img.style.display = 'none'; };
      img.src = src; img.style.display = 'block';
    } else {
      img.removeAttribute('src'); img.style.display = 'none';
    }
  }
  function update() {
    var t = document.getElementById('storyTitle');
    var a = document.getElementById('storyAuthor');
    var g = document.getElementById('storyGenre');
    var title = t ? t.value.trim() : '';
    var author = a ? a.value.trim() : '';
    var genre = g ? g.value.trim() : '';
    if (titleEl) {
      titleEl.textContent = title || 'গল্পের নাম';
      titleEl.classList.toggle('cv-ph', !title);
    }
    if (metaEl) metaEl.textContent = [author, genre].filter(Boolean).join(' • ') || 'লেখক';
    var text = fullText();
    var ex = cvExcerpt(text);
    var hasText = !!ex.text;
    if (textEl) { textEl.textContent = ex.text; textEl.style.display = (hasText && !expanded) ? '' : 'none'; }
    if (fullEl) {
      fullEl.innerHTML = '';
      cvParagraphs(text).forEach(function(p) {
        var pel = document.createElement('p');
        pel.textContent = p;
        fullEl.appendChild(pel);
      });
      fullEl.style.display = (hasText && expanded) ? '' : 'none';
    }
    var longer = ex.hasMore;
    if (moreBtn) {
      moreBtn.style.display = (hasText && longer) ? '' : 'none';
      moreBtn.textContent = expanded ? 'কম দেখুন' : 'আরও পড়ুন';
    }
    showMedia(currentSrc());
    var cb = document.getElementById('coverCropBtn');
    if (cb) cb.style.display = (window._cvFileSrc || baseCover) ? 'flex' : 'none';
  }
  function pickFile(f) {
    if (!f) {
      window._cvFileSrc = '';
      if (picked) picked.style.display = 'none';
      if (file) file.value = '';
      update();
      return;
    }
    if (rmFlag) rmFlag.value = '0';
    baseCover = '';
    if (nameEl) nameEl.textContent = f.name;
    if (picked) picked.style.display = 'flex';
    var r = new FileReader();
    r.onload = function(ev) {
      window._cvFileSrc = ev.target.result;
      if (thumb) { thumb.src = ev.target.result; thumb.style.display = 'block'; }
      showMedia(ev.target.result);
      update();
    };
    r.readAsDataURL(f);
  }
  ['storyTitle', 'storyAuthor', 'storyGenre', 'chapterText'].forEach(function(id) {
    var el = document.getElementById(id);
    if (el) el.addEventListener('input', update);
    if (el) el.addEventListener('change', update);
  });
  if (file) file.addEventListener('change', function(e) { pickFile(e.target.files[0]); });
  if (moreBtn) moreBtn.addEventListener('click', function() { expanded = !expanded; update(); });
  if (rmBtn) rmBtn.addEventListener('click', function() {
    if (rmFlag) rmFlag.value = '1';
    baseCover = '';
    pickFile(null);
  });
  update();
}
document.addEventListener('DOMContentLoaded', coverPreviewInit);
"""

# বিজ্ঞাপন কম্পোজারের লাইভ প্রিভিউ — ফিডে যেমন দেখাবে, ঠিক তেমন।
# প্রিভিউ শুধু দেখায়, কোথাও যায় না; বোতামে সবসময় বেছে নেওয়া
# ধরনটাই থাকে (WhatsApp / Facebook / Call Now / Visit Website)।
ADS_PREVIEW_JS = """
function bn(n) { return String(n).replace(/\\d/g, function(d) { return '০১২৩৪৫৬৭৮৯'[+d]; }); }
function pvSetCount(id, len, max) {
  var el = document.getElementById(id);
  if (!el) return;
  el.textContent = bn(len) + ' / ' + bn(max);
  el.classList.toggle('over', len > max);
}
function pvSetText(id, val, fallback, isPh) {
  var el = document.getElementById(id);
  if (!el) return;
  el.textContent = val || fallback;
  el.classList.toggle('ph', !!isPh);
}
function pvShowMedia(src) {
  var img = document.getElementById('pvImg');
  var ph = document.getElementById('pvPh');
  if (!img || !ph) return;
  if (src) {
    img.src = src; img.style.display = 'block'; ph.style.display = 'none';
  } else {
    img.style.display = 'none'; ph.style.display = 'flex';
  }
}
function pvAmt() {
  var d = document.getElementById('adDays');
  var a = document.getElementById('adAmt');
  if (!d || !a) return;
  var days = parseInt(d.value, 10);
  if (!days || days < 0) days = 0;
  if (days > 365) days = 365;
  a.textContent = 'মোট ৳' + bn(days * 10);
}
function pvUpdate() {
  var t = document.getElementById('adTitle');
  var x = document.getElementById('adText');
  var l = document.getElementById('adLink');
  var title = t ? t.value.trim() : '';
  var text = x ? x.value.trim() : '';
  var link = l ? l.value.trim() : '';
  pvSetCount('titleCount', t ? t.value.length : 0, 60);
  pvSetCount('textCount', x ? x.value.length : 0, 90);
  pvSetText('pvTitle', title, 'শিরোনাম লিখুন', !title);
  pvSetText('pvText', text, 'এক লাইনে বিজ্ঞাপনের কথা লিখুন', !text);
  var bt = document.getElementById('adBtnType');
  var chosen = bt ? bt.value : 'website';
  var cta = document.getElementById('pvCta');
  if (cta) cta.innerHTML = adCtaHtml(link, chosen);
  if (!window._pvFileSrc) pvShowMedia('');
}
function pvPickFile(f) {
  var picked = document.getElementById('mediaPicked');
  var thumb = document.getElementById('mediaThumb');
  var nameEl = document.getElementById('mediaName');
  var cb = document.getElementById('adCropBtn');
  if (cb) cb.style.display = f ? 'flex' : 'none';
  if (!f) {
    window._pvFileSrc = '';
    if (picked) picked.style.display = 'none';
    pvUpdate();
    return;
  }
  if (nameEl) nameEl.textContent = f.name;
  if (picked) picked.style.display = 'flex';
  var r = new FileReader();
  r.onload = function(ev) {
    window._pvFileSrc = ev.target.result;
    if (thumb) { thumb.src = ev.target.result; thumb.style.display = 'block'; }
    pvShowMedia(ev.target.result);
    pvUpdate();
  };
  r.readAsDataURL(f);
}
function pvInit() {
  var ids = ['adTitle', 'adText', 'adLink'];
  ids.forEach(function(id) {
    var el = document.getElementById(id);
    if (el) el.addEventListener('input', pvUpdate);
  });
  var bt = document.getElementById('adBtnType');
  var lk = document.getElementById('adLink');
  if (bt) bt.addEventListener('change', function() {
    if (lk) lk.placeholder = AD_LINK_HINTS[bt.value] || 'https://…';
    pvUpdate();
  });
  var media = document.getElementById('adMedia');
  if (media) media.addEventListener('change', function(e) {
    pvPickFile(e.target.files[0]);
  });
  var drop = document.getElementById('fileDrop');
  if (drop && media) {
    ['dragenter', 'dragover'].forEach(function(ev) {
      drop.addEventListener(ev, function(e) { e.preventDefault(); drop.classList.add('drag'); });
    });
    ['dragleave', 'drop'].forEach(function(ev) {
      drop.addEventListener(ev, function(e) { e.preventDefault(); drop.classList.remove('drag'); });
    });
    drop.addEventListener('drop', function(e) {
      var f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
      if (f) { media.files = e.dataTransfer.files; pvPickFile(f); }
    });
  }
  var rm = document.getElementById('mediaRemove');
  if (rm) rm.addEventListener('click', function() {
    if (media) media.value = '';
    pvPickFile(null);
  });
  var dd = document.getElementById('adDays');
  if (dd) dd.addEventListener('input', pvAmt);
  pvAmt();
  pvUpdate();
}
document.addEventListener('DOMContentLoaded', pvInit);
"""


# বুকিং ফর্মের লাইভ প্রিভিউ — ফিডে বিজ্ঞাপন যেমন দেখাবে, ঠিক তেমন:
# উপরে ছবি, এক লাইনে লেখা, পরিষ্কার বোতাম। ADS_PREVIEW_JS-এর একই
# ধাঁচ, শুধু বুকিং ফর্মের ঘরগুলোর সঙ্গে বাঁধা।
BOOK_PREVIEW_JS = """
function bkSetText(id, val, fallback) {
  var el = document.getElementById(id);
  if (!el) return;
  el.textContent = val || fallback;
  el.classList.toggle('ph', !val);
}
function bkShowMedia(src) {
  var img = document.getElementById('bkPvImg');
  var ph = document.getElementById('bkPvPh');
  if (!img || !ph) return;
  if (src) {
    img.src = src; img.style.display = 'block'; ph.style.display = 'none';
  } else {
    img.style.display = 'none'; ph.style.display = 'flex';
  }
}
function bkBn(n) { return String(n).replace(/\\d/g, function(d) { return '০১২৩৪৫৬৭৮৯'[+d]; }); }
function bkAmt() {
  var d = document.getElementById('bkDays');
  var a = document.getElementById('bkAmt');
  if (!d || !a) return;
  var days = parseInt(d.value, 10);
  if (!days || days < 1) days = 1;
  if (days > 365) days = 365;
  a.textContent = 'মোট ৳' + bkBn(days * 10);
}
function bkUpdate() {
  var t = document.getElementById('bkTitle');
  var x = document.getElementById('bkText');
  var l = document.getElementById('bkLink');
  var title = t ? t.value.trim() : '';
  var text = x ? x.value.trim() : '';
  var link = l ? l.value.trim() : '';
  bkSetText('bkPvTitle', title, 'শিরোনাম লিখুন');
  bkSetText('bkPvText', text, 'এক লাইনে বিজ্ঞাপনের কথা লিখুন');
  var bt = document.getElementById('bkType');
  var chosen = bt ? bt.value : 'website';
  var cta = document.getElementById('bkPvCta');
  if (cta) cta.innerHTML = adCtaHtml(link, chosen);
  if (!window._bkFileSrc) bkShowMedia('');
}
function bkPickFile(f) {
  var picked = document.getElementById('bkPicked');
  var thumb = document.getElementById('bkThumb');
  var nameEl = document.getElementById('bkFileName');
  var cb = document.getElementById('bkCropBtn');
  if (cb) cb.style.display = f ? 'flex' : 'none';
  if (!f) {
    window._bkFileSrc = '';
    if (picked) picked.style.display = 'none';
    bkUpdate();
    return;
  }
  if (nameEl) nameEl.textContent = f.name;
  if (picked) picked.style.display = 'flex';
  var r = new FileReader();
  r.onload = function(ev) {
    window._bkFileSrc = ev.target.result;
    if (thumb) { thumb.src = ev.target.result; thumb.style.display = 'block'; }
    bkShowMedia(ev.target.result);
    bkUpdate();
  };
  r.readAsDataURL(f);
}
function bkInit() {
  ['bkTitle', 'bkText', 'bkLink'].forEach(function(id) {
    var el = document.getElementById(id);
    if (el) el.addEventListener('input', bkUpdate);
  });
  var bt = document.getElementById('bkType');
  var lk = document.getElementById('bkLink');
  if (bt) bt.addEventListener('change', function() {
    if (lk) lk.placeholder = AD_LINK_HINTS[bt.value] || 'https://…';
    bkUpdate();
  });
  var media = document.getElementById('bkMedia');
  if (media) media.addEventListener('change', function(e) {
    bkPickFile(e.target.files[0]);
  });
  var drop = document.getElementById('bkFileDrop');
  if (drop && media) {
    ['dragenter', 'dragover'].forEach(function(ev) {
      drop.addEventListener(ev, function(e) { e.preventDefault(); drop.classList.add('drag'); });
    });
    ['dragleave', 'drop'].forEach(function(ev) {
      drop.addEventListener(ev, function(e) { e.preventDefault(); drop.classList.remove('drag'); });
    });
    drop.addEventListener('drop', function(e) {
      var f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
      if (f) { media.files = e.dataTransfer.files; bkPickFile(f); }
    });
  }
  var rm = document.getElementById('bkRemove');
  if (rm) rm.addEventListener('click', function() {
    if (media) media.value = '';
    bkPickFile(null);
  });
  var dd = document.getElementById('bkDays');
  if (dd) dd.addEventListener('input', bkAmt);
  bkAmt();
  bkUpdate();
}
document.addEventListener('DOMContentLoaded', bkInit);
"""


# প্রিভিউয়ের বোতাম-আইকন (JS-এর জন্য) — একই আসল লোগোর আকৃতি, currentColor
# দিয়ে আঁকা, তাই বোতামের গোলাপি রং নেয়; ব্র্যান্ডের নিজের রং কখনো নয়।
AD_ICONS_JS = """
var AD_ICONS = {
  whatsapp: '<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M17.472 14.382c-.297-.149-1.758-.867-2.03-.967-.273-.099-.471-.148-.67.15-.197.297-.767.966-.94 1.164-.173.199-.347.223-.644.075-.297-.15-1.255-.463-2.39-1.475-.883-.788-1.48-1.761-1.653-2.059-.173-.297-.018-.458.13-.606.134-.133.298-.347.446-.52.149-.174.198-.298.298-.497.099-.198.05-.371-.025-.52-.075-.149-.669-1.612-.916-2.207-.242-.579-.487-.5-.669-.51-.173-.008-.371-.01-.57-.01-.198 0-.52.074-.792.372-.272.297-1.04 1.016-1.04 2.479 0 1.462 1.065 2.875 1.213 3.074.149.198 2.096 3.2 5.077 4.487.709.306 1.262.489 1.694.625.712.227 1.36.195 1.871.118.571-.085 1.758-.719 2.006-1.413.248-.694.248-1.289.173-1.413-.074-.124-.272-.198-.57-.347m-5.421 7.403h-.004a9.87 9.87 0 01-5.031-1.378l-.361-.214-3.741.982.998-3.648-.235-.374a9.86 9.86 0 01-1.51-5.26c.001-5.45 4.436-9.884 9.888-9.884 2.64 0 5.122 1.03 6.988 2.898a9.825 9.825 0 012.893 6.994c-.003 5.45-4.437 9.884-9.885 9.884m8.413-18.297A11.815 11.815 0 0012.05 0C5.495 0 .16 5.335.157 11.892c0 2.096.547 4.142 1.588 5.945L.057 24l6.305-1.654a11.882 11.882 0 005.683 1.448h.005c6.554 0 11.89-5.335 11.893-11.893a11.821 11.821 0 00-3.48-8.413Z"/></svg>',
  facebook: '<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M24 12.073c0-6.627-5.373-12-12-12s-12 5.373-12 12c0 5.99 4.388 10.954 10.125 11.854v-8.385H7.078v-3.47h3.047V9.43c0-3.007 1.792-4.669 4.533-4.669 1.312 0 2.686.235 2.686.235v2.953H15.83c-1.491 0-1.956.925-1.956 1.874v2.25h3.328l-.532 3.47h-2.796v8.385C19.612 23.027 24 18.062 24 12.073z"/></svg>',
  call: '<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M6.62 10.79c1.44 2.83 3.76 5.14 6.59 6.59l2.2-2.2c.27-.27.67-.36 1.02-.24 1.12.37 2.33.57 3.57.57.55 0 1 .45 1 1V20c0 .55-.45 1-1 1-9.39 0-17-7.61-17-17 0-.55.45-1 1-1h3.5c.55 0 1 .45 1 1 0 1.25.2 2.45.57 3.57.11.35.03.74-.25 1.02l-2.2 2.2z"/></svg>',
  website: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" aria-hidden="true"><circle cx="12" cy="12" r="9"/><path d="M3 12h18M12 3c2.5 2.6 3.9 5.7 3.9 9s-1.4 6.4-3.9 9c-2.5-2.6-3.9-5.7-3.9-9S9.5 5.6 12 3z"/></svg>'
};
var AD_LABELS = {whatsapp: 'WhatsApp', facebook: 'Facebook', call: 'Call Now', website: 'Visit Website'};
var AD_LINK_HINTS = {whatsapp: '01XXXXXXXXX \\u09ac\\u09be wa.me/\\u2026', facebook: 'https://facebook.com/\\u2026', call: '01XXXXXXXXX', website: 'https://\\u2026'};
function adButtonType(link) {
  var l = (link || '').toLowerCase();
  if (l.indexOf('wa.me') !== -1 || l.indexOf('api.whatsapp.com') !== -1) return 'whatsapp';
  if (l.indexOf('tel:') === 0) return 'call';
  if (l.indexOf('facebook.com') !== -1 || l.indexOf('fb.com') !== -1 || l.indexOf('fb.watch') !== -1) return 'facebook';
  return 'website';
}
function adIsDigits(s) {
  var d = (s || '').replace(/[+\\s\\-()]/g, '');
  return /^\\d{7,}$/.test(d) ? d : '';
}
function adNormLink(link, type) {
  link = (link || '').trim();
  if (!link) return '';
  var d = adIsDigits(link);
  if (type === 'whatsapp' && d) return 'https://wa.me/' + d;
  if (type === 'call' && d) return 'tel:+' + d;
  if (link.indexOf('://') === -1 && link.charAt(0) !== '/') return 'https://' + link;
  return link;
}
function adEffType(link, chosen) {
  if (!link || adIsDigits(link)) return chosen || 'website';
  return adButtonType(link);
}
function adCtaHtml(link, chosen) {
  var t = adEffType(link, chosen);
  return (AD_ICONS[t] || '') + '<span>' + AD_LABELS[t] + '</span>';
}
"""


# CORS — গেটওয়ে (অন্য অরিজিন) যাতে /api/ads ও /health পড়তে পারে।
@app.after_request
def add_cors_headers(response):
    response.headers["Access-Control-Allow-Origin"] = "*"
    response.headers["Access-Control-Allow-Headers"] = "Content-Type"
    response.headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS"
    return response


# ক্যাশ — পাবলিক GET API-তে ছোট মেয়াদি ক্যাশ (দ্রুত লোড), বাকি সব no-store।
# /api/stories বদলায় শুধু গল্প বদলালে; ৬০ সেকেন্ডের ক্যাশে নতুন গল্প/
# কমেন্ট/লাইক এক মিনিটের মধ্যেই দেখা যায়, আর গেটওয়ে নিজেও ৫ মিনিটের
# ক্যাশে পেছনে তাজা করে নেয়। /api/stories/<id>/reactions লগইন-নির্ভর
# (যে দেখতে পারে শুধু সেই দেখে), তাই ওটা কখনো পাবলিক ক্যাশ হয় না।
# POST কখনো ক্যাশ হয় না; লগইন করা পাতা (HTML), /login, /health-ও ক্যাশ
# হয় না — নইলে লগআউটের পর পুরনো পাতা বা ভুল তথ্য দেখাত।
_PUBLIC_API_CACHE = {
    "api_stories": "public, max-age=60, stale-while-revalidate=120",
    "api_writers": "public, max-age=120, stale-while-revalidate=300",
    "api_ads": "public, max-age=60, stale-while-revalidate=120",
}


@app.after_request
def add_cache_headers(response):
    if request.method == "GET" and request.endpoint in _PUBLIC_API_CACHE:
        response.headers["Cache-Control"] = _PUBLIC_API_CACHE[request.endpoint]
    elif request.endpoint in ("static", "uploaded_file"):
        pass  # Flask-এর নিজের ক্যাশ হেডারই থাকে
    else:
        response.headers["Cache-Control"] = "no-store"
    return response


@app.before_request
def handle_preflight():
    if request.method == "OPTIONS":
        return ("", 204)


# লগইন ছাড়া ড্যাশবোর্ডের কোনো পাতা খোলে না। খোলা থাকে শুধু: লগইন,
# লগআউট, স্বাস্থ্য-পরীক্ষা, বিজ্ঞাপনের API (গেটওয়ে পড়ে), আপলোড করা
# ছবি, বিজ্ঞাপন বুক করার ফর্ম (/advertise — বিজ্ঞাপনদাতারা লগইন
# ছাড়াই বুক করেন), আর লেখক হওয়ার আবেদন (/join — লেখক নিজে ফর্ম
# পূরণ করেন, অ্যাডমিন অনুমোদন দিলে অ্যাকাউন্ট হয়)।
_PUBLIC_ENDPOINTS = {"health", "api_ads", "api_stories", "api_story_view",
                    "api_writers",
                    "api_letters", "api_donations_create", "api_writer_donate",
                    "api_writer_by_name",
                    # গেটওয়ে থেকে পাঠকের মন্তব্য — নাম-মাত্র, অ্যাকাউন্ট
                    # ছাড়া (api_story_comment-এর ডকস্ট্রিং দেখো)।
                    "api_story_comment",
                    # গেটওয়ে থেকে পাঠকের প্রতিক্রিয়া — নাম-মাত্র,
                    # অ্যাকাউন্ট ছাড়া।
                    "api_story_react",
                    "uploaded_file", "advertise",
                    "join", "login", "logout", "static"}


@app.before_request
def require_login():
    if request.endpoint in _PUBLIC_ENDPOINTS or request.endpoint is None:
        return None
    if not session_user():
        if request.path.startswith("/api/"):
            return jsonify({"error": "login required"}), 401
        return redirect(url_for("login", next=request.path))
    return None


# ---------------------------------------------------------------------------
# রুট
# ---------------------------------------------------------------------------
@app.route("/health")
def health():
    return jsonify({"status": "ok"})


@app.route("/admin/backup-now", methods=["POST"])
@admin_required
def admin_backup_now():
    """ডিপ্লয়ের আগে হাতে ব্যাকআপ সিংক চালানো — Luna প্রতিবার GitHub-এ
    ওঠানোর আগে এটা ডাকে। ফেরত: ok / synced / skipped_reason / counts।"""
    return jsonify(backup_sync_to_turso())


@app.route("/login", methods=["GET", "POST"])
def login():
    """একটাই লগইন পাতা — অ্যাডমিন ও লেখক দুজনেই এখানে নিজের ইমেইল +
    পাসওয়ার্ড দিয়ে ঢোকে। লেখক ঢুকলে শুধু নিজের সীমিত জায়গায় যায়।"""
    if session_user():
        return redirect(url_for("home"))
    username = ""
    login_err = ""
    login_unavailable = False
    if request.method == "POST":
        username = (request.form.get("username") or "").strip()
        password = request.form.get("password") or ""
        email_l = username.lower()
        # লগইন যাচাই — দুই শাখাই চেষ্টা হয়, ভূমিকা মেলে পাসওয়ার্ড
        # যার, তার। শুধু ইমেইল মিলিয়ে এক শাখায় আটকে থাকলে একটাই
        # ভুল সেটিং (যেমন অ্যাডমিন ইমেইলে লেখকের ইমেইল বসে গেলে)
        # অ্যাডমিন ও লেখক — দুজনের লগইনই একসঙ্গে ভেঙে দিত।
        # ভুল পাসওয়ার্ড দুই শাখাতেই ব্যর্থ হয়, তাই ভূমিকা গুলিয়ে
        # যাওয়ার সুযোগ নেই।
        # Turso মাঝে মাঝে সাড়া দেয় না — তখন ডেটা পাওয়া যায়নি বলে
        # নরম বার্তা দেখাও, ভুল পাসওয়ার্ড বলে নয়। একবার আবার চেষ্টা
        # করে (১ সেকেন্ড থেমে) তারপর হার মানো।
        for _login_try in (1, 2):
            try:
                if email_l == admin_email().lower() or email_l == ADMIN_USERNAME.lower():
                    # অ্যাডমিন ইমেইল (প্যানেলে বদলানো বা ডিফল্ট) — অ্যাডমিন
                    # যাচাই আগে।
                    if _admin_password_ok(password):
                        session.clear()
                        session["user_id"] = "admin"
                        session["role"] = "admin"
                        session["user_email"] = username
                        session["writer_name"] = "অ্যাডমিন"
                        try:
                            _d = load_data()
                            session["writer_photo"] = (_d.get("settings", {}).get("admin_photo") or "")
                        except Exception:
                            session["writer_photo"] = ""
                        session.permanent = True
                        return redirect(request.args.get("next") or url_for("home"))
                    app.logger.warning("লগইন ব্যর্থ: অ্যাডমিন শাখা")
                try:
                    data = load_data()
                except DataUnavailable:
                    raise
                except Exception:
                    data = None
                u = find_user(data, username) if data else None
                _pw_ok = False
                if u and u.get("active", True) and u.get("password_hash"):
                    try:
                        _pw_ok = check_password_hash(u["password_hash"], password)
                    except (ValueError, TypeError):
                        _pw_ok = False
                if _pw_ok:
                    session.clear()
                    session["user_id"] = u["id"]
                    session["role"] = "writer"
                    session["user_email"] = username
                    session["writer_name"] = u.get("name", "")
                    session["writer_photo"] = u.get("photo", "")
                    session.permanent = True
                    return redirect(request.args.get("next") or url_for("home"))
                if u is None:
                    app.logger.warning("লগইন ব্যর্থ: লেখক খুঁজে পাওয়া যায়নি")
                elif not u.get("active", True):
                    app.logger.warning("লগইন ব্যর্থ: লেখক নিষ্ক্রিয়")
                else:
                    app.logger.warning("লগইন ব্যর্থ: লেখকের পাসওয়ার্ড মেলেনি")
                login_err = "ইমেইল বা পাসওয়ার্ড ঠিক নয়"
                break
            except DataUnavailable:
                app.logger.warning("লগইন: ডেটা পাওয়া যায়নি (চেষ্টা %s)", _login_try)
                if _login_try == 2:
                    login_err = "একটু পরে আবার চেষ্টা করো"
                    login_unavailable = True
                    break
                time.sleep(1)
    nxt = request.args.get("next") or ""
    body = f"""
<div class="card login-card">
  <div class="login-mark">শ</div>
  <h2>লগইন</h2>
  <form method="post" action="/login{"?next=" + quote(nxt, safe="") if nxt else ""}">
    <label>ইমেইল</label>
    <input type="email" name="username" placeholder="ইমেইল" required autocomplete="username" autocapitalize="none" autocorrect="off" spellcheck="false" value="{escape(username)}">
    <label>পাসওয়ার্ড</label>
    <input type="password" name="password" placeholder="পাসওয়ার্ড" required autocomplete="current-password" autocapitalize="none" autocorrect="off" spellcheck="false">
    {f'<p class="login-err">{escape(login_err)}</p>' if login_err else ''}
    <button type="submit" class="btn-solid" style="width:100%">ঢুকুন</button>
  </form>
  <p class="empty" style="margin-top:18px">লেখক হতে চান? <a href="/join">আবেদন করুন</a></p>
</div>
"""
    if login_unavailable:
        return page("লগইন", "/login", body, bare=True), 503
    return page("লগইন", "/login", body, bare=True)


@app.route("/logout")
def logout():
    session.clear()
    flash("লগআউট হয়েছে")
    return redirect(url_for("login"))


def _writer_role(gender):
    """লিঙ্গ অনুযায়ী লেখক/লেখিকা — না দিলে খালি।"""
    g = (gender or "").strip()
    if g == "মহিলা":
        return "লেখিকা"
    if g == "পুরুষ":
        return "লেখক"
    return ""


_BN_DIGITS = str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789")


def _norm_digits(v):
    """বাংলা সংখ্যাও ইংরেজি করে শুধু সংখ্যাগুলো রাখে।"""
    return "".join(ch for ch in (v or "").translate(_BN_DIGITS) if ch.isdigit())


def _valid_nid(v):
    """NID: ১০ (স্মার্ট), ১৩ (পুরনো) বা ১৭ (জন্ম সালসহ পুরনো) সংখ্যা।"""
    d = _norm_digits(v)
    return d if len(d) in (10, 13, 17) else ""


def _valid_mobile(v):
    """মোবাইল: ঠিক ১১ সংখ্যা, ০১ দিয়ে শুরু।"""
    d = _norm_digits(v)
    return d if len(d) == 11 and d.startswith("01") else ""


def _join_photo_field_html(err=""):
    """লেখক হোন ফর্মের ছবির বাক্স — ড্র্যাগ-ড্রপ বাক্স, বর্গাকার প্রিভিউ।
    ছবি বাছলেই বাক্সের নিচে "ক্রপ করুন" বোতাম আসে — চাপলে বর্গাকার
    ক্রপ খোলে, কাটা ছবিটাই জমা হয়। আপলোড ব্যর্থ হলে err দেখায়।"""
    err_html = f'<p class="err-msg">{escape(err)}</p>' if (err or "").strip() else ""
    return """
<div class="join-photo">
  <div class="join-photo-box" id="joinPhotoBox" role="button" tabindex="0" aria-label="ছবি যোগ করুন">
    <span class="join-photo-ph">
      <svg viewBox="0 0 24 24" width="28" height="28" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 16V4"/><path d="M6 10l6-6 6 6"/><path d="M4 20h16"/></svg>
      <small>ছবি এখানে টেনে এনে ছাড়ুন, অথবা</small>
      <span class="join-photo-pick">ছবি বেছে নিন</span>
    </span>
    <img id="joinPhotoPrev" alt="">
    <button type="button" class="join-photo-x" id="joinPhotoRemove" aria-label="ছবি সরান">×</button>
  </div>
  __ERR__
  <button type="button" class="crop-open-btn" id="joinCropBtn"><svg viewBox="0 0 24 24" width="15" height="15" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6 2v14a2 2 0 0 0 2 2h14"/><path d="M2 6h14a2 2 0 0 1 2 2v14"/></svg>ক্রপ করুন</button>
  <input type="file" id="joinPhotoFile" name="photo_file" accept="image/*,.heic,.heif" hidden>
</div>
<script>
(function () {
  var file = document.getElementById('joinPhotoFile');
  var box = document.getElementById('joinPhotoBox');
  var prev = document.getElementById('joinPhotoPrev');
  var rm = document.getElementById('joinPhotoRemove');
  if (!file || !box || !prev) return;
  function show(f) {
    if (!f) return;
    prev.src = URL.createObjectURL(f);
    box.classList.add('has-photo');
  }
  box.addEventListener('click', function (e) { if (e.target !== rm) file.click(); });
  box.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); file.click(); } });
  ['dragenter', 'dragover'].forEach(function (ev) { box.addEventListener(ev, function (e) { e.preventDefault(); box.classList.add('drag'); }); });
  ['dragleave', 'drop'].forEach(function (ev) { box.addEventListener(ev, function (e) { e.preventDefault(); box.classList.remove('drag'); }); });
  box.addEventListener('drop', function (e) {
    var f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    if (!f) return;
    var dt = new DataTransfer(); dt.items.add(f); file.files = dt.files; show(f);
  });
  file.addEventListener('change', function () { show(file.files && file.files[0]); });
  if (rm) rm.addEventListener('click', function (e) {
    e.preventDefault(); e.stopPropagation();
    file.value = ''; prev.src = ''; box.classList.remove('has-photo');
  });
  var cropBtn = document.getElementById('joinCropBtn');
  if (cropBtn) cropBtn.addEventListener('click', function (e) {
    e.preventDefault(); e.stopPropagation();
    var lib = window.__cropLib;
    if (lib && lib.cropBox) lib.cropBox(box.closest('.join-photo'));
  });
})();
</script>
""".replace("__ERR__", err_html)


def _join_form_html(values=None, errors=None):
    """আবেদন ফর্ম — ভুল হলে মানগুলো রেখেই লাল নির্দেশনা দেখায়।"""
    values = values or {}
    errors = errors or {}

    def v(k):
        return escape(values.get(k, ""))

    def err_cls(k):
        return ' class="field-err" aria-invalid="true"' if k in errors else ""

    def err_msg(k):
        return f'<p class="err-msg">{escape(errors[k])}</p>' if k in errors else ""

    gender = values.get("gender", "")

    def sel(val):
        return " selected" if gender == val else ""

    return f"""
<div class="card join-card" style="max-width:480px;margin:24px auto;padding:20px 22px 28px">
  <h2>লেখক হোন</h2>
  <form method="post" enctype="multipart/form-data" id="joinForm">
    <label>নাম</label>
    <input type="text" name="name" placeholder="আপনার নাম" value="{v("name")}" required{err_cls("name")}>
    {err_msg("name")}
    <label>লিঙ্গ</label>
    <select name="gender">
      <option value="">লিঙ্গ</option>
      <option value="মহিলা"{sel("মহিলা")}>মহিলা</option>
      <option value="পুরুষ"{sel("পুরুষ")}>পুরুষ</option>
      <option value="অন্যান্য"{sel("অন্যান্য")}>অন্যান্য</option>
    </select>
    <label>ছবি</label>
    {_join_photo_field_html(errors.get("photo", ""))}
    <label>ঠিকানা</label>
    <input type="text" name="address" placeholder="ঠিকানা" value="{v("address")}" required{err_cls("address")}>
    {err_msg("address")}
    <label>মোবাইল</label>
    <input type="text" name="mobile" placeholder="মোবাইল নম্বর" value="{v("mobile")}" required{err_cls("mobile")}>
    {err_msg("mobile")}
    <label>NID</label>
    <input type="text" name="nid" placeholder="NID নম্বর" value="{v("nid")}"{err_cls("nid")}>
    {err_msg("nid")}
    <label>নমুনা লেখা ১</label>
    <textarea name="sample1" placeholder="লেখার নমুনা…" required{err_cls("sample1")}>{v("sample1")}</textarea>
    {err_msg("sample1")}
    <label>নমুনা লেখা ২</label>
    <textarea name="sample2" placeholder="লেখার নমুনা…">{v("sample2")}</textarea>
    <label>ইমেইল (লগইন)</label>
    <input type="email" name="username" placeholder="ইমেইল" value="{v("username")}" required{err_cls("username")}>
    {err_msg("username")}
    <label>পাসওয়ার্ড</label>
    <input type="password" name="password" placeholder="নিজের পাসওয়ার্ড দিন" required autocomplete="new-password"{err_cls("password")}>
    {err_msg("password")}
    <div class="join-submit"><button type="submit" class="btn-solid" style="width:100%">আবেদন পাঠান</button></div>
  </form>
</div>
<script>{JOIN_JS}</script>
"""


@app.route("/join", methods=["GET", "POST"])
def join():
    """লেখক হওয়ার আবেদন — লগইন ছাড়াই খোলা। লেখক নিজে ফর্ম পূরণ করেন:
    নাম, লিঙ্গ, ঠিকানা, NID, মোবাইল, নমুনা লেখা, ছবি, লগইন ইমেইল আর
    নিজের পাসওয়ার্ড। জমা হলে শুধু আবেদন হয় — অ্যাডমিন অনুমোদন দিলে
    তবেই অ্যাকাউন্ট হয়, তার আগে লগইন হয় না। পাসওয়ার্ডের হ্যাশটাই
    শুধু জমা থাকে, আসল পাসওয়ার্ড কোথাও লেখা হয় না।"""
    if request.method == "POST":
        try:
            data = load_data()
        except Exception:
            flash("আবেদন জমা হয়নি, একটু পরে আবার চেষ্টা করো")
            return redirect(url_for("join"))
        name = (request.form.get("name") or "").strip()
        gender = (request.form.get("gender") or "").strip()
        username = (request.form.get("username") or "").strip().lower()
        password = request.form.get("password") or ""
        mobile = _valid_mobile(request.form.get("mobile") or "")
        # NID ঐচ্ছিক — খালি থাকলে চলবে (অ্যাডমিন পরে এডিট পেজে বসাবে);
        # দেওয়া থাকলেই শুধু ফরম্যাট (১০/১৩/১৭ সংখ্যা) যাচাই হয়।
        nid_raw = (request.form.get("nid") or "").strip()
        nid = _valid_nid(nid_raw)
        address = (request.form.get("address") or "").strip()
        sample1 = (request.form.get("sample1") or "").strip()
        sample2 = (request.form.get("sample2") or "").strip()
        # সব যাচাই একবারে — ভুলটা ফর্মের ভেতরেই, ঠিক সেই ঘরের নিচে
        # দেখানো হয় (ওপরে টোস্ট হিসেবে নয়), আর মানগুলোও হারায় না
        # (রিডাইরেক্ট নেই)। এক ঘর করে নয় — সব ভুল একসঙ্গে দেখায়, যাতে
        # সব ঘর ভরা থাকলেও বারবার ফেরত আসতে না হয়।
        values = {"name": name, "gender": gender, "username": username,
                  "mobile": request.form.get("mobile") or "",
                  "nid": request.form.get("nid") or "",
                  "address": address, "sample1": sample1,
                  "sample2": sample2}
        errors = {}
        if nid_raw and not nid:
            errors["nid"] = "NID ১০, ১৩ বা ১৭ সংখ্যার হতে হবে"
        if not mobile:
            errors["mobile"] = "মোবাইল ১১ সংখ্যার হতে হবে, ০১ দিয়ে শুরু"
        if not name:
            errors["name"] = "নাম লিখুন"
        if not address:
            errors["address"] = "ঠিকানা লিখুন"
        if not sample1:
            errors["sample1"] = "নমুনা লেখা ১ লিখুন"
        if "@" not in username:
            errors["username"] = "সঠিক ইমেইল দিন"
        if not password:
            errors["password"] = "পাসওয়ার্ড দিন"
        if not errors:
            # সব ঘর ভরা, তবু জমা হয়নি — ইমেইলটা আগেই নেওয়া।
            # কোন কারণে নেওয়া, সেটাই ইমেইল ঘরের নিচে বলা হয়।
            if find_user(data, username):
                errors["username"] = "এই ইমেইলের লেখক ইতিমধ্যে আছেন — নতুন আবেদন লাগবে না"
            elif username == admin_email().lower():
                errors["username"] = "এই ইমেইলটি ব্যবহার করা যাবে না — অন্য ইমেইল দিন"
            elif any((a.get("username") or "").lower() == username
                     for a in data.get("writer_applications", [])):
                errors["username"] = "এই ইমেইলে আবেদন ইতিমধ্যে জমা আছে — অনুমোদনের অপেক্ষায় আছে"
        if errors:
            return page("লেখক হোন", "", _join_form_html(values, errors), bare=True, back=("https://shobder-shohor.shantazakiya.workers.dev/", "হোম"))
        up, up_err = upload_to_cloudinary(request.files.get("photo_file"))
        # /join-এ ছবির লিংক ঘর নেই — শুধু আপলোড করা ছবিই নেওয়া হয়।
        # ছবি দিয়েও আপলোড না হলে কারণটা জানিয়ে মানগুলো রেখে ফর্মেই
        # ফেরত যাওয়া হয় — চুপচাপ খালি ছবিতে আবেদন জমা হয় না।
        if up_err and up_err != "no_file":
            # ছবির ভুল শুধু ছবির বাক্সের নিচে — ওপরে টোস্ট নয়।
            msg = _upload_error_message(up_err)
            values = {"name": name, "gender": gender, "username": username,
                      "mobile": request.form.get("mobile") or "",
                      "nid": request.form.get("nid") or "",
                      "address": address, "sample1": sample1,
                      "sample2": sample2}
            return page("লেখক হোন", "", _join_form_html(values, {"photo": msg}), bare=True, back=("https://shobder-shohor.shantazakiya.workers.dev/", "হোম"))
        photo = up or ""
        aid = data.get("next_application_id", 1)
        data.setdefault("writer_applications", []).append({
            "id": aid, "username": username, "name": name, "gender": gender,
            "photo": photo, "password_hash": generate_password_hash(password),
            "mobile": mobile, "nid": nid, "address": address,
            "samples": [s for s in (sample1, sample2) if s],
            "created": now_str(),
        })
        data["next_application_id"] = aid + 1
        try:
            save_data(data)
        except Exception:
            flash("আবেদন জমা হয়নি, একটু পরে আবার চেষ্টা করো")
            return redirect(url_for("join"))
        body = """
<div class="empty-hero confirm">
  <div class="eh-ic"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 12.5l5 5L20 6.5"/></svg></div>
  <h2>আবেদন পাঠানো হয়েছে</h2>
  <p>অ্যাডমিন অনুমোদন দিলে লগইন করতে পারবেন।</p>
  <a class="btn-solid" href="/login">লগইনে যান</a>
</div>
"""
        return page("লেখক হওয়ার আবেদন", "", body, bare=True, back=("https://shobder-shohor.shantazakiya.workers.dev/", "হোম"))
    return page("লেখক হোন", "", _join_form_html(), bare=True, back=("https://shobder-shohor.shantazakiya.workers.dev/", "হোম"))


def _writer_photo_html(u):
    """লেখকের ছবি থাকলে ছবি, না থাকলে নামের প্রথম অক্ষরের বৃত্ত।"""
    photo = (u.get("photo") or "").strip()
    name = (u.get("name") or "লেখক").strip() or "লেখক"
    if photo:
        return (f'<img class="avatar-img" src="{escape(photo)}" alt="" '
                f'onerror="this.style.display=\'none\';'
                f'this.nextElementSibling.style.display=\'inline-flex\'">'
                f'<span class="avatar" style="display:none;background:var(--rose)">'
                f'{escape(name[:1])}</span>')
    return avatar_cm(name)


def _photo_field_html(photo_url, name):
    """প্রোফাইল ছবির ক্ষেত্র — অ্যাভাটারে চাপ দিলে মেনু, সেখান থেকে
    গ্যালারি/ক্যামেরা → ক্রপ → Cloudinary। ছবির লিংক ঘর নেই কোথাও —
    শুধু আপলোড (লাইব্রেরি); ক্রপ করা ছবি photo_file-এ জমা হয়।"""
    photo = (photo_url or "").strip()
    initial = (name or "লেখক").strip()[:1] or "লেখক"
    img_style = "" if photo else ' style="display:none"'
    init_style = ' style="display:none"' if photo else ""
    return f"""
<div class="cropper" data-cropper data-photo="{escape(photo)}" data-initial="{escape(initial)}">
  <button type="button" class="crop-avatar" aria-label="প্রোফাইল ছবি বদলান">
    <img class="crop-avatar-img" src="{escape(photo)}" alt=""{img_style}>
    <span class="crop-avatar-initial"{init_style}>{escape(initial)}</span>
    <span class="crop-badge"><svg viewBox="0 0 24 24" width="14" height="14" fill="currentColor" aria-hidden="true"><path d="M4 7h3l2-2h6l2 2h3a1 1 0 0 1 1 1v11a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1V8a1 1 0 0 1 1-1z"/><circle cx="12" cy="13.5" r="3.5" fill="none" stroke="currentColor" stroke-width="1.6"/><circle cx="12" cy="13.5" r="1.4"/></svg></span>
  </button>
  <input type="hidden" name="remove_photo" value="">
  <input type="file" class="crop-file" name="photo_file" accept="image/*,.heic,.heif" hidden>
  <input type="file" class="crop-browse" accept="image/*,.heic,.heif" hidden>
  <input type="file" class="crop-cam" accept="image/*,.heic,.heif" capture="environment" hidden>
</div>
"""


def _edit_photo_field_html(photo_url):
    """এডিট পেজের ছবির বাক্স — /join ফর্মের ড্র্যাগ-ড্রপ বাক্সের মতোই,
    বর্গাকার প্রিভিউ; লেখকের এখনকার ছবিটা আগে থেকে দেখায়। ছবি থাকলে
    বাক্সের নিচে "ক্রপ করুন" বোতাম আসে — বর্গাকার ক্রপ খোলে, কাটা
    ছবিটাই জমা হয়। × চাপলে ছবি সরানোর নির্দেশ যায়।"""
    photo = (photo_url or "").strip()
    has = " has-photo" if photo else ""
    src = ' src="' + str(escape(photo)) + '"' if photo else ""
    return """
<div class="join-photo">
  <div class="join-photo-box__HAS__" id="editPhotoBox" role="button" tabindex="0" aria-label="ছবি বদলান">
    <span class="join-photo-ph">
      <svg viewBox="0 0 24 24" width="28" height="28" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 16V4"/><path d="M6 10l6-6 6 6"/><path d="M4 20h16"/></svg>
      <small>ছবি এখানে টেনে এনে ছাড়ুন, অথবা</small>
      <span class="join-photo-pick">ছবি বেছে নিন</span>
    </span>
    <img id="editPhotoPrev" alt=""__SRC__>
    <button type="button" class="join-photo-x" id="editPhotoRemove" aria-label="ছবি সরান">×</button>
  </div>
  <button type="button" class="crop-open-btn" id="editCropBtn"><svg viewBox="0 0 24 24" width="15" height="15" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6 2v14a2 2 0 0 0 2 2h14"/><path d="M2 6h14a2 2 0 0 1 2 2v14"/></svg>ক্রপ করুন</button>
  <input type="file" id="editPhotoFile" name="photo_file" accept="image/*,.heic,.heif" hidden>
  <input type="hidden" name="remove_photo" id="editRemovePhoto" value="">
</div>
<script>
(function () {
  var file = document.getElementById('editPhotoFile');
  var box = document.getElementById('editPhotoBox');
  var prev = document.getElementById('editPhotoPrev');
  var rm = document.getElementById('editPhotoRemove');
  var rem = document.getElementById('editRemovePhoto');
  if (!file || !box || !prev) return;
  function show(f) {
    if (!f) return;
    prev.src = URL.createObjectURL(f);
    box.classList.add('has-photo');
    if (rem) rem.value = '';
  }
  box.addEventListener('click', function (e) { if (e.target !== rm) file.click(); });
  box.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); file.click(); } });
  ['dragenter', 'dragover'].forEach(function (ev) { box.addEventListener(ev, function (e) { e.preventDefault(); box.classList.add('drag'); }); });
  ['dragleave', 'drop'].forEach(function (ev) { box.addEventListener(ev, function (e) { e.preventDefault(); box.classList.remove('drag'); }); });
  box.addEventListener('drop', function (e) {
    var f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    if (!f) return;
    var dt = new DataTransfer(); dt.items.add(f); file.files = dt.files; show(f);
  });
  file.addEventListener('change', function () { show(file.files && file.files[0]); });
  if (rm) rm.addEventListener('click', function (e) {
    e.preventDefault(); e.stopPropagation();
    file.value = ''; prev.src = ''; box.classList.remove('has-photo');
    if (rem) rem.value = '1';
  });
  var cropBtn = document.getElementById('editCropBtn');
  if (cropBtn) cropBtn.addEventListener('click', function (e) {
    e.preventDefault(); e.stopPropagation();
    var lib = window.__cropLib;
    if (lib && lib.cropBox) lib.cropBox(box.closest('.join-photo'));
  });
})();
</script>
""".replace("__HAS__", has).replace("__SRC__", src)


def _writer_stats(data, name):
    """একজন লেখকের গল্প/পর্ব/ভিউ/প্রতিক্রিয়া/কমেন্ট — শুধু নিজের গল্প থেকে।
    নাম _norm_name-এ মেলানো হয় (ভেতরের বাড়তি ফাঁকা / ইউনিকোডের ফারাক
    সহ্য করে) — নইলে users-এর নাম আর গল্পের author একটু আলাদা হলে
    (যেমন "ফারহানা  ইসলাম" বনাম "ফারহানা ইসলাম") এই লেখকের গল্প ০
    দেখাত, অথচ /api/writers-এর গল্প-লেখক তালিকায় সে থাকত।"""
    mine = [s for s in data.get("stories", [])
            if _norm_name(s.get("author")) == _norm_name(name)
            and _is_public_story(s)]
    return {
        "stories": len(mine),
        "chapters": sum(len(_public_chapters(s)) for s in mine),
        "views": sum(s.get("views", 0) for s in mine),
        "likes": sum(_total_reactions(s) for s in mine),
        "comments": sum(len(s.get("comments", [])) for s in mine),
    }


def _taka(n):
    """টাকার অঙ্ক — পূর্ণসংখ্যায়, বাংলা সংখ্যায়।"""
    return "৳" + bn_num(int(round(n)))


def _round2(n):
    """২ দশমিকে রাউন্ড — Decimal ROUND_HALF_UP (০.৫ পয়সা ওপরে
    যায়), যাতে পয়সার হিসাব ঠিক থাকে।"""
    return Decimal(str(n)).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)


def _taka2(n):
    """টাকার অঙ্ক — ২ দশমিক পর্যন্ত, বাংলা সংখ্যায় (৳১.৪১)।
    আয়ের হিসাবে ব্যবহার হয়; পূর্ণসংখ্যায় রাউন্ড করলে ছোট ভাগ
    ৳০ হয়ে যেত, তাই এখানে পয়সা দেখানো হয়। ০ হলে শুধু ৳০।"""
    q = _round2(n)
    if q == 0:
        return "৳০"
    return "৳" + bn_num(format(q, "f"))


def _split_largest_remainder(pool, weights):
    """pool-কে weights অনুপাতে ২ দশমিকে ভাগ — largest remainder
    নিয়মে: প্রত্যেকের ভাগ পয়সায় নামিয়ে, বাকি পয়সাগুলো সবচেয়ে
    বড় ভগ্নাংশ যাদের, তাদের এক পয়সা করে দাও। তাতে দেখানো
    ভাগগুলোর যোগফল দেখানো pool-এর সমান হয় — পয়সা হারায় না।"""
    total_w = sum(weights.values())
    pool_c = int((_round2(pool) * 100).to_integral_value())
    if pool_c <= 0 or total_w <= 0:
        return {k: 0.0 for k in weights}
    raw = {k: (Decimal(pool_c * w) / Decimal(total_w))
           for k, w in weights.items()}
    floors = {k: int(v) for k, v in raw.items()}
    left = pool_c - sum(floors.values())
    order = sorted(weights, key=lambda k: (-(raw[k] - floors[k]), -weights[k], k))
    for i in range(left):
        floors[order[i]] += 1
    return {k: v / 100.0 for k, v in floors.items()}


def _earn_settings(data):
    """আয়ের হার settings থেকে; না থাকলে উপরের ডিফল্ট (০)।"""
    st = (data.get("settings", {}) or {})

    def _f(key, default):
        try:
            return float(st.get(key, default) or 0)
        except (TypeError, ValueError):
            return default

    return {"vat_rate": _f("vat_rate", EARNINGS_VAT_RATE),
            "site_share_rate": _f("site_share_rate", EARNINGS_SITE_SHARE_RATE)}


def _ad_is_live(a, today=None):
    """বিজ্ঞাপন চলছে কিনা — চালু ফ্ল্যাগ + মেয়াদ (end_date) দুটোই।
    মেয়াদ শেষ (end_date < আজ) হলে আর চলমান নয়।"""
    if not a.get("active"):
        return False
    ed = (a.get("end_date") or "").strip()
    if not ed:
        return True
    if today is None:
        today = datetime.now().strftime("%Y-%m-%d")
    return ed >= today


def _story_points(st):
    """একটা গল্পের ভালোবাসা — ১ ভিউ ১, ১ প্রতিক্রিয়া ৩, ১ কমেন্ট ৪।
    কমেন্ট = উপরের স্তরের কমেন্টের সংখ্যা (উত্তর আলাদা গোনা হয় না),
    সাইটের বাকি কমেন্ট-গণনার মতোই। শেয়ার এখনো গোনা হয় না।"""
    views = int(st.get("views", 0) or 0)
    likes = _total_reactions(st)
    cmts = len(st.get("comments", []) or [])
    return views + 3 * likes + 4 * cmts


def _story_today_points(st, today):
    """আজকের ভালোবাসা — আজকের ভিউ ১ করে, আজকের কমেন্ট ৪ করে।
    লাইকের তারিখ জমা হয় না বলে আজকের ভাগে লাইক ধরা যায় না;
    লাইক শুধু সবসময়ের (মোট) ভাগে গোনা হয়।"""
    today_views = int((st.get("views_by_date") or {}).get(today, 0) or 0)
    today_cmts = sum(
        1 for c in (st.get("comments", []) or [])
        if isinstance(c, dict) and str(c.get("created", ""))[:10] == today)
    return today_views + 4 * today_cmts


# --- ভালোবাসা (প্রোফাইলের দান) -------------------------------------------
# প্রোফাইলে দেখানো ভালোবাসা শুধু নিশ্চিত ভালোবাসার সংখ্যা — কতবার
# পাঠানো হয়েছে (টাকার অঙ্ক নয়); লাইক/কমেন্ট/ভিউয়ের ভালোবাসা
# (উপরের _story_points) এখানে যোগ হয় না, ওটা শুধু আয়ের ভাগের
# ভেতরের হিসাব। নামে কখনো "দান" লেখা হয় না — শুধু "ভালোবাসা"।
def _norm_trxid(v):
    """TrxID এক রূপে আনে — ফাঁকা আর ছোট-বড় হাতের ফারাক মুছে যায়,
    তাই একই TrxID দুইবার জমা হয় না।"""
    return "".join(ch for ch in str(v or "").strip() if not ch.isspace()).upper()


def _donations_for_writer(data, writer_id=None, writer_name=None):
    """এক লেখকের সব ভালোবাসা — নতুন থেকে পুরনো।"""
    out = []
    for d in data.get("donations", []):
        if writer_id is not None and int(d.get("writer_id") or 0) != int(writer_id):
            continue
        if writer_name is not None and _norm_name(d.get("writer_name", "")) != _norm_name(writer_name):
            continue
        out.append(d)
    out.sort(key=lambda d: (d.get("created", ""), d.get("id", 0)), reverse=True)
    return out


WITHDRAW_MIN = 500.0  # ৳৫০০-র ওপরে হলেই অ্যাডমিন পুরো টাকা দেন; এর নিচে অপেক্ষা


def _withdraw_paid_total(data, writer_name):
    """এই লেখককে এ পর্যন্ত দেওয়া হয়েছে কত (নিশ্চিত টাকা তোলা)।"""
    return round(sum(float(w.get("amount") or 0)
                     for w in data.get("withdrawals", [])
                     if (w.get("status") or "") == "paid"
                     and _norm_name(w.get("writer_name", "")) == _norm_name(writer_name)), 2)


def _writer_available(data, writer_name):
    """লেখকের তোলা যাবে এমন টাকা — আমার ভাগ (৬৫%) থেকে দেওয়া হয়ে যাওয়া বাদ।"""
    er = _earnings(data, data.get("stories", []))
    share = float(er["shares"].get(writer_name, 0.0) or 0)
    return max(0.0, round(share - _withdraw_paid_total(data, writer_name), 2))


def _confirmed_donation_count(data, writer_id=None, writer_name=None):
    """নিশ্চিত ভালোবাসার সংখ্যা — কতবার পাঠানো হয়েছে (টাকার অঙ্ক নয়)।"""
    return sum(1 for d in _donations_for_writer(data, writer_id, writer_name)
               if (d.get("status") or "pending") == "confirmed")


def _delete_cloudinary(url):
    """Cloudinary থেকে একটা ছবি মুছে দেয়। URL থেকে public_id বের করে
    সই করা destroy ডাকে; না পারলে False — কলার তখনো লিংকটা মুছে দেয়,
    যাতে মেয়াদোত্তীর্ণ প্রমাণ আর কোথাও দেখা না যায়।"""
    if not url or not (CLOUDINARY_API_KEY and CLOUDINARY_API_SECRET):
        return False
    try:
        from urllib.parse import urlparse
        path = urlparse(url).path
        marker = "/image/upload/"
        if marker not in path:
            return False
        rest = path.split(marker, 1)[1]
        parts = rest.split("/")
        if parts and parts[0].startswith("v") and parts[0][1:].isdigit():
            parts = parts[1:]
        public_id = "/".join(parts)
        if "." in public_id.rsplit("/", 1)[-1]:
            public_id = public_id.rsplit(".", 1)[0]
        if not public_id:
            return False
        ts = str(int(datetime.now().timestamp()))
        sig_src = "public_id=" + public_id + "&timestamp=" + ts + CLOUDINARY_API_SECRET
        signature = hashlib.sha1(sig_src.encode("utf-8")).hexdigest()
        resp = requests.post(
            "https://api.cloudinary.com/v1_1/%s/image/destroy" % CLOUDINARY_CLOUD,
            data={"api_key": CLOUDINARY_API_KEY, "public_id": public_id,
                  "timestamp": ts, "signature": signature},
            timeout=20)
        if resp.status_code != 200:
            return False
        try:
            return resp.json().get("result") in ("ok", "not found")
        except ValueError:
            return False
    except Exception:
        return False


def _expire_donation_proofs(data):
    """১০ দিন পেরোনো প্রমাণ-ছবি মুছে দেয় — ছবি Cloudinary থেকে,
    লিংক রেকর্ড থেকে; কে, কখন, কত, কোন TrxID — লেখা হিসাব থেকে যায়।
    ভালোবাসার তালিকা দেখার সময়ই চলে (আলাদা ক্রন লাগে না)।
    বদল হলে True ফেরে।"""
    today = datetime.now().strftime("%Y-%m-%d")
    changed = False
    for d in data.get("donations", []):
        if not d.get("proof_url"):
            continue
        exp = (d.get("proof_expires") or "").strip()
        if exp and exp < today:
            _delete_cloudinary(d.get("proof_url"))
            d["proof_url"] = ""
            d["proof_expires"] = ""
            changed = True
    return changed


def _ad_income_total(data):
    """চালু হওয়া বিজ্ঞাপনের আসল টাকা — অনুমোদিত বুকিং থেকে তৈরি
    প্রতিটি বিজ্ঞাপনের amount-এর যোগফল। ভিউ বা হার থেকে নয়: বিজ্ঞাপন
    একটাও না চললে আয় ৳০। মেয়াদ শেষ হওয়া বিজ্ঞাপনের টাকাও থাকে —
    সেটা চলেছে বলেই টাকাটা এসেছে। ডেমো বিজ্ঞাপন (demo=True) আয়ে
    গোনা হয় না — সেটা শুধু পরীক্ষার জন্য। আসল বিজ্ঞাপন যতই ডেমোর
    মতো দেখাক, demo চিহ্ন না থাকলে তার টাকা সবসময় গোনা হয়।"""
    total = 0.0
    for a in data.get("ads", []):
        if a.get("demo"):
            continue
        try:
            total += float(a.get("amount") or 0)
        except (TypeError, ValueError):
            continue
    return float(_round2(total))


def _ad_income_today(data, today=None):
    """আজকের বিজ্ঞাপনের টাকা — আজ চালু হওয়া (start_date = আজ)
    বিজ্ঞাপনগুলোর amount-এর যোগফল। গতকাল চালু হওয়া বিজ্ঞাপনের
    টাকা আজকে আবার গোনা হয় না — একবারই গোনা হয়, শুরুর দিনে।"""
    if today is None:
        today = datetime.now().strftime("%Y-%m-%d")
    total = 0.0
    for a in data.get("ads", []):
        if a.get("demo"):
            continue
        if (a.get("start_date") or "").strip() != today:
            continue
        try:
            total += float(a.get("amount") or 0)
        except (TypeError, ValueError):
            continue
    return float(_round2(total))


def _earnings(data, stories):
    """মোট বিজ্ঞাপন আয় → ভ্যাট → ওয়েবসাইটের ভাগ → বাকিটা ভালোবাসা অনুযায়ী।
    মোট আয় = চালু হওয়া বিজ্ঞাপনের আসল টাকা (অনুমোদিত বুকিং থেকে তৈরি
    বিজ্ঞাপনগুলোর amount-এর যোগফল)। ভিউ × হার / ১০০০-এর পুরোনো হিসাব
    মৃত — হার আর আয়ে কোনো ভূমিকা রাখে না। বিজ্ঞাপন একটাও না চললে
    আয় ৳০ — ভিউ যতই থাকুক। ভাগ largest remainder নিয়মে ২ দশমিকে —
    ভাগগুলোর যোগফল pool-এর সমান হয়, পয়সা হারায় না। আজকের ভাগও একই
    নিয়মে — আজকের বিজ্ঞাপনের টাকা আজকের ভালোবাসা অনুযায়ী।"""
    cfg = _earn_settings(data)
    total = _ad_income_total(data)
    vat = float(_round2(total * cfg["vat_rate"]))
    site = float(_round2(total * cfg["site_share_rate"]))
    rest = max(0.0, round(total - vat - site, 2))
    stories = [st for st in stories if _is_public_story(st)]
    by_points = {}
    for st in stories:
        a = (st.get("author") or "").strip() or "শব্দের শহর"
        by_points[a] = by_points.get(a, 0) + _story_points(st)
    shares = _split_largest_remainder(rest, by_points)
    today = datetime.now().strftime("%Y-%m-%d")
    today_total = _ad_income_today(data, today)
    today_vat = float(_round2(today_total * cfg["vat_rate"]))
    today_site = float(_round2(today_total * cfg["site_share_rate"]))
    today_rest = max(0.0, round(today_total - today_vat - today_site, 2))
    today_by = {}
    for st in stories:
        a = (st.get("author") or "").strip() or "শব্দের শহর"
        today_by[a] = today_by.get(a, 0) + _story_today_points(st, today)
    today_shares = _split_largest_remainder(today_rest, today_by)
    return {"total": total, "vat": vat, "site": site, "rest": rest,
            "shares": shares, "today_total": today_total,
            "today_shares": today_shares, "cfg": cfg}


def _rename_author(data, old_name, new_name):
    """লেখকের নাম বদলালে তার সব গল্পের লেখকের নামও বদলায় — গেটওয়ের
    প্রোফাইল আর গল্পের মিল ঠিক থাকে।"""
    old_name = (old_name or "").strip()
    new_name = (new_name or "").strip()
    if not old_name or old_name == new_name:
        return
    for s in data.get("stories", []):
        if (s.get("author") or "").strip() == old_name:
            s["author"] = new_name


def _compact_num(n):
    """১০০০+ সংখ্যা সংক্ষেপে — ৫০০০ → ৫k (রেফারেন্সের মতো)।"""
    try:
        n = int(n or 0)
    except (TypeError, ValueError):
        n = 0
    if n >= 1000:
        return bn_num(round(n / 1000)) + "k"
    return bn_num(n)


def _writer_card_photo_html(u):
    """কার্ডের বর্গাকার ছবি (SVG-র মতো ১০% গোল কোণা); ছবি না থাকলে নামের
    প্রথম অক্ষরের গোলাপি বর্গ — কখনো ভাঙা ছবি নয়।"""
    photo = (u.get("photo") or "").strip()
    name = (u.get("name") or "লেখক").strip() or "লেখক"
    if photo:
        return (f'<img src="{escape(cloudinary_thumb(photo, 200))}" alt="" loading="lazy" '
                f'onerror="this.style.display=\'none\';'
                f'this.nextElementSibling.style.display=\'flex\'">'
                f'<span class="wc-photo-fallback" style="display:none">{escape(name[:1])}</span>')
    return f'<span class="wc-photo-fallback">{escape(name[:1])}</span>'


def _writer_mini_card_html(u, data):
    """লেখক সারি (এক পাতা: লেখক + লেখক লেখিকা) — গোল ছবি, নাম,
    লেবেলসহ গল্প/ভালোবাসা সংখ্যা, ডানে সম্পাদনা আইকন। ইমেইল সারিতে
    নয় — খোলা রেকর্ডের (প্রোফাইল/সম্পাদনা) ভেতরে। সংখ্যা আসল।"""
    st = _writer_stats(data, u.get("name", ""))
    active = u.get("active", True)
    love_n = _confirmed_donation_count(data, writer_id=u.get("id"),
                                       writer_name=u.get("name", ""))
    return (
        f'<article class="writer-card writer-row" data-writer-name="{escape(u.get("name", ""))}">'
        f'<a class="wc-photo" href="/writers/{u["id"]}" aria-label="{escape(u.get("name", ""))}">{_writer_card_photo_html(u)}</a>'
        f'<span class="writer-main">'
        f'<span class="writer-name-line"><a href="/writers/{u["id"]}">{escape(u.get("name", ""))}</a>'
        f'{VERIFIED_BADGE_SVG if active else ""}</span>'
        f'<span class="writer-counts">{bn_num(st["stories"])} গল্প · {ICON_LOVE_HEART} {bn_num(love_n)} ভালোবাসা</span>'
        f'</span>'
        f'<a class="writer-edit" href="/writers/{u["id"]}/edit" aria-label="সম্পাদনা">{ICON_EDIT_PENCIL}</a>'
        f'</article>'
    )


# ——— প্রকাশের অনুমোদন (ব্যাচ ৩৭) ———
# পুরনো গল্প/পর্বে status নেই = আগেই প্রকাশিত = approved (বিদ্যমান
# ১০ গল্প যেমন ছিল তেমনই প্রকাশ্য থাকে)। লেখকের নতুন গল্প/পর্ব
# pending — অ্যাডমিন অনুমোদন দিলে তবেই পাঠকের সাইটে যায়; বাতিল
# হলে rejected হয়ে লেখকের কাছেই থাকে (মোছা হয় না)। অ্যাডমিনের
# নিজের গল্প সরাসরি approved — তিনিই অনুমোদনকারী।
def _story_status(st):
    v = (st.get("status") or "approved").strip()
    return v if v in ("approved", "pending", "rejected") else "approved"


def _chapter_status(ch):
    v = (ch.get("status") or "approved").strip()
    return v if v in ("approved", "pending", "rejected") else "approved"


def _is_public_story(st):
    return _story_status(st) == "approved"


def _public_chapters(st):
    return [c for c in (st.get("chapters") or [])
            if _chapter_status(c) == "approved"]


def _pending_story_items(data):
    """অনুমোদনের অপেক্ষায় গল্প + (প্রকাশিত গল্পের) অপেক্ষমাণ পর্ব।"""
    stories = [st for st in data.get("stories", [])
               if _story_status(st) == "pending"]
    chapters = [(st, c) for st in data.get("stories", [])
                if _is_public_story(st)
                for c in (st.get("chapters") or [])
                if _chapter_status(c) == "pending"]
    return stories, chapters


def _status_pill(st):
    v = _story_status(st)
    if v == "pending":
        return ' <span class="pill-demo pill-pending">অনুমোদনের অপেক্ষায়</span>'
    if v == "rejected":
        return ' <span class="pill-demo pill-rejected">বাতিল</span>'
    return ""


def _chapter_status_pill(ch):
    v = _chapter_status(ch)
    if v == "pending":
        return ' <span class="pill-demo pill-pending">অনুমোদনের অপেক্ষায়</span>'
    if v == "rejected":
        return ' <span class="pill-demo pill-rejected">বাতিল</span>'
    return ""


def _demo_pill(item):
    """ডেমো জিনিসে ছোট স্পষ্ট "ডেমো" লেবেল — আসল থেকে আলাদা বোঝা যায়।
    ডেমো মোছা হয় না, আয়েও গোনা হয় না।"""
    if item.get("demo") or item.get("is_demo"):
        return ' <span class="pill-demo">ডেমো</span>'
    return ""


def _demo_brand_thumb_html():
    """ডেমো বিজ্ঞাপনের ছোট ছবি — অন্য ব্র্যান্ড নয়, শব্দের শহরের নিজের।"""
    return ('<img class="ad-thumb demo-brand-img" width="1200" height="628" '
            'src="data:image/svg+xml;charset=utf-8,%3Csvg%20xmlns%3D%22http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg%22%20width%3D%221200%22%20height%3D%22628%22%20viewBox%3D%220%200%201200%20628%22%3E%3Cdefs%3E%3ClinearGradient%20id%3D%22g%22%20x1%3D%220%22%20y1%3D%220%22%20x2%3D%221%22%20y2%3D%221%22%3E%3Cstop%20offset%3D%220%22%20stop-color%3D%22%23880D1E%22%2F%3E%3Cstop%20offset%3D%22.55%22%20stop-color%3D%22%23DD2D4A%22%2F%3E%3Cstop%20offset%3D%221%22%20stop-color%3D%22%23F26A8D%22%2F%3E%3C%2FlinearGradient%3E%3CradialGradient%20id%3D%22s%22%20cx%3D%22.85%22%20cy%3D%220%22%20r%3D%22.7%22%3E%3Cstop%20offset%3D%220%22%20stop-color%3D%22%23CBEEF3%22%20stop-opacity%3D%22.55%22%2F%3E%3Cstop%20offset%3D%221%22%20stop-color%3D%22%23CBEEF3%22%20stop-opacity%3D%220%22%2F%3E%3C%2FradialGradient%3E%3C%2Fdefs%3E%3Crect%20width%3D%221200%22%20height%3D%22628%22%20fill%3D%22url%28%23g%29%22%2F%3E%3Crect%20width%3D%221200%22%20height%3D%22628%22%20fill%3D%22url%28%23s%29%22%2F%3E%3Ccircle%20cx%3D%221030%22%20cy%3D%22110%22%20r%3D%22150%22%20fill%3D%22%23F49CBB%22%20opacity%3D%22.35%22%2F%3E%3Ccircle%20cx%3D%22120%22%20cy%3D%22540%22%20r%3D%22180%22%20fill%3D%22%23880D1E%22%20opacity%3D%22.35%22%2F%3E%3Cg%20fill%3D%22none%22%20stroke%3D%22%23fff%22%20stroke-width%3D%2210%22%20stroke-linecap%3D%22round%22%20opacity%3D%22.95%22%3E%3Cpath%20d%3D%22M600%20430c-70-42-150-52-230-30v-190c80-22%20160-12%20230%2030%2070-42%20150-52%20230-30v190c-80-22-160-12-230%2030z%22%2F%3E%3Cpath%20d%3D%22M600%20240v190%22%2F%3E%3C%2Fg%3E%3Ctext%20x%3D%22600%22%20y%3D%22165%22%20text-anchor%3D%22middle%22%20font-family%3D%22%27Noto%20Serif%20Bengali%27%2Cserif%22%20font-size%3D%22104%22%20font-weight%3D%22800%22%20fill%3D%22%23fff%22%3E%E0%A6%B6%E0%A6%AC%E0%A7%8D%E0%A6%A6%E0%A7%87%E0%A6%B0%20%E0%A6%B6%E0%A6%B9%E0%A6%B0%3C%2Ftext%3E%3Crect%20x%3D%22505%22%20y%3D%22478%22%20width%3D%22190%22%20height%3D%2262%22%20rx%3D%2231%22%20fill%3D%22%23fff%22%2F%3E%3Ctext%20x%3D%22600%22%20y%3D%22521%22%20text-anchor%3D%22middle%22%20font-family%3D%22%27Noto%20Serif%20Bengali%27%2Cserif%22%20font-size%3D%2238%22%20font-weight%3D%22800%22%20fill%3D%22%23880D1E%22%3E%E0%A6%A1%E0%A7%87%E0%A6%AE%E0%A7%8B%3C%2Ftext%3E%3C%2Fsvg%3E" alt="শব্দের শহর ডেমো বিজ্ঞাপন">')


def _demo_brand_media_html():
    """ডেমো বিজ্ঞাপনের বড় দৃশ্য — রোজ-পেটাল, শব্দের শহর + ডেমো।"""
    return ('<img class="demo-brand-media demo-brand-img" width="1200" height="628" '
            'src="data:image/svg+xml;charset=utf-8,%3Csvg%20xmlns%3D%22http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg%22%20width%3D%221200%22%20height%3D%22628%22%20viewBox%3D%220%200%201200%20628%22%3E%3Cdefs%3E%3ClinearGradient%20id%3D%22g%22%20x1%3D%220%22%20y1%3D%220%22%20x2%3D%221%22%20y2%3D%221%22%3E%3Cstop%20offset%3D%220%22%20stop-color%3D%22%23880D1E%22%2F%3E%3Cstop%20offset%3D%22.55%22%20stop-color%3D%22%23DD2D4A%22%2F%3E%3Cstop%20offset%3D%221%22%20stop-color%3D%22%23F26A8D%22%2F%3E%3C%2FlinearGradient%3E%3CradialGradient%20id%3D%22s%22%20cx%3D%22.85%22%20cy%3D%220%22%20r%3D%22.7%22%3E%3Cstop%20offset%3D%220%22%20stop-color%3D%22%23CBEEF3%22%20stop-opacity%3D%22.55%22%2F%3E%3Cstop%20offset%3D%221%22%20stop-color%3D%22%23CBEEF3%22%20stop-opacity%3D%220%22%2F%3E%3C%2FradialGradient%3E%3C%2Fdefs%3E%3Crect%20width%3D%221200%22%20height%3D%22628%22%20fill%3D%22url%28%23g%29%22%2F%3E%3Crect%20width%3D%221200%22%20height%3D%22628%22%20fill%3D%22url%28%23s%29%22%2F%3E%3Ccircle%20cx%3D%221030%22%20cy%3D%22110%22%20r%3D%22150%22%20fill%3D%22%23F49CBB%22%20opacity%3D%22.35%22%2F%3E%3Ccircle%20cx%3D%22120%22%20cy%3D%22540%22%20r%3D%22180%22%20fill%3D%22%23880D1E%22%20opacity%3D%22.35%22%2F%3E%3Cg%20fill%3D%22none%22%20stroke%3D%22%23fff%22%20stroke-width%3D%2210%22%20stroke-linecap%3D%22round%22%20opacity%3D%22.95%22%3E%3Cpath%20d%3D%22M600%20430c-70-42-150-52-230-30v-190c80-22%20160-12%20230%2030%2070-42%20150-52%20230-30v190c-80-22-160-12-230%2030z%22%2F%3E%3Cpath%20d%3D%22M600%20240v190%22%2F%3E%3C%2Fg%3E%3Ctext%20x%3D%22600%22%20y%3D%22165%22%20text-anchor%3D%22middle%22%20font-family%3D%22%27Noto%20Serif%20Bengali%27%2Cserif%22%20font-size%3D%22104%22%20font-weight%3D%22800%22%20fill%3D%22%23fff%22%3E%E0%A6%B6%E0%A6%AC%E0%A7%8D%E0%A6%A6%E0%A7%87%E0%A6%B0%20%E0%A6%B6%E0%A6%B9%E0%A6%B0%3C%2Ftext%3E%3Crect%20x%3D%22505%22%20y%3D%22478%22%20width%3D%22190%22%20height%3D%2262%22%20rx%3D%2231%22%20fill%3D%22%23fff%22%2F%3E%3Ctext%20x%3D%22600%22%20y%3D%22521%22%20text-anchor%3D%22middle%22%20font-family%3D%22%27Noto%20Serif%20Bengali%27%2Cserif%22%20font-size%3D%2238%22%20font-weight%3D%22800%22%20fill%3D%22%23880D1E%22%3E%E0%A6%A1%E0%A7%87%E0%A6%AE%E0%A7%8B%3C%2Ftext%3E%3C%2Fsvg%3E" alt="শব্দের শহর ডেমো বিজ্ঞাপন">')


def _demo_strip_html(data, own_author=None):
    """ডেমো জিনিস হোমেই স্পষ্ট দেখা যাবে — আলাদা কার্ডে, "ডেমো" লেবেলসহ,
    আসল সংখ্যা/আয়ে কখনো গোনা নয়। ডেমো না থাকলে কিছুই দেখায় না;
    ডেমো ডেটা বানানো হয় না, শুধু চিহ্নিত রেকর্ডই ওঠে।"""
    rows = ""
    for a in data.get("ads", []):
        if a.get("demo"):
            rows += _adm_ad_card_html(a, show_demo=False)
    for b in data.get("ad_bookings", []):
        if b.get("demo") and (b.get("status") or "pending") == "pending":
            rows += ('<article class="story-card story-list-row">' + _demo_brand_thumb_html() + ''
                     '<span class="story-list-main"><a class="story-list-title" href="/ads">'
                     + str(escape(b.get("title", "") or b.get("name", ""))) + '</a>'
                     '<span class="story-list-meta">বুকিং '
                     + str(bn_num(escape(b.get("created", "")))) + '</span></span></article>')
    for st in data.get("stories", []):
        if st.get("demo") or st.get("is_demo"):
            if own_author is not None and _norm_name(st.get("author")) != _norm_name(own_author):
                continue
            rows += _adm_story_card_html(st, "demo", show_demo=False)
    if not rows:
        return ""
    return ('<section class="card demo-strip" data-demo-strip>'
            '<div class="sec-head"><h2>ডেমো</h2></div>' + rows + '</section>')


def _adm_story_card_html(s, prefix, show_demo=True):
    """গল্প সারি — ছোট সমান সারি: কভার, শিরোনাম, লেখক · পর্ব সংখ্যা
    (কাটা নয়, বাংলা সংখ্যা), লেবেলসহ ভিউ/প্রতিক্রিয়া/কমেন্ট।"""
    cv = story_cover(s)
    if cv:
        cover_html = (f'<span class="story-list-cover">'
                      f'<img src="{escape(cloudinary_thumb(cv, 200))}" alt="" loading="lazy"></span>')
    else:
        cover_html = f'<span class="story-list-cover">{escape(cover_initial(s))}</span>'
    meta = (f'{escape((s.get("author") or "").strip())} · {_episode_count_meta(s)}'
            f'{bn_num(s.get("views", 0))} ভিউ · {bn_num(_total_reactions(s))} প্রতিক্রিয়া · '
            f'{bn_num(len(s.get("comments", []) or []))} কমেন্ট')
    return (
        f'<article class="story-card story-list-row">{cover_html}'
        f'<span class="story-list-main">'
        f'<a class="story-list-title" href="/story/{s["id"]}">{bn_num(escape(s["title"]))}{_demo_pill(s) if show_demo else ""}{_status_pill(s)}</a>'
        f'<span class="story-list-meta">{meta}</span></span></article>'
    )


def _ad_status_label(a, today=None):
    """বিজ্ঞাপনের আসল অবস্থা — মেয়াদ শেষ হলে কখনোই "চালু" নয়।"""
    if _ad_is_live(a, today):
        return "চালু"
    if a.get("active"):
        return "মেয়াদ শেষ"
    return "বন্ধ"


def _adm_ad_card_html(a, show_demo=True):
    """চলমান বিজ্ঞাপনের ছোট সারি — ছবি + এক লাইন + আসল অবস্থা।"""
    img = (a.get("image_url") or "").strip()
    if a.get("demo"):
        media_html = _demo_brand_thumb_html()
    elif img:
        media_html = (f'<img class="ad-thumb" src="{escape(cloudinary_thumb(img, 200))}" '
                      f'alt="" loading="lazy">')
    else:
        media_html = '<span class="ad-thumb ad-thumb-empty"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m3 11 18-5v12L3 14v-3z"/><path d="M11.6 16.8a3 3 0 1 1-5.8-1.6"/></svg>ছবি নেই</span>'
    status = _ad_status_label(a)
    pill_cls = "pill-on" if status == "চালু" else "pill-off"
    demo = ' <span class="pill-demo">ডেমো</span>' if (show_demo and a.get("demo")) else ""
    return (
        '<article class="story-card story-list-row">'
        + media_html
        + '<span class="story-list-main">'
        + '<a class="story-list-title" href="/ads">'
        + str(escape(a.get("title", ""))) + '</a>'
        + f'<span class="story-list-meta"><span class="{pill_cls}">{status}</span>{demo} '
        + str(bn_num(escape(a.get("created", "")))) + '</span></span></article>'
    )


def _adm_sec_html(title, count, cards_html, empty_text, btn_label, btn_href):
    """অংশ — ছোট শিরোনাম + সারি; নিচে "সব দেখুন" লেখা (তীর চিহ্ন নয়)।"""
    pill = (f'<span class="ads-badge">{bn_num(count)}</span>' if count else "")
    head = (f'<div class="sec-head"><h2>{title}</h2>{pill}</div>')
    body = (cards_html if cards_html
            else f'<p class="adm-empty">{empty_text}</p>')
    btn = (f'<p style="text-align:right;margin:6px 2px 0">'
           f'<a class="see-all" href="{btn_href}">সব দেখুন</a></p>'
           if cards_html and btn_label else "")
    return ('<section class="adm-sec" style="padding:16px">'
            + head + body + btn + '</section>')


# লেখক-তালিকার খোঁজা — নাম লিখলেই সারি ছেঁকে যায় (গেটওয়ের মতো)।
WRITERS_SEARCH_JS = """
(function () {
  var box = document.getElementById('writersSearch');
  var sug = document.getElementById('writersSug');
  if (!box) return;
  var MAG = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><circle cx="11" cy="11" r="7"/><path d="M21 21l-4.3-4.3"/></svg>';
  var names = [];
  document.querySelectorAll('#writersList .writer-card').forEach(function (row) {
    var n = row.getAttribute('data-writer-name') || '';
    if (n) names.push(n);
  });
  function esc(s) { return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;'); }
  function filter() {
    var q = box.value.trim().toLowerCase();
    var found = false;
    document.querySelectorAll('#writersList .writer-card').forEach(function (row) {
      var hit = !q || (row.getAttribute('data-writer-name') || '').toLowerCase().indexOf(q) !== -1;
      row.style.display = hit ? '' : 'none';
      if (hit) found = true;
    });
    var none = document.getElementById('writersEmpty');
    if (none) none.style.display = found ? 'none' : '';
  }
  function showSug() {
    if (!sug) return;
    var q = box.value.trim().toLowerCase();
    if (!q) { sug.hidden = true; sug.innerHTML = ''; return; }
    var hits = names.filter(function (n) { return n.toLowerCase().indexOf(q) !== -1; }).slice(0, 5);
    if (!hits.length) { sug.hidden = true; sug.innerHTML = ''; return; }
    sug.innerHTML = hits.map(function (n) {
      var i = n.toLowerCase().indexOf(q);
      var label = esc(n.slice(0, i)) + '<b>' + esc(n.slice(i, i + q.length)) + '</b>' + esc(n.slice(i + q.length));
      return '<button type="button" data-sug="' + esc(n) + '">' + MAG + '<span>' + label + '</span></button>';
    }).join('');
    sug.hidden = false;
  }
  box.addEventListener('input', function () { filter(); showSug(); });
  box.addEventListener('focus', showSug);
  box.addEventListener('keydown', function (e) { if (e.key === 'Escape' && sug) { sug.hidden = true; box.blur(); } });
  if (sug) sug.addEventListener('mousedown', function (e) {
    var b = e.target.closest ? e.target.closest('[data-sug]') : null;
    if (!b) return;
    e.preventDefault();
    box.value = b.getAttribute('data-sug');
    filter(); sug.hidden = true; box.focus();
  });
  document.addEventListener('click', function (e) {
    if (sug && !sug.hidden && e.target !== box && !sug.contains(e.target)) sug.hidden = true;
  });
})();
"""


@app.route("/writers", methods=["GET", "POST"])
@admin_required
def writers_page():
    """অ্যাডমিন প্যানেল — লেখক লেখিকা: শুধু লেখক লেখিকাদের প্রোফাইল
    দেখায়; সারিতে চাপ দিলে বা সম্পাদনা বোতামে পুরো প্রোফাইল বদলানো
    যায়। আবেদন অনুমোদন অ্যাডমিন হোমে থাকে, এখানে নয়।"""
    data = load_data()
    if request.method == "POST":
        form = request.form.get("form") or ""
        if form == "approve_app":
            # আবেদন অনুমোদন — আবেদনকারীর নিজের দেওয়া ইমেইল/পাসওয়ার্ডেই
            # অ্যাকাউন্ট হয় (হ্যাশটাই নেওয়া হয়, আসল পাসওয়ার্ড নয়)।
            try:
                aid = int(request.form.get("app_id") or 0)
            except (TypeError, ValueError):
                aid = 0
            app = next((a for a in data.get("writer_applications", [])
                        if a.get("id") == aid), None)
            if app and not find_user(data, app.get("username", "")):
                uid = data.get("next_user_id", 1)
                data.setdefault("users", []).append({
                    "id": uid, "username": (app.get("username") or "").lower(),
                    "name": app.get("name", ""), "photo": app.get("photo", ""),
                    "password_hash": app.get("password_hash", ""),
                    "mobile": app.get("mobile", ""), "nid": app.get("nid", ""),
                    "address": app.get("address", ""),
                    "samples": [s for s in (app.get("samples") or []) if str(s).strip()],
                    "active": True, "gender": app.get("gender", ""),
                })
                data["next_user_id"] = uid + 1
                data["writer_applications"] = [
                    a for a in data.get("writer_applications", []) if a.get("id") != aid]
                save_data(data)
                flash("লেখক অনুমোদন হয়েছে")
            else:
                flash("আবেদনটি পাওয়া যায়নি বা ইমেইলটি আগে থেকে আছে")
            return redirect(url_for("writers_page"))
        if form == "reject_app":
            try:
                aid = int(request.form.get("app_id") or 0)
            except (TypeError, ValueError):
                aid = 0
            data["writer_applications"] = [
                a for a in data.get("writer_applications", []) if a.get("id") != aid]
            save_data(data)
            flash("আবেদন বাতিল হয়েছে")
            return redirect(url_for("writers_page"))
    # গেটওয়ের লেখক-তালিকার মতো — সবচেয়ে বেশি গল্পের লেখক আগে, সারিতে
    # ছবি + নাম + "X গল্প · Y পর্ব · Z ভিউ"। সারিতে চাপ দিলে সম্পাদনা খোলে।
    def _wkey(u):
        st = _writer_stats(data, u.get("name", ""))
        return (-st["stories"], (u.get("name") or "").lower())
    users = sorted(data.get("users", []), key=_wkey)
    rows = ""
    for u in users:
        rows += _writer_mini_card_html(u, data)
    if not rows:
        rows = '<p class="empty">এখনো কোনো লেখক নেই।</p>'
    # এখানে শুধু লেখক লেখিকাদের প্রোফাইল — আবেদন অনুমোদন অ্যাডমিন
    # হোমের "অনুমোদনের অপেক্ষায়" অংশে থাকে, এখানে নয়।
    body = f"""
<div class="sec-head"><h2>লেখক</h2></div>
<div class="toolbar writers-toolbar"><div class="wsearch"><label class="search-box">{ICON_SEARCH}<span class="search-div" aria-hidden="true"></span><input type="search" id="writersSearch" placeholder="লেখক খুঁজুন" aria-label="লেখক খুঁজুন" autocomplete="off"></label><div class="wsearch-sug" id="writersSug" hidden></div></div></div>
<div id="writersList" class="writer-grid">
{rows}
<p class="empty" id="writersEmpty" style="display:none">এই খোঁজে কোনো লেখক মেলেনি</p>
</div>
<script>{WRITERS_SEARCH_JS}</script>
"""
    return page("লেখক", "/writers", body, wide=True, back=("/", "হোম"))


@app.route("/writers/<int:user_id>")
@admin_required
def writer_profile(user_id):
    """কার্ডে ক্লিক — লেখকের পুরো প্রোফাইল (কার্ডের নকশাই) + নিচে তার
    সব গল্প ফেসবুক-পেজের মতো ফিডে, একটার পর একটা।"""
    data = load_data()
    u = next((x for x in data.get("users", []) if x.get("id") == user_id), None)
    if not u:
        return page("লেখক পাওয়া যায়নি", "/writers",
                        '<p class="empty">লেখক পাওয়া যায়নি।</p>', back=("/writers", "লেখক লেখিকা")), 404
    name = (u.get("name") or "লেখক").strip() or "লেখক"
    st = _writer_stats(data, name)
    active = u.get("active", True)
    author_gender = (u.get("gender", "") or "").strip()
    # ভালোবাসা — নিশ্চিত ভালোবাসার সংখ্যা (কতবার দেওয়া হয়েছে) আর
    # নিশ্চিতের অপেক্ষায় কটা আছে।
    _dn_mine = _donations_for_writer(data, writer_id=u.get("id"), writer_name=name)
    _dn_count = sum(1 for d in _dn_mine if (d.get("status") or "pending") == "confirmed")
    _dn_pend = sum(1 for d in _dn_mine if (d.get("status") or "pending") == "pending")
    # ভিউ: ডিজাইনের প্রথম সংখ্যাটা ভিউ (৫k) — লেখকের সব গল্পের মোট ভিউ।
    views_stat = f'<span class="wc-stat">{ICON_INSTAGRAM}<b>{_compact_num(st["views"])}</b> ভিউ</span>'
    mine = [x for x in data.get("stories", [])
            if _norm_name(x.get("author")) == _norm_name(name)]
    mine.sort(key=lambda x: x.get("created", ""), reverse=True)
    feed = ""
    for s2 in mine:
        chapters = s2.get("chapters", []) or []
        excerpt = excerpt_html(s2)
        cover = (f'<img class="story-cover" src="{escape(cloudinary_thumb(story_cover(s2), 800))}" alt="">'
                 if story_cover(s2) else "")
        cmts = sorted(s2.get("comments", []) or [],
                      key=lambda c: c.get("created", ""), reverse=True)
        cmt_html = ""
        for c in cmts[:2]:
            cname = (c.get("name", "") or "").strip() or "বেনামে"
            crole = _validated_comment_role(c, s2)
            cmt_html += (
                f'<div class="cmt"><div class="comment">{commenter_avatar(c.get("name", ""), crole, _comment_photo(c, s2, data))}'
                f'<div class="cbody"><div class="cbubble">'
                f'<b>{escape(cname)}</b>'
                f'{comment_badge(crole, author_gender)} '
                f'<span class="meta">{bn_num(escape(c.get("created", "")))}</span>'
                f'<p>{escape(c.get("text", ""))}</p></div></div></div></div>')
        if cmts:
            cmt_html += (f'<p><a href="/story/{s2["id"]}">সব কমেন্ট দেখুন '
                         f'({bn_num(len(cmts))}) →</a></p>')
        feed += (
            f'<article class="card feed-post">'
            f'<div class="pv-feedhead">{_writer_card_photo_html(u) if u.get("photo") else avatar(name)}'
            f'<div class="pv-who"><b>{escape(name)}</b>'
            f'<span>{bn_num(escape(s2.get("created", "")))}</span></div></div>'
            f'{cover}'
            f'<h3><a href="/story/{s2["id"]}">{bn_num(escape(s2.get("title", "")))}</a></h3>'
            f'<p><span class="badge">{escape(s2.get("genre", ""))}</span> '
            f'<span class="meta">{_episode_count_meta(s2, sep=" • ")}'
            f'ভিউ {bn_num(s2.get("views", 0))} • প্রতিক্রিয়া {bn_num(_total_reactions(s2))} • '
            f'কমেন্ট {bn_num(len(cmts))}</span></p>'
            + (f'<p class="row-excerpt">{excerpt}</p>' if excerpt else "")
            + reaction_row(s2, show_comment=False)
            + f'<div class="btn-row">'
            f'<a class="card-ic" href="/story/{s2["id"]}" aria-label="কমেন্ট">{COMMENT_SVG}<b>{bn_num(len(cmts))}</b></a></div>'
            + (f'<div class="sec"><span>কমেন্ট</span></div>{cmt_html}' if cmt_html else "")
            + '</article>')
    if not feed:
        feed = '<p class="empty">এই লেখকের এখনো কোনো গল্প নেই।</p>'
    # অ্যাডমিনের টুলস — রেস্ট্রিকশন পাঠানো আর লেখকের সব গল্প একবারে
    # মোছা। লেখকের গল্প এখান থেকে সম্পাদনা করা যায় না।
    _admin_tools = f"""
<div class="card" style="margin-top:14px">
  <form method="post" action="/writers/{u["id"]}/restrict" class="cbox-body">
    <textarea name="text" rows="2" placeholder="লেখককে রেস্ট্রিকশন লিখুন…" aria-label="রেস্ট্রিকশন" required></textarea>
    <div class="cbox-foot"><button type="submit">রেস্ট্রিকশন পাঠান</button></div>
  </form>
</div>
<div class="btn-row">
<form method="post" action="/writers/{u["id"]}/stories/delete" onSubmit="return confirm('এই লেখকের সব গল্প মুছে ফেলবেন?')">
<button type="submit" class="btn danger">সব গল্প মুছুন</button></form>
</div>
"""
    body = f"""
<div class="profile-back"><a class="back-btn" href="/writers">{BACK_ARROW_SVG}লেখক লেখিকা</a></div>
<div class="writer-profile">
  <span class="wc-photo">{_writer_card_photo_html(u)}</span>
  <div class="wc-name-row"><span class="wc-name">{escape(name)}</span>
  {VERIFIED_BADGE_SVG if active else ""}
  <a class="wc-edit" href="/writers/{u["id"]}/edit" aria-label="সম্পাদনা">{ICON_EDIT_PENCIL}</a></div>
  <div class="wc-email">{escape(u.get("username", ""))}</div>
  <div class="wc-stats">{views_stat}
    <span class="wc-stat">{ICON_STACKS}<b>{bn_num(st["stories"])}</b> গল্প</span>
    <span class="wc-stat">{ICON_LOVE_HEART}<b>{_compact_num(st["likes"])}</b> প্রতিক্রিয়া</span>
    <span class="wc-stat">{COMMENT_SVG}<b>{_compact_num(st["comments"])}</b> কমেন্ট</span></div>
  <div class="don-line">{ICON_LOVE_HEART} <b>{bn_num(_dn_count)}</b> ভালোবাসা পেয়েছেন{f' · {bn_num(_dn_pend)} অপেক্ষায়' if _dn_pend else ''}</div>
</div>
{_admin_tools}
<div class="sec"><span>গল্প</span></div>
{feed}
"""
    return page(name, "/writers", body, wide=True)


def _writer_edit_form_html(u, user_id):
    """লেখক এডিট ফর্ম — /join ফর্মের মতো সরু মাঝখানের কার্ড, একই
    ঘরের ক্রম (নাম, লিঙ্গ, ছবি, ঠিকানা, মোবাইল, NID, ইমেইল,
    পাসওয়ার্ড), একই পুরো-চওড়া জমা বোতাম। নমুনা লেখা এখানে নেই।"""
    gender = (u.get("gender", "") or "").strip()

    def _sel(val):
        return " selected" if gender == val else ""

    return f"""
<div class="card join-card" style="max-width:480px;margin:24px auto;padding:20px 22px 28px">
  <h2>{escape(u.get("name", ""))}</h2>
  <form method="post" enctype="multipart/form-data">
    <label>নাম</label>
    <input type="text" name="name" placeholder="আপনার নাম" value="{escape(u.get("name", ""))}" required>
    <label>লিঙ্গ</label>
    <select name="gender">
      <option value="">লিঙ্গ</option>
      <option value="মহিলা"{_sel("মহিলা")}>মহিলা</option>
      <option value="পুরুষ"{_sel("পুরুষ")}>পুরুষ</option>
      <option value="অন্যান্য"{_sel("অন্যান্য")}>অন্যান্য</option>
    </select>
    <label>ছবি</label>
    {_edit_photo_field_html(u.get("photo", ""))}
    <label>ঠিকানা</label>
    <input type="text" name="address" placeholder="ঠিকানা" value="{escape(u.get("address", ""))}">
    <label>মোবাইল</label>
    <input type="text" name="mobile" placeholder="মোবাইল নম্বর" value="{escape(u.get("mobile", ""))}">
    <label>NID</label>
    <input type="text" name="nid" placeholder="NID নম্বর" value="{escape(u.get("nid", ""))}">
    <label>ইমেইল (লগইন)</label>
    <input type="email" name="username" placeholder="ইমেইল" value="{escape(u.get("username", ""))}" required>
    <label>নতুন পাসওয়ার্ড (খালি রাখলে আগেরটাই থাকবে)</label>
    <input type="password" name="password" placeholder="নতুন পাসওয়ার্ড">
    <div class="join-submit"><button type="submit" class="btn-solid" style="width:100%">সংরক্ষণ করুন</button></div>
  </form>
  <div style="margin-top:18px;padding-top:16px;border-top:1px solid var(--line);display:flex;gap:10px">
    <form method="post" action="/writers/{user_id}/toggle" style="flex:1">
      <button type="submit" class="wc-admin-btn">{"বন্ধ করুন" if u.get("active", True) else "চালু করুন"}</button>
    </form>
    <form method="post" action="/writers/{user_id}/delete" style="flex:1" onSubmit="return confirm('এই লেখককে মুছে ফেলবেন?')">
      <button type="submit" class="wc-admin-btn danger">মুছুন</button>
    </form>
  </div>
</div>
"""


@app.route("/writers/<int:user_id>/edit", methods=["GET", "POST"])
@admin_required
def edit_writer(user_id):
    """অ্যাডমিন লেখকের প্রোফাইল বদলান — নাম, ছবি, ঠিকানা, মোবাইল, NID,
    লগইন ইমেইল, পাসওয়ার্ড — সবকিছু। নমুনা লেখা এডিটে দেখানো হয় না।"""
    data = load_data()
    u = next((x for x in data.get("users", []) if x.get("id") == user_id), None)
    if not u:
        return page("লেখক পাওয়া যায়নি", "/writers",
                        '<p class="empty">লেখক পাওয়া যায়নি।</p>', back=("/writers", "লেখক লেখিকা")), 404
    if request.method == "POST":
        old_name = u.get("name", "")
        new_email = (request.form.get("username") or "").strip().lower()
        if new_email and new_email != (u.get("username") or "").lower():
            clash = find_user(data, new_email)
            if ("@" not in new_email or new_email == admin_email().lower()
                    or (clash and clash.get("id") != u.get("id"))):
                flash("ইমেইলটি বদলানো যায়নি — সেটি সঠিক নয় বা আগে থেকে আছে")
                return redirect(url_for("edit_writer", user_id=user_id))
            u["username"] = new_email
        u["name"] = (request.form.get("name") or "").strip() or u.get("name", "")
        u["gender"] = (request.form.get("gender") or "").strip()
        u["mobile"] = (request.form.get("mobile") or "").strip()
        u["nid"] = (request.form.get("nid") or "").strip()
        u["address"] = (request.form.get("address") or "").strip()
        # ছবি শুধু আপলোড থেকে আসে (Cloudinary) — লিংক ঘর নেই আর।
        # ছবি দিয়েও আপলোড না হলে কারণটা জানিয়ে মানগুলো রেখে ফর্মেই
        # ফেরত যাওয়া হয় — চুপচাপ "বদলানো হয়েছে" দেখানো হয় না।
        # নমুনা লেখা এডিটে দেখানো হয় না — আবেদনের সময়ের নমুনাই
        # জমা থাকে, এডিটে তা মোছা বা বদলানো যায় না।
        up, up_err = upload_to_cloudinary(request.files.get("photo_file"))
        if up_err and up_err != "no_file":
            flash(_upload_error_message(up_err))
            return page("প্রোফাইল", "/writers", _writer_edit_form_html(u, user_id), back=(f"/writers/{user_id}", "প্রোফাইল"))
        if up:
            u["photo"] = up
        elif (request.form.get("remove_photo") or "") == "1":
            u["photo"] = ""
        new_pw = request.form.get("password") or ""
        if new_pw:
            u["password_hash"] = generate_password_hash(new_pw)
        _rename_author(data, old_name, u["name"])
        save_data(data)
        return redirect(url_for("writers_page"))
    return page("প্রোফাইল", "/writers", _writer_edit_form_html(u, user_id), back=(f"/writers/{user_id}", "প্রোফাইল"))


@app.route("/writers/<int:user_id>/toggle", methods=["POST"])
@admin_required
def toggle_writer(user_id):
    data = load_data()
    u = next((x for x in data.get("users", []) if x.get("id") == user_id), None)
    if u:
        u["active"] = not u.get("active", True)
        save_data(data)
        flash("বন্ধ করা হয়েছে" if not u["active"] else "চালু করা হয়েছে")
    return redirect(url_for("writers_page"))


@app.route("/writers/<int:user_id>/delete", methods=["POST"])
@admin_required
def delete_writer(user_id):
    data = load_data()
    u = next((x for x in data.get("users", []) if x.get("id") == user_id), None)
    if u:
        mine = [s for s in data.get("stories", [])
                if _norm_name(s.get("author")) == _norm_name(u.get("name"))]
        if mine:
            flash("এই লেখকের গল্প আছে — আগে গল্পগুলো সরান, তারপর লেখক মোছা যাবে")
        else:
            data["users"] = [x for x in data["users"] if x["id"] != user_id]
            save_data(data)
            flash("লেখক মোছা হয়েছে")
    return redirect(url_for("writers_page"))


@app.route("/profile", methods=["GET", "POST"])
@login_required
def my_profile():
    """প্রোফাইল পেজ নেই — এটা শুধু ছবি বদলানোর জমার ঠিকানা।
    GET এলে হোমে পাঠায়; প্রোফাইল ড্রপডাউনের ফর্ম ছবি এখানে জমা দেয়।
    নাম/ইমেইল/পাসওয়ার্ড এখানে বদলানো যায় না। fetch-জমা
    (X-Requested-With: fetch) এলে JSON ফেরে — পাতা রিলোড হয় না,
    ব্যর্থ হলে একই ক্রপ রেখে আবার চেষ্টা করা যায়।"""
    if request.method != "POST":
        return redirect(url_for("home"))
    want_json = request.headers.get("X-Requested-With") == "fetch"

    def _done(ok, photo="", err=""):
        if want_json:
            return jsonify({"ok": bool(ok), "photo": photo,
                            "error": err or ""})
        if not ok and err:
            flash(err)
        elif ok:
            flash("ছবি বদলানো হয়েছে")
        return redirect(url_for("home"))

    data = load_data()
    if is_admin():
        settings = data.setdefault("settings", {})
        up, up_err = upload_to_cloudinary(request.files.get("photo_file"))
        if up:
            settings["admin_photo"] = up
        elif (request.form.get("remove_photo") or "") == "1":
            settings["admin_photo"] = ""
        elif up_err and up_err != "no_file":
            return _done(False, err=_upload_error_message(up_err))
        else:
            return _done(False, err="ছবিটি ওঠেনি, আবার চেষ্টা করো")
        save_data(data)
        session["writer_photo"] = settings.get("admin_photo", "")
        return _done(True, photo=session["writer_photo"])
    else:
        u = next((x for x in data.get("users", [])
                  if x.get("id") == session_user()["id"]), None)
        if not u:
            session.clear()
            return redirect(url_for("login"))
        up, up_err = upload_to_cloudinary(request.files.get("photo_file"))
        if up:
            u["photo"] = up
        elif (request.form.get("remove_photo") or "") == "1":
            u["photo"] = ""
        elif up_err and up_err != "no_file":
            return _done(False, err=_upload_error_message(up_err))
        else:
            return _done(False, err="ছবিটি ওঠেনি, আবার চেষ্টা করো")
        save_data(data)
        session["writer_photo"] = u["photo"]
        return _done(True, photo=u["photo"])


@app.route("/admin/settings", methods=["GET", "POST"])
@admin_required
def admin_settings():
    """অ্যাডমিনের ইমেইল ও পাসওয়ার্ড বদলানো — পাসওয়ার্ড বদলাতে বর্তমান
    পাসওয়ার্ড দিতেই হবে। বদলানো তথ্য settings-এ জমা থাকে (Turso/JSON)।"""
    data = load_data()
    settings = data.setdefault("settings", {})
    if request.method == "POST":
        current = request.form.get("current_password") or ""
        new_email = (request.form.get("email") or "").strip()
        new_pw = request.form.get("new_password") or ""
        confirm = request.form.get("confirm_password") or ""
        try:
            _current_ok = _admin_password_ok(current)
        except DataUnavailable:
            _current_ok = None
        if _current_ok is None:
            flash("একটু পরে আবার চেষ্টা করো")
        elif not _current_ok:
            flash("বর্তমান পাসওয়ার্ড ঠিক নয়")
        elif new_pw and new_pw != confirm:
            flash("নতুন পাসওয়ার্ড দুবার এক হয়নি")
        else:
            if "@" in new_email:
                settings["admin_email"] = new_email
            if new_pw:
                settings["admin_password_hash"] = generate_password_hash(new_pw)
            try:
                settings["vat_rate"] = float(request.form.get("vat_rate") or 0) / 100.0
            except (TypeError, ValueError):
                pass
            try:
                settings["site_share_rate"] = float(request.form.get("site_share_rate") or 0) / 100.0
            except (TypeError, ValueError):
                pass
            save_data(data)
            flash("অ্যাডমিনের তথ্য বদলানো হয়েছে")
            return redirect(url_for("admin_settings"))
    cfg = _earn_settings(data)
    body = f"""
<h2>অ্যাডমিন সেটিংস</h2>
<div class="card" style="padding:8px 20px 24px">
  <form method="post">
    <label>ইমেইল</label>
    <input type="email" name="email" value="{escape(admin_email())}" required>
    <label>বর্তমান পাসওয়ার্ড</label>
    <input type="password" name="current_password" placeholder="বর্তমান পাসওয়ার্ড" required>
    <label>নতুন পাসওয়ার্ড (খালি রাখলে আগেরটাই থাকবে)</label>
    <input type="password" name="new_password" placeholder="নতুন পাসওয়ার্ড">
    <label>নতুন পাসওয়ার্ড আবার</label>
    <input type="password" name="confirm_password" placeholder="নতুন পাসওয়ার্ড আবার">
    <label>ভ্যাট — মোট আয়ের শতাংশ</label>
    <input type="number" name="vat_rate" step="0.1" min="0" max="100" value="{round(cfg["vat_rate"] * 100, 1)}">
    <label>ওয়েবসাইটের ভাগ — মোট আয়ের শতাংশ</label>
    <input type="number" name="site_share_rate" step="0.1" min="0" max="100" value="{round(cfg["site_share_rate"] * 100, 1)}">
    <button type="submit" class="btn-solid">সংরক্ষণ করুন</button>
  </form>
</div>
"""
    return page("অ্যাডমিন সেটিংস", "", body, back=("/", "হোম"))


@app.route("/uploads/<path:filename>")
def uploaded_file(filename):
    """আগে সার্ভারে রাখা ছবি পরিবেশন করে (পুরনো /uploads/ লিংক)।
    নতুন ছবি এখানে আর রাখা হয় না — সব Cloudinary-তে যায়।"""
    return send_from_directory(UPLOAD_DIR, filename)


# হোমের অংশ — মেনু/অপেক্ষার সারি ?section= দিয়ে অংশ খোলে; হিসাবের
# ভেতরের ট্যাব (সারসংক্ষেপ/ভালোবাসা/টাকা তোলা) একই পাতায় বদলায়।
_SECTION_JS = """<script>
(function () {
  var params = new URLSearchParams(location.search);
  var section = params.get('section') || '';
  var tab = params.get('tab') || '';
  if (section === 'love' || section === 'withdraw') { tab = section; section = 'earn'; }
  var secs = document.querySelectorAll('[data-subsec]');
  var ess = document.querySelector('[data-home-essentials]');
  if (secs.length) {
    var known = false;
    secs.forEach(function (sec) {
      if (sec.getAttribute('data-subsec') === section) known = true;
    });
    if (section && known) {
      secs.forEach(function (sec) {
        sec.hidden = sec.getAttribute('data-subsec') !== section;
      });
      if (ess) ess.hidden = true;
    } else {
      secs.forEach(function (sec) { sec.hidden = true; });
      if (ess) ess.hidden = false;
    }
  }
  // হিসাবের ভেতরের ট্যাব
  document.querySelectorAll('[data-earn-tabs]').forEach(function (wrap) {
    var btns = wrap.querySelectorAll('[data-earn-tab]');
    var root = wrap.parentElement;
    function show(name) {
      btns.forEach(function (b) {
        b.classList.toggle('active', b.getAttribute('data-earn-tab') === name);
      });
      root.querySelectorAll('[data-earn-pane]').forEach(function (p) {
        p.hidden = p.getAttribute('data-earn-pane') !== name;
      });
    }
    btns.forEach(function (b) {
      b.addEventListener('click', function () { show(b.getAttribute('data-earn-tab')); });
    });
    if (tab) show(tab);
  });
  // গল্প: সাম্প্রতিক/সেরা টগল — একবারে একটা তালিকা।
  document.querySelectorAll('[data-story-toggle]').forEach(function (wrap) {
    var btns = wrap.querySelectorAll('[data-story-list]');
    var root = wrap.parentElement;
    btns.forEach(function (b) {
      b.addEventListener('click', function () {
        btns.forEach(function (x) { x.classList.toggle('active', x === b); });
        root.querySelectorAll('[data-story-pane]').forEach(function (p) {
          p.hidden = p.getAttribute('data-story-pane') !== b.getAttribute('data-story-list');
        });
      });
    });
  });
})();
</script>"""
_SUBNAV_JS = _SECTION_JS


def _withdrawals_card_html(data):
    """টাকা তোলা — অ্যাডমিনের জন্য: অপেক্ষমাণ অনুরোধ (লেখক, তোলা যাবে
    কত, বিকাশ, তারিখ, ৳৫০০ হয়েছে কি না) + দেওয়ার হিসাব।"""
    reqs = sorted(data.get("withdrawals", []),
                  key=lambda w: (w.get("created", ""), w.get("id", 0)), reverse=True)
    pend = [w for w in reqs if (w.get("status") or "pending") == "pending"]
    paid = [w for w in reqs if (w.get("status") or "") == "paid"]
    rows = ""
    for w in pend:
        avail = _writer_available(data, w.get("writer_name", ""))
        due = avail > WITHDRAW_MIN
        rows += (
            f'<div class="adm-row">{avatar_cm(w.get("writer_name", ""))}'
            f'<span class="er-body">'
            f'<span class="er-name">{escape(w.get("writer_name", ""))} · {_taka2(avail)}</span>'
            f'<span class="er-meta">বিকাশ {escape(w.get("bkash", ""))} · {bn_num(escape(w.get("created", "")))} · '
            f'{"দেওয়ার সময় হয়েছে" if due else "এখনো ৳৫০০ হয়নি"}</span>'
            f'</span>'
            + (f'<form method="post" action="/withdrawals/{w.get("id", 0)}/pay" class="wd-pay">'
               f'<input type="text" name="trxid" placeholder="বিকাশ TrxID" aria-label="বিকাশ TrxID" required>'
               f'<button type="submit" class="adm-ok">দিয়েছি</button></form>' if due else '')
            + '</div>'
        )
    log = ""
    for w in paid:
        log += (
            f'<div class="adm-row">{avatar_cm(w.get("writer_name", ""))}'
            f'<span class="er-body">'
            f'<span class="er-name">{escape(w.get("writer_name", ""))} · {_taka2(w.get("amount", 0))}</span>'
            f'<span class="er-meta">TrxID {escape(w.get("trxid", ""))} · {bn_num(escape(w.get("paid_at", "")))} · {escape(w.get("paid_by", ""))}</span>'
            f'</span></div>'
        )
    return (
        '<section class="adm-sec">'
        + (rows or '<p class="adm-empty">কোনো অনুরোধ নেই।</p>')
        + (('<div class="sec"><span>দেওয়ার হিসাব</span></div>' + log) if log else '')
        + '</section>'
    )



def _pending_item(href, icon, label, count):
    badge = (f'<span class="pending-badge">{bn_num(count)}</span>' if count else "")
    return (f'<a class="pending-item" href="{href}">'
            f'<span class="pending-ic">{icon}{badge}</span>'
            f'<span>{label}</span></a>')


def _home_essentials_html(total_amt, views, reactions, comments,
                          story_n, chapter_n, pending_items):
    """হোমে শুধু দরকারি: মোট আয় বড়, ভিউ/প্রতিক্রিয়া/কমেন্ট এক সারি,
    "X গল্প · Y পর্ব" এক লাইন, অপেক্ষার সারি, একটা বড় লেখার বোতাম।"""
    return (
        '<section class="card home-essentials" data-home-essentials>'
        '<div class="home-total-lbl">মোট আয়</div>'
        f'<div class="home-total">{_taka2(total_amt)}</div>'
        '<div class="home-stats-row">'
        f'<div class="home-stat"><b>{bn_num(views)}</b><span>ভিউ</span></div>'
        f'<div class="home-stat"><b>{bn_num(reactions)}</b><span>প্রতিক্রিয়া</span></div>'
        f'<div class="home-stat"><b>{bn_num(comments)}</b><span>কমেন্ট</span></div>'
        '</div>'
        f'<p class="home-count-line">{bn_num(story_n)} গল্প · {bn_num(chapter_n)} পর্ব</p>'
        '<div class="pending-row">' + "".join(pending_items) + '</div>'
        '<a class="btn-primary home-write-btn" href="/write">নতুন গল্প লিখুন</a>'
        '</section>'
    )


def _earn_tabs_html(summary_html, love_html, withdraw_html):
    """হিসাবের ভেতরের ট্যাব: সারসংক্ষেপ / ভালোবাসা / টাকা তোলা।"""
    return (
        '<div><nav class="earn-inner-tabs" data-earn-tabs aria-label="হিসাবের অংশ">'
        '<button type="button" class="earn-tab active" data-earn-tab="summary">সারসংক্ষেপ</button>'
        '<button type="button" class="earn-tab" data-earn-tab="love">ভালোবাসা</button>'
        '<button type="button" class="earn-tab" data-earn-tab="withdraw">টাকা তোলা</button>'
        '</nav>'
        f'<div data-earn-pane="summary">{summary_html}</div>'
        f'<div data-earn-pane="love" hidden>{love_html}</div>'
        f'<div data-earn-pane="withdraw" hidden>{withdraw_html}</div></div>'
    )


def _love_row_html(d, who_html):
    """ভালোবাসার সারি: ডানে বড় অঙ্ক, ছোট "নিশ্চিত" চিহ্ন, নিচে তারিখ;
    TrxID বিবরণে — চাপলেই কপি, দ্বিতীয় লাইনে নয়।"""
    confirmed = (d.get("status") or "pending") == "confirmed"
    mark = ('<span class="love-mark">নিশ্চিত</span>' if confirmed
            else '<span class="love-mark wait">অপেক্ষায়</span>')
    trx = (d.get("trxid") or "").strip()
    trx_html = ""
    if trx:
        trx_html = (f'<details class="trx-details"><summary>বিবরণ</summary>'
                    f'<button type="button" class="trx-copy" data-copy="{escape(trx)}">'
                    f'TrxID {escape(trx)} · কপি করুন</button></details>')
    proof = (f' <a href="{escape(d.get("proof_url"))}" target="_blank" '
             f'rel="noopener">প্রমাণ দেখুন</a>' if d.get("proof_url") else "")
    return (
        f'<div class="love-row">{avatar_cm(d.get("donor_name", ""))}'
        f'<span class="love-main"><span class="love-who">{who_html}</span>'
        f'<span class="love-date">{bn_num(escape(d.get("created", "")))}{proof}</span>'
        f'{trx_html}</span>'
        f'<span class="love-amt"><b>{_taka2(d.get("amount", 0))}</b>{mark}</span></div>'
    )


def admin_home(data):
    """অ্যাডমিন হোম (নতুন থিম) — হোমে শুধু দরকারি; বাকি অংশ মেনু দিয়ে
    খোলে (?section=): অনুমোদন, লেখক, হিসাব (সারসংক্ষেপ/ভালোবাসা/
    টাকা তোলা), চিঠি, গল্প। সংখ্যা সব আসল; টাকার হিসাব আগের মতোই।"""
    today = datetime.now().strftime("%Y-%m-%d")
    stories = data.get("stories", [])
    apps = sorted(data.get("writer_applications", []),
                  key=lambda a: (a.get("created", ""), a.get("id", 0)), reverse=True)
    bookings = sorted(
        [b for b in data.get("ad_bookings", [])
         if (b.get("status") or "pending") == "pending"],
        key=lambda b: (b.get("created", ""), b.get("id", 0)), reverse=True)
    users = sorted(data.get("users", []),
                   key=lambda u: (-_writer_stats(data, u.get("name", ""))["stories"],
                                  (u.get("name") or "").lower()))
    ads_live = sorted([a for a in data.get("ads", []) if _ad_is_live(a, today)],
                      key=lambda a: (a.get("created", ""), a.get("id", 0)), reverse=True)
    er = _earnings(data, stories)
    section = _section_arg()

    # ——— অনুমোদন: প্রতি জমা এক সারি (ছবি, শিরোনাম/নাম, লেখক, সময়),
    # চাপলেই পড়া যায়, নিচে অনুমোদন/বাতিল ———
    app_rows = ""
    for a in apps:
        role = _writer_role(a.get("gender", ""))
        photo = (a.get("photo") or "").strip()
        cover = (f'<img class="approve-cover" src="{escape(cloudinary_thumb(photo, 200))}" alt="" loading="lazy">'
                 if photo else f'<span class="approve-cover" style="display:flex;align-items:center;justify-content:center;font-weight:700;color:var(--maroon)">{escape((a.get("name") or "ল")[:1])}</span>')
        samples = "".join(f'<p>{escape(str(x))}</p>'
                          for x in (a.get("samples") or []) if str(x).strip())
        app_rows += (
            f'<details class="approve-row"><summary>{cover}'
            f'<span class="approve-main"><span class="approve-title">{escape(a.get("name", ""))}</span>'
            f'<span class="approve-meta">{escape((role + " · ") if role else "")}{bn_num(escape(a.get("created", "")))}</span></span></summary>'
            f'<div class="approve-body">'
            f'<p class="meta">{escape(a.get("username", ""))} · {escape(a.get("mobile", ""))}</p>'
            f'{samples}'
            f'<div class="approve-actions">'
            f'<form method="post" action="/writers">'
            f'<input type="hidden" name="form" value="approve_app">'
            f'<input type="hidden" name="app_id" value="{a.get("id", 0)}">'
            f'<button type="submit" class="btn-primary">অনুমোদন</button></form>'
            f'<form method="post" action="/writers" '
            f'onSubmit="return confirm(\'এই আবেদন বাতিল করবেন?\')">'
            f'<input type="hidden" name="form" value="reject_app">'
            f'<input type="hidden" name="app_id" value="{a.get("id", 0)}">'
            f'<button type="submit" class="btn-secondary">বাতিল</button></form>'
            f'</div></div></details>'
        )
    bk_rows = ""
    for b in bookings:
        img = (b.get("image_url") or "").strip()
        cover = (f'<img class="approve-cover" src="{escape(cloudinary_thumb(img, 200))}" alt="" loading="lazy">'
                 if img else '<span class="approve-cover"></span>')
        bk_rows += (
            f'<details class="approve-row"><summary>{cover}'
            f'<span class="approve-main"><span class="approve-title">{escape(b.get("title", "") or b.get("name", ""))}</span>'
            f'<span class="approve-meta">{escape(b.get("name", ""))} · {bn_num(escape(b.get("created", "")))}</span></span></summary>'
            f'<div class="approve-body"><p>{escape(b.get("text", ""))}</p>'
            f'<p class="meta">{escape(_ad_pay_line(b))}</p>'
            f'<div class="approve-actions">'
            f'<form method="post" action="/ads/bookings/{b.get("id", 0)}/approve">'
            f'<button type="submit" class="btn-primary">অনুমোদন</button></form>'
            f'<form method="post" action="/ads/bookings/{b.get("id", 0)}/delete" '
            f'onSubmit="return confirm(\'এই বুকিং বাতিল করবেন?\')">'
            f'<button type="submit" class="btn-secondary">বাতিল</button></form>'
            f'</div></div></details>'
        )
    # ——— গল্প/পর্বের অনুমোদন: লেখকের জমা, পড়ে অনুমোদন/বাতিল ———
    _pend_stories, _pend_chapters = _pending_story_items(data)
    story_rows = ""
    for st in sorted(_pend_stories, key=lambda x: (x.get("created", ""), x.get("id", 0)), reverse=True):
        _cov = (st.get("cover") or "").strip()
        cover = (f'<img class="approve-cover" src="{escape(cloudinary_thumb(_cov, 200))}" alt="" loading="lazy">'
                 if _cov else f'<span class="approve-cover" style="display:flex;align-items:center;justify-content:center;font-weight:700;color:var(--maroon)">{escape((st.get("title") or "গ")[:1])}</span>')
        _body = "".join(f'<p>{escape(c.get("title", ""))}</p>{_story_html(c.get("text", ""))}'
                        for c in (st.get("chapters") or []))
        story_rows += (
            f'<details class="approve-row"><summary>{cover}'
            f'<span class="approve-main"><span class="approve-title">{bn_num(escape(st.get("title", "")))}</span>'
            f'<span class="approve-meta">গল্প · {escape(st.get("author", ""))} · {bn_num(escape(st.get("created", "")))}</span></span></summary>'
            f'<div class="approve-body">{_body or "<p>লেখা নেই।</p>"}'
            f'<div class="approve-actions">'
            f'<form method="post" action="/story/{st.get("id", 0)}/approve">'
            f'<button type="submit" class="btn-primary">অনুমোদন</button></form>'
            f'<form method="post" action="/story/{st.get("id", 0)}/reject" '
            f'onSubmit="return confirm(\'এই গল্প বাতিল করবেন?\')">'
            f'<button type="submit" class="btn-secondary">বাতিল</button></form>'
            f'</div></div></details>'
        )
    for st, ch in sorted(_pend_chapters, key=lambda t: (t[1].get("created", ""), t[0].get("id", 0)), reverse=True):
        _cov = (st.get("cover") or "").strip()
        cover = (f'<img class="approve-cover" src="{escape(cloudinary_thumb(_cov, 200))}" alt="" loading="lazy">'
                 if _cov else f'<span class="approve-cover" style="display:flex;align-items:center;justify-content:center;font-weight:700;color:var(--maroon)">{escape((st.get("title") or "গ")[:1])}</span>')
        story_rows += (
            f'<details class="approve-row"><summary>{cover}'
            f'<span class="approve-main"><span class="approve-title">{bn_num(escape(_episode_label_title(st.get("title", ""), ch.get("title", ""))))}</span>'
            f'<span class="approve-meta">নতুন পর্ব · {escape(st.get("author", ""))} · {bn_num(escape(ch.get("created", "")))}</span></span></summary>'
            f'<div class="approve-body">{_story_html(ch.get("text", ""))}'
            f'<div class="approve-actions">'
            f'<form method="post" action="/story/{st.get("id", 0)}/chapter/{ch.get("id", 0)}/approve">'
            f'<button type="submit" class="btn-primary">অনুমোদন</button></form>'
            f'<form method="post" action="/story/{st.get("id", 0)}/chapter/{ch.get("id", 0)}/reject" '
            f'onSubmit="return confirm(\'এই পর্ব বাতিল করবেন?\')">'
            f'<button type="submit" class="btn-secondary">বাতিল</button></form>'
            f'</div></div></details>'
        )
    pend_rows = story_rows + app_rows + bk_rows
    if not pend_rows:
        pend_rows = '<p class="adm-empty">অনুমোদনের অপেক্ষায় কিছু নেই।</p>'
    lead = ('<section class="card" style="padding:16px">'
            '<div class="sec-head"><h2>অনুমোদন</h2></div>' + pend_rows + '</section>')

    # ——— হিসাব: শেষ ব্যালেন্স বড়, ভাগের বার, লেখকভিত্তিক সারি ———
    total = er["total"]
    fees = er["vat"] + er["site"]
    start_bal = 0.0
    end_bal = max(0.0, start_bal + total - fees)
    fees_txt = ("−" + _taka2(fees)) if fees > 0 else _taka2(0)
    by_author = {}
    for s_ in stories:
        a = (s_.get("author") or "").strip() or "শব্দের শহর"
        by_author[a] = by_author.get(a, 0) + _story_points(s_)
    total_points = sum(by_author.values())
    earn_rows = ""
    for a, v in sorted(by_author.items(), key=lambda kv: (-kv[1], kv[0])):
        pct = round(100 * v / total_points) if total_points else 0
        photo = ""
        for u in users:
            if (u.get("name") or "").strip() == a and (u.get("photo") or "").strip():
                photo = (f'<img class="earn-av" src="{escape(u["photo"])}" alt="" loading="lazy">')
                break
        if not photo:
            photo = avatar_cm(a)
        earn_rows += (
            f'<div class="earn-row">{photo}'
            '<span class="er-body">'
            f'<span class="er-name">{escape(a)}</span>'
            f'<span class="er-meta">{ICON_LOVE_HEART} {bn_num(v)} ভালোবাসা</span>'
            f'<span class="earn-bar"><i style="width:{pct}%"></i></span>'
            '</span>'
            f'<span class="er-amt">{_taka2(er["shares"].get(a, 0.0))}</span></div>'
        )
    zero_line = ('<p class="earn-zero">বিজ্ঞাপন চললে এখানে আয় দেখাবে</p>'
                 if total == 0 else "")
    # চলমান বিজ্ঞাপন — শুধু সত্যিই চলমান (মেয়াদ শেষ এখানে নয়)।
    ads_rows = "".join(_adm_ad_card_html(a) for a in ads_live[:3])
    # ডেমো বিজ্ঞাপন চলমান না হলেও হিসাবের এখানে আলাদা করে দেখা যাবে —
    # আয়ে গোনা নয়, লেবেলসহ। চলমান তালিকায় থাকলে দুবার নয়।
    _live_ids = {a.get("id") for a in ads_live[:3]}
    _demo_ads = [a for a in data.get("ads", [])
                 if a.get("demo") and a.get("id") not in _live_ids]
    _demo_block = ""
    if _demo_ads:
        _demo_block = ('<div class="demo-sep" aria-hidden="true"></div>'
                       + "".join(_adm_ad_card_html(a) for a in _demo_ads))
    ads_block = ('<div class="sec-head" style="margin-top:20px"><h2>চলমান বিজ্ঞাপন</h2>'
                 f'<a class="see-all" href="/ads">সব দেখুন</a></div>'
                 + (ads_rows or '<p class="adm-empty">এখনো কোনো চালু বিজ্ঞাপন নেই।</p>')
                 + _demo_block)
    summary_html = (
        '<section class="card" style="padding:18px">'
        '<div class="sec-head"><h2>হিসাব</h2></div>'
        '<div class="balance-lbl">শেষ ব্যালেন্স</div>'
        f'<div class="balance-big">{_taka2(end_bal)}</div>'
        + zero_line
        + '<div class="split-bar" aria-hidden="true">'
          '<i class="split-writers"></i><i class="split-site"></i><i class="split-vat"></i></div>'
        + '<div class="split-labels">'
        + f'<span>লেখক <b>৬৫%</b> · {_taka2(er["rest"])}</span>'
        + f'<span>ওয়েবসাইট <b>২০%</b> · {_taka2(er["site"])}</span>'
        + f'<span>ভ্যাট <b>১৫%</b> · {_taka2(er["vat"])}</span></div>'
        + earn_rows
        + '<details class="balance-detail"><summary>ব্যালেন্সের বিবরণ</summary>'
        + f'<div class="adm-split"><span>শুরুর ব্যালেন্স</span><b>{_taka2(start_bal)}</b></div>'
        + f'<div class="adm-split"><span>মোট আয়</span><b>{_taka2(total)}</b></div>'
        + f'<div class="adm-split"><span>ফি ও ভ্যাট</span><b>{fees_txt}</b></div>'
        + f'<div class="adm-split"><span>শেষ ব্যালেন্স</span><b>{_taka2(end_bal)}</b></div>'
        + '</details>'
        + '<details class="how-earn"><summary>কীভাবে হিসাব হয়</summary>'
        + '<p class="earn-policy">মোট আয় = চালু বিজ্ঞাপনের আসল টাকা। '
          'ভ্যাট ১৫% ও ওয়েবসাইট ২০% বাদ দিয়ে বাকি ৬৫% লেখকদের, '
          'ভালোবাসা অনুযায়ী (ভিউ ১ · প্রতিক্রিয়া ৩ · কমেন্ট ৪ · শেয়ার ৫)।</p></details>'
        + '<details class="policy-detail"><summary>ভালোবাসা নীতিমালা</summary>'
        + '<p class="earn-policy">পাঠকের ভালোবাসা লেখক সরাসরি বিকাশে পান; '
          'নিশ্চিত হলেই প্রোফাইলে সংখ্যা বাড়ে, টাকার অঙ্ক দেখানো হয় না।</p></details>'
        + ads_block
        + '</section>'
    )

    # ——— ভালোবাসা (অডিট তালিকা) ———
    _dn_all = sorted(data.get("donations", []),
                     key=lambda d: (d.get("created", ""), d.get("id", 0)), reverse=True)
    _dn_rows = "".join(
        _love_row_html(d, f'{escape(d.get("donor_name", ""))} → {escape(d.get("writer_name", ""))}')
        for d in _dn_all)
    donations_card = ('<section class="card" style="padding:16px">'
                      + (_dn_rows or '<p class="adm-empty">এখনো কোনো ভালোবাসা আসেনি।</p>')
                      + '</section>')
    earn_html = _earn_tabs_html(summary_html, donations_card,
                                _withdrawals_card_html(data))

    # ——— লেখক / চিঠি / গল্প ———
    w_cards = "".join(_writer_mini_card_html(u, data) for u in users[:5])
    writers_card = _adm_sec_html(
        "লেখক", len(users), w_cards,
        "এখনো কোনো লেখক নেই।", "সব দেখুন", "/writers")
    _all_letters = sorted(data.get("letters", []),
                          key=lambda lt: (lt.get("created", ""), lt.get("id", 0)), reverse=True)
    if _all_letters:
        letters_card = ('<section class="letters-sec">'
                        '<div class="sec-head">' + LETTER_ICON + '<h2>চিঠি</h2></div>'
                        '<div class="letter-stack">'
                        + _letters_stack_html(data, _all_letters) + '</div></section>')
    else:
        letters_card = ('<section class="letters-sec">'
                        '<div class="sec-head">' + LETTER_ICON + '<h2>চিঠি</h2></div>'
                        '<p class="adm-empty">এখনো কোনো চিঠি আসেনি।</p></section>')
    newest = sorted(stories, key=lambda s_: (s_.get("created", ""), s_.get("id", 0)),
                    reverse=True)[:5]
    top = sorted(stories,
                 key=lambda s_: (_total_reactions(s_) * 3 + len(s_.get("comments", []) or []) * 4
                                 + int(s_.get("views", 0) or 0),
                                 s_.get("created", ""), s_.get("id", 0)),
                 reverse=True)[:5]
    stories_card = (
        '<section class="card" style="padding:16px">'
        '<div class="sec-head"><h2>গল্প</h2>'
        '<a class="see-all" href="/manage/stories">সব দেখুন</a></div>'
        '<div class="story-toggle" data-story-toggle>'
        '<button type="button" class="active" data-story-list="recent">সাম্প্রতিক</button>'
        '<button type="button" data-story-list="top">সেরা</button></div>'
        '<div data-story-pane="recent">'
        + ("".join(_adm_story_card_html(s_, "new") for s_ in newest)
           or '<p class="adm-empty">এখনো কোনো গল্প নেই।</p>')
        + '</div><div data-story-pane="top" hidden>'
        + ("".join(_adm_story_card_html(s_, "top") for s_ in top)
           or '<p class="adm-empty">এখনো কোনো গল্প নেই।</p>')
        + '</div></section>'
    )

    # ——— হোম এসেনশিয়াল + অপেক্ষার সারি ———
    _pub = [s_ for s_ in stories if _is_public_story(s_)]
    tot_ch = sum(len(_public_chapters(s_)) for s_ in _pub)
    tot_views = sum(int(s_.get("views", 0) or 0) for s_ in _pub)
    tot_likes = sum(_total_reactions(s_) for s_ in _pub)
    tot_cmts = sum(len(s_.get("comments", []) or []) for s_ in _pub)
    wd_pend = sum(1 for w in data.get("withdrawals", [])
                  if (w.get("status") or "pending") == "pending")
    essentials = _home_essentials_html(
        total, tot_views, tot_likes, tot_cmts, len(_pub), tot_ch, [
            _pending_item("/?section=approve", NAV_CHECK, "অনুমোদন",
                          len(apps) + len(bookings)
                          + len(_pend_stories) + len(_pend_chapters)),
            _pending_item("/?section=love", _heart(True), "ভালোবাসা", len(_dn_all)),
            _pending_item("/?section=withdraw", NAV_COIN, "টাকা তোলা", wd_pend),
            _pending_item("/?section=letters", NAV_LETTER, "চিঠি", len(_all_letters)),
            _pending_item("/ads", NAV_ADS, "বিজ্ঞাপন বুকিং", len(bookings)),
        ])
    if section:
        essentials = essentials.replace(
            'data-home-essentials>', 'data-home-essentials hidden>', 1)

    def _sec(name, inner):
        hidden = "" if section == name or (name == "earn" and section in ("love", "withdraw")) else " hidden"
        return f'<div class="subsec" data-subsec="{name}"{hidden}>{inner}</div>'

    return (
        '<div class="adm-home">'
        + essentials
        + ("" if section else _demo_strip_html(data))
        + _sec("earn", earn_html)
        + _sec("approve", lead)
        + _sec("writers", writers_card)
        + _sec("letters", letters_card)
        + _sec("stories", _demo_strip_html(data) + stories_card)
        + _SECTION_JS
        + '</div>'
    )


@app.route("/")
def home():
    # হোম — ম্যাগাজিন হোম: একটাই বড় ফিচার হিরো, তার নিচে শান্ত পিল-পরিসংখ্যান,
    # তারপর সাম্প্রতিক গল্পের ছোট সারি। গল্প না থাকলেও হিরোই পাতাটা ধরে রাখে।
    # ফিচার = পিন করা গল্প থাকলে সেটা, না থাকলে সবচেয়ে নতুন গল্প (Substack-এর
    # Feature মোডের মতো)। নমুনা গল্প যোগ করা হয় না — খালি থাকলে খালি হিরোই দেখায়।
    # Turso বন্ধ আর ফলব্যাক খালি হলে (রিডিপ্লয়ের পর) DataUnavailable ওঠে —
    # তখন ৫০০ নয়, লগইনের মতো নরম বার্তা + ৫০৩ দেখাও।
    try:
        data = load_data()
    except DataUnavailable:
        return page("হোম", "/",
                    '<p class="empty">ডেটা পাওয়া যাচ্ছে না, একটু পরে আবার চেষ্টা করো</p>',
                    wide=True), 503
    # ১০ দিন পেরোনো প্রমাণ-ছবি দেখার সময়ই মুছে যায় (লেখা হিসাব থাকে)।
    if _expire_donation_proofs(data):
        try:
            save_data(data)
        except Exception:
            pass
    # অ্যাডমিনের হোম আলাদা — লেখকের হিরো/পরিসংখ্যান/আয় এখানে নেই।
    if is_admin():
        return page("হোম", "/", admin_home(data), wide=True)
    stories = data["stories"]
    # লেখক হোমে শুধু নিজের গল্প, নিজের পরিসংখ্যান, নিজের আয় দেখে।
    if session_user() and not is_admin():
        w = writer_name()
        stories = [s for s in stories if _norm_name(s.get("author")) == _norm_name(w)]
    chapters = sum(len(s.get("chapters", [])) for s in stories)
    likes = sum(_total_reactions(s) for s in stories)
    comments = sum(len(s.get("comments", [])) for s in stories)
    views = sum(s.get("views", 0) for s in stories)
    ordered = [s for _, s in sorted(
        enumerate(stories),
        key=lambda t: (1 if t[1].get("pinned") else 0, t[1].get("created", ""), t[0]),
        reverse=True)]
    # ফিড — একটাই কলাম (গেটওয়ের ফিডের মতো), সব গল্প নতুন থেকে পুরনো।
    # হিরো আর ৩-কলামের সারি নেই। প্রিভিউ ২ লাইন, ছবির কিনারা পর্যন্ত
    # ভরে; লাইন ১-এ গল্পের নিজের লেখা (কপি-নোটিশ নয় — নোটিশ গল্পের
    # পাতায় থাকে)। আরও পড়ুনে প্রথম পর্বের পুরো লেখা খোলে, ডাবল-ক্লিকেও;
    # কমেন্ট থ্রেড + উত্তর + মন্তব্য-ঘর — গল্পের পাতার মতোই, শেয়ার আর
    # আমার তাক বোতাম নেই।
    me = writer_name() if (session_user() and not is_admin()) else ""
    author_gender = next((u.get("gender", "") for u in data.get("users", [])
                          if (u.get("name", "") or "").strip() == (me or "").strip()), "")
    _me_photo = ((session_user() or {}).get("photo", "") or "").strip()
    feed_html = ""
    for s in ordered:
        # লেখা — দুই লাইনের ঝলক + আরও পড়ুন (খুললে প্রথম পর্বের পুরো
        # লেখা), ডাবল-ক্লিকেও খোলে/বন্ধ হয় — গেটওয়ের ফিডের মতোই।
        _lines, _more = _excerpt_parts(s)
        _text_html = ""
        if _lines:
            if _more:
                _full_html = "".join(f'<p>{str(escape(p))}</p>' for p in _feed_preview_paras(s))
                _text_html = (
                    f'<div class="feed-text" ondblclick="if(event.target.closest(\'button\'))return;feedToggleText({s["id"]})">'
                    f'<div id="feed-prev-{s["id"]}"><p class="wh-cap">{str(escape(" ".join(_lines)))}'
                    f' <button type="button" class="feed-more" onclick="feedToggleText({s["id"]}, true)">আরও পড়ুন</button></p></div>'
                    f'<div id="feed-full-{s["id"]}" class="feed-full" hidden>{_full_html}'
                    f'<button type="button" class="feed-more" onclick="feedToggleText({s["id"]}, false)">কম পড়ুন</button></div>'
                    f'</div>'
                )
            else:
                _text_html = f'<p class="wh-cap">{str(escape(" ".join(_lines)))}</p>'
        _cover = (f'<a href="/story/{s["id"]}">'
                  f'<img class="story-cover" src="{escape(cloudinary_thumb(story_cover(s), 800))}" alt="" loading="lazy"></a>'
                  if story_cover(s) else "")
        if _me_photo:
            _head_photo = f'<img src="{escape(_me_photo)}" alt="" loading="lazy">'
        else:
            _head_photo = avatar(me or "লেখক")
        # কমেন্ট থ্রেড + উত্তর + নিজের মন্তব্য-ঘর — গল্পের পাতার মতোই।
        _comments_html = _comments_thread_html(s, data, author_gender, feed=True)
        _me_name, _me_role = _commenter_role(s)
        _me_cphoto = _comment_photo({"name": _me_name, "role": _me_role}, s, data) if _me_role in ("writer", "admin") else ""
        _comment_form = (
            f'<div class="cbox">{commenter_avatar(_me_name, _me_role, _me_cphoto)}'
            f'<form method="post" action="/story/{s["id"]}/comment" class="cbox-body">'
            f'<textarea name="text" rows="1" placeholder="মন্তব্য লিখুন…" aria-label="মন্তব্য" required></textarea>'
            f'<div class="cbox-foot"><button type="submit">পাঠান</button></div>'
            f'</form></div>'
        )
        feed_html += (
            f'<article class="card feed-post wh-post">'
            f'<div class="pv-feedhead">{_head_photo}'
            f'<div class="pv-who"><span class="wh-who-name"><b>{escape(me or (s.get("author") or ""))}</b>'
            f'{VERIFIED_BADGE_SVG}</span>'
            f'<span>{bn_num(escape(s.get("created", "")))}</span></div></div>'
            f'{_cover}'
            f'<h3><a href="/story/{s["id"]}">{bn_num(escape(s.get("title", "")))}</a>{_demo_pill(s)}{_status_pill(s)}</h3>'
            f'{_text_html}'
            + _card_footer(s)
            + _comments_html
            + _comment_form
            + '</article>'
        )
    if feed_html:
        feed_html += (
            '<script>'
            'function feedToggleText(id, open) {'
            '  var p = document.getElementById("feed-prev-" + id);'
            '  var f = document.getElementById("feed-full-" + id);'
            '  if (!p || !f) return;'
            '  var show = (open === undefined) ? f.hidden : open;'
            '  p.hidden = show; f.hidden = !show;'
            '}'
            'function feedReplyTo(sid, idx, name) {'
            '  var form = document.getElementById("reply-form-" + sid + "-" + idx);'
            '  if (!form) return;'
            '  var show = form.style.display === "none";'
            '  form.style.display = show ? "" : "none";'
            '  if (show) { var box = form.querySelector("textarea"); if (box) box.focus(); }'
            '}'
            '</script>'
        )
    if not feed_html:
        feed_html = (
            '<div class="hero home-hero hero-empty">'
            '<div class="hero-big">শ</div><div class="hero-rule"></div>'
            '<div class="hero-title">শব্দের শহর</div>'
            '<p class="hero-meta">এখনো কোনো গল্প নেই</p>'
            '<a class="hero-cta" href="/write">প্রথম গল্প লিখুন</a>'
            '</div>'
        )

    # আয় — লেখিকার নিজের হিসাব, সব বিবরণ এক জায়গায়: কত এলো, কত গেল
    # (ভ্যাট + ওয়েবসাইটের ভাগ), বাকিটা আর আমার ভাগ, আজকের হিসাব।
    # বিজ্ঞাপন না চললে সব ৳০ — কোনো অঙ্ক বানানো হয় না।
    # ভাগ সব লেখকের ভালোবাসা অনুযায়ী — উপরের `stories` নিজের গল্পে
    # ছেঁকে নেওয়া; সেটা দিয়ে হিসাব করলে নিজেই ১০০% পেয়ে যেত।
    # তাই আয়ের হিসাব সবসময় সব গল্প দিয়ে, নিজের ভাগটা তারপর বেছে নেওয়া।
    er = _earnings(data, data["stories"])
    _me_share = er["shares"].get(me, 0.0) if me else er["rest"]
    _me_today = er["today_shares"].get(me, 0.0) if me else er["today_total"]
    _me_points = sum(_story_points(s) for s in stories)
    # টাকা তোলা — শুধু লগইন করা লেখকের জন্য: একটাই বোতাম, চাপলেই
    # অ্যাডমিনকে খোঁচা যায়। বিকাশ নম্বর /join-এই দেওয়া আছে, আর
    # চাওয়া হয় না। ৳৫০০-র ওপরে হলেই পুরো টাকা দেওয়া হয়।
    _wd_html = ""
    if session_user() and not is_admin() and me:
        _wd_paid = _withdraw_paid_total(data, me)
        _wd_avail = max(0.0, round(_me_share - _wd_paid, 2))
        _wd_pend = next((w for w in data.get("withdrawals", [])
                         if int(w.get("writer_id") or 0) == int((session_user() or {}).get("id") or 0)
                         and (w.get("status") or "pending") == "pending"), None)
        _wd_rows = ""
        if _wd_paid > 0:
            _wd_rows += '<div class="earn-detail"><span>তোলা হয়েছে</span><span>' + _taka2(_wd_paid) + '</span></div>'
        _wd_rows += '<div class="earn-detail earn-avail"><span>তোলা যাবে</span><span>' + _taka2(_wd_avail) + '</span></div>'
        if _wd_pend:
            _wd_rows += '<div class="wd-status">অনুরোধ পাঠানো হয়েছে — অ্যাডমিন জানেন</div>'
        else:
            _wd_rows += ('<form method="post" action="/withdrawals/request" class="wd-form">'
                         '<button type="submit" class="wd-btn">টাকা তুলুন</button></form>')
        if _wd_avail <= WITHDRAW_MIN:
            _wd_rows += '<p class="wd-note">৳৫০০ হলে টাকা তোলা যাবে</p>'
        _wd_html = '<div class="wd-box">' + _wd_rows + '</div>'
    _wd_paid_total = _withdraw_paid_total(data, me) if me else 0.0
    _balance = max(0.0, round(_me_share - _wd_paid_total, 2))
    _summary_html = (
        '<section class="card" style="padding:18px">'
        '<div class="sec-head"><h2>হিসাব</h2></div>'
        '<div class="balance-lbl">শেষ ব্যালেন্স</div>'
        f'<div class="balance-big">{_taka2(_balance)}</div>'
        '<div class="earn-detail earn-mine"><span>আমার ভাগ (৬৫%)</span><span>' + _taka2(_me_share) + '</span></div>'
        '<div class="earn-detail"><span>আমার ভালোবাসা</span><span>' + ICON_LOVE_HEART + ' ' + bn_num(_me_points) + '</span></div>'
        '<div class="earn-detail"><span>আজকের ভাগ</span><span>' + _taka2(_me_today) + '</span></div>'
        '<details class="balance-detail"><summary>ব্যালেন্সের বিবরণ</summary>'
        '<div class="adm-split"><span>মোট আয়</span><b>' + _taka2(er["total"]) + '</b></div>'
        '<div class="adm-split"><span>তোলা হয়েছে</span><b>' + _taka2(_wd_paid_total) + '</b></div>'
        '<div class="adm-split"><span>শেষ ব্যালেন্স</span><b>' + _taka2(_balance) + '</b></div>'
        '</details>'
        '<details class="how-earn"><summary>কীভাবে হিসাব হয়</summary>'
        '<p class="earn-policy">বিজ্ঞাপনের আসল আয় থেকে ভ্যাট ও ওয়েবসাইটের '
        'ভাগ বাদ দিয়ে বাকিটা লেখকদের মধ্যে ভালোবাসা অনুযায়ী ভাগ হয়।</p></details>'
        '<details class="policy-detail"><summary>ভালোবাসা নীতিমালা</summary>'
        '<p class="earn-policy">পাঠকের ভালোবাসা সরাসরি বিকাশে আসে; নিজে '
        'যাচাই করে নিশ্চিত করলেই প্রোফাইলে সংখ্যা বাড়ে।</p></details>'
        '</section>'
    )
    # অ্যাডমিনের বার্তা — সম্পাদনার অনুরোধ / রেস্ট্রিকশন। লেখক হোমে
    # দেখে; দেখা মাত্র পড়া হিসেবে চিহ্নিত হয়।
    _notices_html = ""
    if session_user() and not is_admin():
        _w = writer_name()
        _mine = [n for n in data.get("writer_notices", [])
                 if (n.get("writer_name", "") or "").strip() == _w.strip()]
        _mine.sort(key=lambda n: n.get("created", ""), reverse=True)
        if _mine:
            _rows = ""
            for n in _mine:
                _label = {"edit_request": "সম্পাদনার অনুরোধ",
                          "story_approved": "গল্প অনুমোদন",
                          "story_rejected": "গল্প বাতিল"}.get(
                              n.get("type"), "রেস্ট্রিকশন")
                _link = (f' <a href="/story/{n.get("story_id", 0)}">গল্পটি দেখুন →</a>'
                         if n.get("story_id") else "")
                _rows += (f'<div class="cmt"><div class="comment"><div class="cbody"><div class="cbubble">'
                          f'<b>{escape(_label)}</b> '
                          f'<span class="meta">{bn_num(escape(n.get("created", "")))}</span>'
                          f'<p>{escape(n.get("text", ""))}</p>{_link}</div></div></div></div>')
            _notices_html = ('<div class="card list">' + _rows + '</div>')
            _changed = False
            for n in _mine:
                if not n.get("read"):
                    n["read"] = True
                    _changed = True
            if _changed:
                try:
                    save_data(data)
                except Exception:
                    pass
    # ভালোবাসা — লেখকের নিজের পাতা: নিশ্চিত ভালোবাসার সংখ্যা (কতবার
    # পাঠানো হয়েছে — টাকার অঙ্ক নয়)। নিশ্চিতের অপেক্ষায় থাকাগুলো
    # কনফার্মেশন বাটনের নিচে লুকিয়ে থাকে — বাটনে চাপলে ফর্ম খোলে
    # (বিকাশের মেসেজের স্ক্রিনশট + টিক, দুটোই লাগে; ছাড়া নিশ্চিত
    # হয় না, তাই ফাঁকা ভালোবাসা জমে না)।
    _donations_html = ""
    if session_user() and not is_admin():
        _me_id = (session_user() or {}).get("id")
        _mine_dn = _donations_for_writer(data, writer_id=_me_id, writer_name=me)
        _dn_count = sum(1 for d in _mine_dn if (d.get("status") or "pending") == "confirmed")
        _pend_rows = ""
        for d in _mine_dn:
            if (d.get("status") or "pending") != "pending":
                continue
            _pend_rows += (
                f'<div class="don-row">{avatar_cm(d.get("donor_name", ""))}'
                f'<div class="don-row-body">'
                f'<div class="don-row-top"><b>{escape(d.get("donor_name", ""))}</b>'
                f'<span class="don-amt">{_taka2(d.get("amount", 0))}</span></div>'
                f'<div class="don-row-meta">{bn_num(escape(d.get("created", "")))}</div>'
                f'<details class="trx-details"><summary>বিবরণ</summary>'
                f'<button type="button" class="trx-copy" data-copy="{escape(d.get("trxid", ""))}">TrxID {escape(d.get("trxid", ""))} · কপি করুন</button>'
                f'<span class="meta"> {escape(d.get("sender_mobile", ""))}</span></details>'
                f'<form method="post" action="/donations/{d.get("id", 0)}/confirm" enctype="multipart/form-data" class="don-confirm">'
                f'<label class="don-file">বিকাশের মেসেজের স্ক্রিনশট<input type="file" name="proof" accept="image/*" required></label>'
                f'<label class="don-tick"><input type="checkbox" name="received" value="1" required>টাকা পেয়েছি</label>'
                f'<button type="submit" class="adm-ok">নিশ্চিত করুন</button>'
                f'</form></div></div>'
            )
        _pend_n = sum(1 for d in _mine_dn if (d.get("status") or "pending") == "pending")
        _conf_rows = "".join(
            _love_row_html(d, escape(d.get("donor_name", "")))
            for d in _mine_dn if (d.get("status") or "pending") == "confirmed")
        _donations_html = (
            '<div class="card list don-box">'
            f'<div class="don-total">{ICON_LOVE_HEART} <b>{bn_num(_dn_count)}</b></div>'
            '<details class="don-confirm-box">'
            '<summary class="don-confirm-btn">কনফার্মেশন'
            + (f' <span class="don-pend">{bn_num(_pend_n)}</span>' if _pend_n else '')
            + '</summary><div class="don-pend-list">'
            + (_pend_rows or '<p class="adm-empty">নিশ্চিতের অপেক্ষায় কিছু নেই।</p>')
            + '</div></details>'
            + _conf_rows
            + '<p class="don-note">প্রমাণের ছবি ১০ দিন রাখা হয়</p></div>'
        )
    # চিঠি — লেখকের সব গল্পের সব চিঠি, নতুন থেকে পুরনো; এখানেই পড়ে।
    # চিঠি একমুখী — উত্তর-ঘর নেই; লেখক মন্তব্যে বা গল্পে উত্তর দেয়।
    _letters_html = ""
    if session_user() and not is_admin():
        _my_ids = {s.get("id") for s in stories}
        _mine_lt = sorted(
            [lt for lt in data.get("letters", [])
             if lt.get("story_id") in _my_ids
             or (lt.get("writer_name", "") or "").strip() == (me or "").strip()],
            key=lambda lt: (lt.get("created", ""), lt.get("id", 0)), reverse=True)
        if _mine_lt:
            _letters_html = ('<div class="letter-stack">' + _letters_stack_html(data, _mine_lt) + '</div>')
        else:
            _letters_html = ('<div class="letter-empty">'
                             '<p>এখনো কোনো চিঠি আসেনি</p></div>')
    # হোমে শুধু দরকারি; বাকি অংশ মেনু/অপেক্ষার সারি দিয়ে খোলে।
    _section = _section_arg()
    _letters_n = len(_mine_lt) if (session_user() and not is_admin()) else 0
    _notices_n = len(_mine) if (session_user() and not is_admin() and _notices_html) else 0
    _love_pend_n = _pend_n if (session_user() and not is_admin()) else 0
    _wd_pend_n = 1 if (session_user() and not is_admin() and me and _wd_pend) else 0
    _essentials = _home_essentials_html(
        _me_share, views, likes, comments, len(stories), chapters, [
            _pending_item("/?section=letters", NAV_LETTER, "চিঠি", _letters_n),
            _pending_item("/?section=love", _heart(True), "ভালোবাসা", _love_pend_n),
            _pending_item("/?section=notices", ICON_CHAT, "বার্তা", _notices_n),
            _pending_item("/?section=withdraw", NAV_COIN, "টাকা তোলা", _wd_pend_n),
        ])
    if _section:
        _essentials = _essentials.replace(
            'data-home-essentials>', 'data-home-essentials hidden>', 1)
    _earn_html = _earn_tabs_html(
        _summary_html,
        _donations_html or '<p class="adm-empty">এখনো কোনো ভালোবাসা আসেনি।</p>',
        ('<section class="card" style="padding:16px">' + _wd_html + '</section>')
        if _wd_html else '<p class="adm-empty">টাকা তোলার কিছু নেই।</p>')

    def _wsec(name, inner):
        hidden = "" if _section == name or (name == "earn" and _section in ("love", "withdraw")) else " hidden"
        return f'<div class="subsec" data-subsec="{name}"{hidden}>{inner}</div>'

    _letters_sec_inner = (
        '<section class="letters-sec">'
        '<div class="sec-head">' + LETTER_ICON + '<h2>চিঠি</h2></div>'
        + (_letters_html or '<p class="adm-empty">এখনো কোনো চিঠি আসেনি।</p>')
        + '</section>')
    _notices_sec_inner = (
        '<section class="card" style="padding:16px">'
        '<div class="sec-head"><h2>বার্তা</h2></div>'
        + (_notices_html or '<p class="adm-empty">কোনো বার্তা নেই।</p>')
        + '</section>')
    _stories_sec_inner = (
        _demo_strip_html(data, own_author=me)
        + '<div class="sec-head"><h2>আমার গল্প</h2></div>' + feed_html)
    body = (
        _essentials
        + ("" if _section else _demo_strip_html(data, own_author=me))
        + _wsec("earn", _earn_html)
        + _wsec("letters", _letters_sec_inner)
        + _wsec("notices", _notices_sec_inner)
        + _wsec("stories", _stories_sec_inner)
        + _SECTION_JS
    )
    return page("হোম", "/", body, wide=True)


# খোঁজার বারের ম্যাগনিফায়ার — _icon() দিয়েই বানানো, করিমের নকশার মতো।
ICON_SEARCH = _icon('<circle cx="11" cy="11" r="7"/><path d="M21 21l-4.3-4.3"/>', 18)

# লেখক-কার্ডের আইকন — ব্যবহারকারীর ইলাস্ট্রেটর SVG
# (workspace/user/files/Untitled-1.svg) থেকে নেওয়া আসল path হুবহু;
# শুধু ব্যাজের #ba497b → সাইটের রোজ #DD2D4A। ছবি (embedded <image>)
# নেওয়া হয়নি — প্রত্যেক কার্ডে লেখকের নিজের ছবি বসে।
VERIFIED_BADGE_SVG = ('<span class="wc-verified" title="ভেরিফায়েড লেখক">'
    '<svg viewBox="0 0 64.41 65.33" aria-hidden="true"><g transform="translate(-1008.99 -1358.48)"><path fill="#DD2D4A" d="M1068.69,1382.81l-.96-.46c-3.35-1.6-5.23-5.23-4.6-8.89l.18-1.05c1.15-6.65-5.71-11.81-11.78-8.86l-.96.47c-3.34,1.63-7.35.83-9.81-1.95l-.71-.8c-4.48-5.05-12.79-2.9-14.27,3.69l-.23,1.04c-.81,3.62-3.93,6.26-7.64,6.46l-1.07.06c-6.74.35-10.24,8.19-6.01,13.45l.67.83c2.33,2.89,2.44,6.98.28,10l-.62.87c-3.93,5.49.02,13.12,6.77,13.09h1.07c3.71-.02,6.98,2.44,8,6.01l.29,1.03c1.85,6.49,10.27,8.16,14.45,2.87l.66-.84c2.3-2.91,6.26-3.94,9.69-2.5l.98.41c6.23,2.61,12.78-2.94,11.25-9.51l-.24-1.04c-.84-3.62.83-7.35,4.08-9.13l.94-.51c5.92-3.24,5.67-11.83-.42-14.73Z"/><polyline fill="none" stroke="#fff" stroke-width="5" stroke-linecap="round" stroke-linejoin="round" points="1029.5 1391.15 1037.65 1399.29 1053.45 1383.49"/></g></svg>'
    "</span>")
ICON_EDIT_PENCIL = '<svg viewBox="0 0 52.86 54.0" aria-hidden="true"><g transform="translate(-1132.06 -1364.15)"><path fill="currentColor" d="M1147.54,1389.65l23-23.04c1.59-1.59,3.71-2.46,5.97-2.46s4.36.87,5.95,2.46c1.59,1.59,2.46,3.7,2.46,5.95s-.87,4.36-2.46,5.95l-22.99,22.99-11.77.13-.16-11.99ZM1151.39,1397.85l6.47-.08,16.92-16.9-6.59-6.59-16.88,16.9.08,6.67ZM1177.44,1378.22l2.35-2.35c.89-.89,1.37-2.06,1.37-3.32,0-1.24-.49-2.41-1.37-3.27-.89-.89-2.06-1.37-3.31-1.37s-2.41.47-3.31,1.37l-2.34,2.34,6.6,6.6Z"/><path fill="currentColor" d="M1146.76,1418.15c-8.11,0-14.7-6.6-14.7-14.7v-21.44c0-8.11,6.6-14.7,14.7-14.7h9.07c1.44,0,2.6,1.17,2.6,2.6s-1.17,2.6-2.6,2.6h-9.07c-5.23,0-9.49,4.26-9.49,9.49v21.44c0,5.23,4.26,9.49,9.49,9.49h21.44c5.23,0,9.49-4.26,9.49-9.49v-11.36c0-1.44,1.17-2.6,2.6-2.6s2.6,1.17,2.6,2.6v11.36c0,8.11-6.6,14.7-14.7,14.7h-21.44Z"/></g></svg>'
ICON_INSTAGRAM = '<svg viewBox="0 0 52.78 52.78" aria-hidden="true"><g transform="translate(-554.56 -1564.72)"><path fill="currentColor" d="M580.95,1607.79c-9.2,0-16.68-7.48-16.68-16.68s7.48-16.68,16.68-16.68,16.68,7.48,16.68,16.68-7.48,16.68-16.68,16.68ZM580.95,1579.43c-6.44,0-11.68,5.24-11.68,11.68s5.24,11.68,11.68,11.68,11.68-5.24,11.68-11.68-5.24-11.68-11.68-11.68Z"/><path fill="currentColor" d="M593.15,1617.5h-24.4c-7.83,0-14.19-6.37-14.19-14.19v-24.4c0-7.83,6.37-14.19,14.19-14.19h24.4c7.83,0,14.19,6.37,14.19,14.19v24.4c0,7.83-6.37,14.19-14.19,14.19ZM568.75,1569.72c-5.07,0-9.19,4.12-9.19,9.19v24.4c0,5.07,4.12,9.19,9.19,9.19h24.4c5.07,0,9.19-4.12,9.19-9.19v-24.4c0-5.07-4.12-9.19-9.19-9.19h-24.4Z"/></g></svg>'
ICON_STACKS = '<svg viewBox="0 0 58.12 57.49" aria-hidden="true"><g transform="translate(-804.16 -1562.37)"><path fill="currentColor" d="M852.9,1619.86h-25.27c-5.18,0-9.38-4.21-9.38-9.38v-25.27c0-5.18,4.21-9.38,9.38-9.38h25.27c5.17,0,9.38,4.21,9.38,9.38v25.27c0,5.18-4.21,9.38-9.38,9.38ZM827.63,1581.96c-1.79,0-3.25,1.46-3.25,3.25v25.27c0,1.79,1.46,3.25,3.25,3.25h25.27c1.79,0,3.25-1.46,3.25-3.25v-25.27c0-1.79-1.46-3.25-3.25-3.25h-25.27Z"/><path fill="currentColor" d="M813.19,1606.65c-1.39,0-2.65-.95-2.98-2.36l-5.8-24.59c-.57-2.44-.16-4.96,1.16-7.09s3.39-3.62,5.84-4.19l24.59-5.8c2.44-.57,4.96-.16,7.09,1.16,2.13,1.32,3.62,3.39,4.19,5.83.39,1.65-.63,3.3-2.28,3.69-1.64.39-3.3-.63-3.69-2.28-.41-1.75-2.17-2.84-3.9-2.43l-24.59,5.8c-.85.2-1.57.71-2.03,1.45-.46.74-.6,1.61-.4,2.45l5.8,24.59c.39,1.65-.63,3.3-2.28,3.69-.24.06-.47.08-.71.08Z"/></g></svg>'


@app.route("/stories")
def stories_redirect():
    # পুরনো /stories লিংক (বুকমার্ক/হোম) ভাঙবে না — ব্যবস্থাপনার পাতায় পাঠায়।
    return redirect("/manage/stories")


# গল্প পরিচালনা — মালিক/লেখকের কাজের পাতা (খোঁজা, সম্পাদনা, মোছা,
# নতুন গল্প)। পাঠকের গল্পের তালিকা এখানে আর নেই — সেটা গেটওয়েতে।
@app.route("/manage/stories")
@login_required
def manage_stories():
    data = load_data()
    stories = [s for _, s in sorted(enumerate(data["stories"]), key=lambda t: (t[1].get("created", ""), t[0]), reverse=True)]
    if session_user() and not is_admin():
        w = writer_name()
        stories = [s for s in stories if _norm_name(s.get("author")) == _norm_name(w)]
    if not stories:
        body = ('<div class="sec-head stories-head"><h2>গল্প</h2></div>'
                '<p class="adm-empty">এখনো কোনো গল্প নেই।</p>'
                '<p style="text-align:center"><a class="btn-primary" href="/write">প্রথম গল্প লিখুন</a></p>')
    else:
        def _row(s):
            row_cover = (
                f'<img class="story-list-cover" src="{escape(cloudinary_thumb(story_cover(s), 200))}" alt="">'
                if story_cover(s) else
                f'<span class="story-list-cover">{escape(cover_initial(s))}</span>')
            author = escape(s.get("author", "")) or "লেখক"
            edit_link = (f'<a class="mini-btn" href="/story/{s["id"]}/edit">সম্পাদনা</a>'
                         if user_can_edit_story(s) else "")
            delete_form = (
                f'<form method="post" action="/story/{s["id"]}/delete" '
                f'onSubmit="return confirm(\'এই গল্পটি মুছে ফেলবেন?\')">'
                f'<button type="submit" class="mini-btn danger">মুছুন</button></form>'
                if user_can_edit_story(s) else "")
            meta = (f'{author} · {_episode_count_meta(s)}'
                    f'{bn_num(s.get("views", 0))} ভিউ · '
                    f'{bn_num(_total_reactions(s))} প্রতিক্রিয়া · '
                    f'{bn_num(len(s.get("comments", [])))} কমেন্ট')
            return (
                f'<div class="story-item story-list-row" data-story-title="{escape(s["title"])}">'
                f'{row_cover}<span class="story-list-main">'
                f'<a class="story-list-title" href="/story/{s["id"]}">{bn_num(escape(s["title"]))}{_demo_pill(s)}{_status_pill(s)}</a>'
                f'<span class="story-list-meta">{meta}</span></span>'
                f'<span class="row-actions">{edit_link}{delete_form}</span></div>'
            )
        best = sorted(stories,
                      key=lambda s: (_total_reactions(s) * 3
                                     + len(s.get("comments", []) or []) * 4
                                     + int(s.get("views", 0) or 0),
                                     s.get("created", ""), s.get("id", 0)),
                      reverse=True)
        body = (
            '<div class="sec-head stories-head"><h2>গল্প</h2>'
            '<a class="btn-secondary" href="/write">নতুন গল্প</a></div>'
            '<div class="story-toggle stories-toggle" data-story-toggle>'
            '<button type="button" class="active" data-story-list="recent">সাম্প্রতিক</button>'
            '<button type="button" data-story-list="top">সেরা</button></div>'
            f'<div class="sl-tools stories-tools"><div class="searchbar">{ICON_SEARCH}'
            '<span class="search-div" aria-hidden="true"></span>'
            '<input type="search" id="storySearch" placeholder="গল্প খুঁজুন…" aria-label="গল্প খুঁজুন"></div></div>'
            '<div class="stories-pane" data-story-pane="recent"><div class="sl-list">'
            + "".join(_row(s) for s in stories) + '</div></div>'
            '<div class="stories-pane" data-story-pane="top" hidden><div class="sl-list">'
            + "".join(_row(s) for s in best) + '</div></div>'
            '<p class="empty" id="searchEmpty" style="display:none">খুঁজে পাওয়া যায়নি।</p>'
            f'<script>{STORY_SEARCH_JS}</script>' + _SECTION_JS)
    return page("গল্প", "/manage/stories", body, back=("/", "হোম"))


# লেখকের নামের লাতিন↔বাংলা রূপ — গল্পের author লাতিনে (Zakiya
# Shanta) আর লেখকের অ্যাকাউন্টের নাম বাংলায় (জাকিয়া শান্তা) হলে
# দুটোকে একই লেখক বলে চেনা যায়। গেটওয়ের AUTHOR_ALIASES-এর সঙ্গে
# মিলিয়ে রাখো; নতুন লাতিন-নামের লেখক এলে এখানেও তার বাংলা রূপ যোগ করো।
AUTHOR_ALIASES = {"Zakiya Shanta": ["জাকিয়া শান্তা", "জাকিয়া", "শান্তা"]}


def _author_names_match(a, b):
    """দুটি নাম একই লেখক কি না — ফাঁকা/ইউনিকোডের ফারাক (_norm_name)
    আর লাতিন↔বাংলা রূপ (AUTHOR_ALIASES) সহ্য করে। খালি নাম কখনো মেলে না।"""
    na, nb = _norm_name(a), _norm_name(b)
    if not na or not nb:
        return False
    if na == nb:
        return True

    def _variants(n):
        vs = {n}
        for key, aliases in AUTHOR_ALIASES.items():
            nk = _norm_name(key)
            aks = {_norm_name(x) for x in aliases}
            if n == nk:
                vs |= aks
            elif n in aks:
                vs.add(nk)
        return vs

    return bool(_variants(na) & _variants(nb))


def _validated_comment_role(c, story):
    """জমা রাখা role আদৌ বিশ্বাসযোগ্য কি না — নাম দিয়ে যাচাই।
    ব্যাজ কখনো টাইপ করা নাম থেকে আসে না; জমা role-ও নামের সঙ্গে
    না মিললে ধরা হয় না — পুরোনো ভুল role থাকলেও ব্যাজ/ছবি ওঠে না।
    লেখক-ব্যাজ: নাম গল্পের লেখকের নাম (বা তার রূপ) হতে হবে;
    অ্যাডমিন-ব্যাজ: নাম 'অ্যাডমিন' হতে হবে।"""
    role = (c.get("role", "") or "")
    name = (c.get("name", "") or "").strip()
    if role == "admin":
        return "admin" if name == "অ্যাডমিন" else ""
    if role == "writer":
        return "writer" if _author_names_match(name, story.get("author", "")) else ""
    return ""


def _commenter_role(story):
    """কমেন্ট/রিপ্লাই দেওয়ার সময় পোস্টারের পরিচয় — সেশন থেকেই,
    টাইপ করা নাম থেকে নয়। লগইন করা অ্যাডমিন বা এই গল্পের লেখক
    হলেই ব্যাজের যোগ্য; বাকিরা পাঠক, ব্যাজ পায় না।"""
    u = session_user()
    if not u:
        return "", ""
    if u.get("role") == "admin":
        return "অ্যাডমিন", "admin"
    w = (u.get("name") or "").strip()
    if w and _author_names_match(w, story.get("author", "")):
        return w, "writer"
    return w, ""


def comment_badge(role, gender=""):
    """কমেন্ট/রিপ্লাইয়ের পাশের ব্যাজ — যাচাই-করা role থেকে
    (_validated_comment_role দিয়ে নাম মিলিয়ে দেওয়া); কাঁচা জমা
    role এখানে সরাসরি আসে না। লেখক/লেখিকা বা অ্যাডমিন ছাড়া ব্যাজ নেই।"""
    if role == "admin":
        return '<span class="author-badge">অ্যাডমিন</span>'
    if role == "writer":
        return '<span class="author-badge">' + ("লেখিকা" if (gender or "").strip() == "মহিলা" else "লেখক") + '</span>'
    return ""


def _card_footer(s):
    """গল্প-কার্ডের ফুটার — ঠিক তিনটি: প্রতিক্রিয়া + কমেন্ট + ভিউ।
    প্রতিটি নিজের আইকন + সংখ্যা, কোনো শব্দ নেই। প্রতিক্রিয়া চাপলে
    Love/Like/Sad/Haha পিকার (গেটওয়েরই আইকন); সংখ্যায় চাপলে কে
    কী দিয়েছে দেখায়। আলাদা Love-সারি নেই — Love প্রতিক্রিয়ারই
    এক ধরন, প্রতিক্রিয়ার ভেতরেই থাকে।"""
    r = _reactions_of(s)
    total = _total_reactions(s)
    _pick = "".join(
        f'<form method="post" action="/story/{s["id"]}/react">'
        f'<input type="hidden" name="kind" value="{_k}">'
        f'<button type="submit" title="{_t}" data-react-pick="{_k}">{_ic}</button></form>'
        for _k, _t, _ic in (("like", "Like", ICON_REACT_LIKE),
                            ("sad", "Sad", ICON_REACT_SAD),
                            ("haha", "Haha", ICON_REACT_HAHA),
                            ("angry", "Angry", ICON_REACT_ANGRY)))
    react = (
        f'<div class="react-wrap card-react" data-react-wrap data-story="{s["id"]}">'
        f'<form method="post" action="/story/{s["id"]}/react" class="react-main">'
        f'<input type="hidden" name="kind" value="like">'
        f'<button type="submit" class="react-btn" data-react-btn aria-label="প্রতিক্রিয়া দিন">'
        f'<span class="react-ic" data-react-ic>{ICON_REACT_LIKE_OFF}</span></button></form>'
        f'<div class="react-picker" data-react-picker>{_pick}</div>'
        f'<button type="button" class="react-count" data-react-who '
        f'aria-label="কে প্রতিক্রিয়া দিয়েছে">{bn_num(total)}</button>'
        f'<div class="react-who" data-react-who-box hidden></div></div>'
    )
    cmts = len(s.get("comments", []) or [])
    comment = (f'<a class="card-ic" href="/story/{s["id"]}" aria-label="কমেন্ট">'
               f'{COMMENT_SVG}<b>{bn_num(cmts)}</b></a>')
    views = (f'<span class="card-ic card-views" aria-label="ভিউ">'
             f'{ICON_INSTAGRAM}<b>{bn_num(s.get("views", 0))}</b></span>')
    return f'<div class="card-footer">{react}{comment}{views}</div>'


def reaction_row(s, show_comment=True):
    """ফেসবুক-ধরনের প্রতিক্রিয়া সারি — Like/Sad/Haha পিকার + সংখ্যা
    + কমেন্ট ও শেয়ার। চাপলে Like, চেপে ধরলে/হোভারে পিকার খোলে।"""
    r = _reactions_of(s)
    counts = ""
    for _kind, _ic in (("love", ICON_REACT_LOVE), ("like", ICON_REACT_LIKE),
                       ("sad", ICON_REACT_SAD), ("haha", ICON_REACT_HAHA), ("angry", ICON_REACT_ANGRY)):
        if r.get(_kind):
            counts += (f'<span class="rc" data-rc="{_kind}">{_ic}<b>{bn_num(r[_kind])}</b></span>')
    if not counts:
        counts = '<span class="rc-total">০</span>'
    _pick = "".join(
        f'<form method="post" action="/story/{s["id"]}/react">'
        f'<input type="hidden" name="kind" value="{_k}">'
        f'<button type="submit" title="{_t}" data-react-pick="{_k}">{_ic}</button></form>'
        for _k, _t, _ic in (("like", "Like", ICON_REACT_LIKE),
                            ("sad", "Sad", ICON_REACT_SAD),
                            ("haha", "Haha", ICON_REACT_HAHA),
                            ("angry", "Angry", ICON_REACT_ANGRY)))
    _cm = (f'<button type="button" class="act-btn" data-comment-focus aria-label="কমেন্ট">'
           f'{COMMENT_SVG}<b>{bn_num(len(s.get("comments", []) or []))}</b></button>'
           if show_comment else "")
    return (
        f'<div class="post-actions"><div class="react-wrap" data-react-wrap data-story="{s["id"]}">'
        f'<form method="post" action="/story/{s["id"]}/react" class="react-main">'
        f'<input type="hidden" name="kind" value="like">'
        f'<button type="submit" class="react-btn" data-react-btn aria-label="প্রতিক্রিয়া দিন">'
        f'<span class="react-ic" data-react-ic>{ICON_REACT_LIKE_OFF}</span></button></form>'
        f'<div class="react-picker" data-react-picker>{_pick}</div>'
        f'<button type="button" class="react-count" data-react-who '
        f'aria-label="কে প্রতিক্রিয়া দিয়েছে">{bn_num(_total_reactions(s))}</button>'
        f'<div class="react-who" data-react-who-box hidden></div>'
        f'<span class="react-counts">{counts}</span></div>'
        f'{_cm}'
        f'<button type="button" class="act-btn" data-share-link>{SHARE_SVG}শেয়ার</button></div>'
    )


def _comments_thread_html(s, data, author_gender, feed=False):
    """কমেন্ট থ্রেড — গল্পের পাতা আর লেখক-হোমের ফিড, দুই জায়গায় একই।
    নতুন থেকে পুরনো, উত্তর থ্রেডসহ, উত্তর-ঘরসহ। লেখক/অ্যাডমিনের
    নামের পাশে ব্যাজ। feed=True হলে আইডি গল্প-ভিত্তিক হয়
    (এক পাতায় অনেক গল্প থাকে)।"""
    def _fid(idx):
        return f"reply-form-{s['id']}-{idx}" if feed else f"reply-form-{idx}"
    def _cid(idx):
        return f"feed-comment-{s['id']}-{idx}" if feed else f"comment-{idx}"
    def _reply_onclick(idx, name):
        if feed:
            return f"feedReplyTo({s['id']}, {idx}, {json.dumps(name, ensure_ascii=False)})"
        return f"replyTo({idx}, {json.dumps(name, ensure_ascii=False)})"
    comments_html = ""
    cmts = s.get("comments", [])
    for idx in sorted(range(len(cmts)), key=lambda i: (cmts[i].get("created", ""), i), reverse=True):
        c = cmts[idx]
        clikes = c.get("likes", 0)
        replies_html = ""
        for ridx, r in enumerate(c.get("replies", [])):
            rlikes = r.get("likes", 0)
            rname = (r.get("name", "") or "").strip() or "বেনামে"
            rrole = _validated_comment_role(r, s)
            replies_html += (
                f'<div class="reply">{commenter_avatar(r.get("name", ""), rrole, _comment_photo(r, s, data))}'
                f'<div class="cbody"><div class="cbubble">'
                f'<b>{escape(rname)}</b>{comment_badge(rrole, author_gender)} '
                f'<span class="meta">{bn_num(escape(r.get("created", "")))}</span>'
                f'<p>{escape(r["text"])}</p></div>'
                f'<div class="c-actions">'
                f'<form method="post" action="/story/{s["id"]}/comment/{idx}/reply/{ridx}/like">'
                f'<button type="submit" class="mini-btn{" on" if rlikes else ""}">{ICON_REACT_LIKE if rlikes else ICON_REACT_LIKE_OFF} লাইক ({bn_num(rlikes)})</button></form>'
                f'<form method="post" action="/story/{s["id"]}/comment/{idx}/reply/{ridx}/delete" '
                f'onSubmit="return confirm(\'এই উত্তরটি মুছে ফেলবেন?\')">'
                f'<button type="submit" class="mini-btn danger">মুছুন</button></form>'
                f'</div></div></div>'
            )
        if replies_html:
            replies_html = f'<div class="replies">{replies_html}</div>'
        cname = (c.get("name", "") or "").strip() or "বেনামে"
        crole = _validated_comment_role(c, s)
        comments_html += (
            f'<div class="cmt" id="{_cid(idx)}"><div class="comment">{commenter_avatar(c.get("name", ""), crole, _comment_photo(c, s, data))}'
            f'<div class="cbody"><div class="cbubble">'
            f'<b>{escape(cname)}</b>{comment_badge(crole, author_gender)} '
            f'<span class="meta">{bn_num(escape(c.get("created", "")))}</span>'
            f'<p>{escape(c["text"])}</p></div>'
            f'<div class="c-actions">'
            f'<form method="post" action="/story/{s["id"]}/comment/{idx}/like">'
            f'<button type="submit" class="mini-btn{" on" if clikes else ""}">{ICON_REACT_LIKE if clikes else ICON_REACT_LIKE_OFF} লাইক ({bn_num(clikes)})</button></form>'
            f'<button type="button" class="mini-btn" onclick="{_reply_onclick(idx, cname)}">উত্তর</button>'
            f'<form method="post" action="/story/{s["id"]}/comment/{idx}/delete" '
            f'onSubmit="return confirm(\'এই কমেন্টটি মুছে ফেলবেন?\')">'
            f'<button type="submit" class="mini-btn danger">মুছুন</button></form>'
            f'</div>'
            f'{replies_html}'
            f'<div class="reply-form" id="{_fid(idx)}" style="display:none">'
            f'<form method="post" action="/story/{s["id"]}/comment/{idx}/reply" class="cbox-body">'
            f'<textarea name="text" rows="2" placeholder="@{escape(cname)} — উত্তর লিখুন…" aria-label="উত্তর" required></textarea>'
            f'<div class="cbox-foot"><button type="submit">উত্তর দিন</button></div>'
            f'</form></div>'
            f'</div></div></div>'
        )
    if not comments_html:
        comments_html = '<p class="empty">এখনো কোনো কমেন্ট নেই।</p>'
    else:
        comments_html = '<div class="card list">' + comments_html + '</div>'
    return comments_html


def _letters_stack_html(data, letters, show_story=True):
    """চিঠির তালিকা — শুধু পড়ার। চিঠি একমুখী: উত্তর দেওয়ার কোনো
    বোতাম/ঘর/চিহ্ন নেই, আগের উত্তরও দেখানো হয় না (তথ্য জমা থাকে);
    লেখক মন্তব্যে বা গল্পে উত্তর দেয়।"""
    by_id = {s.get("id"): s for s in data.get("stories", [])}
    rows = ""
    for lt in letters:
        s = by_id.get(lt.get("story_id")) or {}
        story_chip = ""
        if show_story and s:
            story_chip = (f'<a class="letter-story" href="/story/{s["id"]}">'
                          f'{bn_num(escape(s.get("title", "")))}</a>')
        rows += (f'<article class="letter-paper">'
                 f'<div class="letter-head">{commenter_avatar(lt.get("reader_name", ""))}'
                 f'<div class="letter-who"><b>{escape(lt.get("reader_name", "পাঠক"))}</b>'
                 f'<span class="meta">{bn_num(escape(lt.get("created", "")))}</span></div></div>'
                 f'{story_chip}'
                 f'<p class="letter-text">{escape(lt.get("text", ""))}</p></article>')
    return rows


@app.route("/story/<int:story_id>")
def story_detail(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        return page("গল্প পাওয়া যায়নি", "/manage/stories",
                        '<p class="empty">গল্পটি পাওয়া যায়নি।</p>', back=("/", "হোম")), 404
    if not user_can_story(s):
        flash("এই গল্পটি আপনার নয়")
        return redirect(url_for("home"))
    # ভিউ এখানে গোনা হয় না — ভিউ গোনে শুধু গেটওয়ে (গল্প খোলা রেখে
    # ৬০ সেকেন্ড পড়লে); ড্যাশবোর্ড শুধু সংখ্যাটা দেখায়।
    chapters_html = ""
    for ch in s.get("chapters", []):
        chapters_html += (
            f'<div class="card read"><h3>{bn_num(escape(ch["title"]))}{_chapter_status_pill(ch)}</h3>'
            f'{_story_html(ch["text"])}'
            f'<p class="meta">{bn_num(escape(ch.get("created", "")))}</p></div>'
        )
    if not chapters_html:
        chapters_html = '<p class="empty">এখনো কোনো পর্ব নেই।</p>'
    author = (s.get("author", "") or "").strip()
    author_gender = next(
        (u.get("gender", "") for u in data.get("users", [])
         if _author_names_match(u.get("name", ""), author)),
        "")
    comments_html = _comments_thread_html(s, data, author_gender)
    detail_cover = (
        f'<img class="story-cover" src="{escape(cloudinary_thumb(story_cover(s), 800))}" alt="">'
        if story_cover(s) else "")
    # চিঠি — শুধু এই গল্পের লেখক/অ্যাডমিন দেখে; পাঠক গেটওয়েতে গল্পের
    # পোস্ট থেকে পাঠায়। চিঠি একমুখী — উত্তর-ঘর নেই; লেখক মন্তব্যে উত্তর দেয়।
    letters_html = ""
    my_letters = sorted(
        [lt for lt in data.get("letters", []) if lt.get("story_id") == s["id"]],
        key=lambda lt: (lt.get("created", ""), lt.get("id", 0)), reverse=True)
    if my_letters:
        letters_html = (f'<div class="sec">{LETTER_ICON}<span>চিঠি</span><span class="letter-count">{bn_num(len(my_letters))}</span></div>'
                        '<div class="letter-stack">' + _letters_stack_html(data, my_letters, show_story=False) + '</div>')
    else:
        letters_html = ('<div class="sec">' + LETTER_ICON + '<span>চিঠি</span></div>'
                        '<div class="letter-empty">'
                        '<p>এখনো কোনো চিঠি আসেনি</p></div>')
    _me_name, _me_role = _commenter_role(s)
    _me_photo = ""
    if _me_role in ("writer", "admin"):
        _me_photo = _comment_photo({"name": _me_name, "role": _me_role}, s, data)
    # অ্যাডমিন লেখকের গল্প সম্পাদনা করতে পারে না — ভুল থাকলে
    # এখান থেকেই লেখককে সম্পাদনার অনুরোধ পাঠায়।
    _edit_req = ""
    if is_admin() and not user_can_edit_story(s):
        _edit_req = f"""
<div class="card" style="margin-top:14px">
  <form method="post" action="/story/{s["id"]}/edit-request" class="cbox-body">
    <textarea name="text" rows="2" placeholder="লেখককে সম্পাদনার অনুরোধ লিখুন…" aria-label="সম্পাদনার অনুরোধ" required></textarea>
    <div class="cbox-foot"><button type="submit">অনুরোধ পাঠান</button></div>
  </form>
</div>
"""
    body = f"""
<h2>{bn_num(escape(s["title"]))}{_status_pill(s)}</h2>
{detail_cover}
<p><span class="badge">{escape(s.get("genre", ""))}</span>
<span class="meta">{escape(s.get("author", ""))} • {bn_num(escape(s.get("created", "")))}</span></p>
{reaction_row(s)}
<div class="btn-row">
<a class="btn-solid" href="/story/{s["id"]}/chapter">＋ নতুন পর্ব</a>
</div>
{_edit_req}
<div class="sec"><span>পর্ব</span></div>
{chapters_html}
<div class="sec"><span>কমেন্ট</span></div>
{comments_html}
{letters_html}
<div class="cbox" id="comment-form">
  {commenter_avatar(_me_name, _me_role, _me_photo)}
  <form method="post" action="/story/{s["id"]}/comment" class="cbox-body">
    <textarea id="commentText" name="text" rows="1" placeholder="মন্তব্য লিখুন…" aria-label="মন্তব্য" required></textarea>
    <div class="cbox-foot"><button type="submit">পাঠান</button></div>
  </form>
</div>
<script>{COMMENT_JS}</script>
"""
    return page(s["title"], "/manage/stories", body, wide=True, back=(("/manage/stories", "গল্প পরিচালনা") if is_admin() else ("/", "হোম")))


@app.route("/story/<int:story_id>/like", methods=["POST"])
def like_story(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s):
        key = "n:" + _reactor_name()
        # টগল — একই লাইক আবার চাপলে তুলে নেওয়া হয়, +১ বাড়ে না।
        if _reaction_key_present(s, "like", key):
            _apply_reaction(s, "", key)
            flash("লাইক সরানো হয়েছে")
        else:
            _apply_reaction(s, "like", key)
            flash("লাইক যোগ হয়েছে")
        save_data(data)
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/story/<int:story_id>/react", methods=["POST"])
def react_story(story_id):
    """প্রতিক্রিয়া — Like, Sad, Haha (লাভ বাদ, ব্যাচ ১৮)। পছন্দ ব্রাউজারে মনে রাখা হয়।
    নামও জমে (কে কী দিয়েছে) — শুধু নতুন প্রতিক্রিয়া থেকে। একই
    প্রতিক্রিয়া আবার চাপলে তুলে নেওয়া হয় (টগল), বারবার +১ বাড়ে না।"""
    data = load_data()
    s = get_story(data, story_id)
    kind = (request.form.get("kind") or "").strip()
    if s and user_can_story(s) and (kind in ("like", "sad", "haha", "angry") or kind == ""):
        r = _apply_reaction(s, kind, "n:" + _reactor_name())
        save_data(data)
        if request.headers.get("X-Requested-With") == "XMLHttpRequest":
            return jsonify({"ok": True, "kind": kind, "reactions": r,
                            "likes": _total_reactions(s)})
        flash("প্রতিক্রিয়া সরানো হয়েছে" if not kind else "প্রতিক্রিয়া দেওয়া হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/api/stories/<int:story_id>/reactions")
def api_story_reactions(story_id):
    """কে কোন প্রতিক্রিয়া দিয়েছে — ফেসবুক-ধরনের বিবরণ। নাম শুধু
    জমা থাকলেই দেখায়; পুরনো প্রতিক্রিয়ার নাম নেই, শুধু সংখ্যা।"""
    data = load_data()
    s = get_story(data, story_id)
    if not s or not user_can_story(s):
        return jsonify({"ok": False}), 404
    return jsonify({"ok": True, "reactions": _reactions_of(s),
                    "names": _reaction_names_of(s)})


@app.route("/story/<int:story_id>/comment", methods=["POST"])
def add_comment(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s):
        # পরিচয় সেশন থেকেই — লগইন করা লেখক/অ্যাডমিনের নাম ও ব্যাজ
        # আপনাআপনি বসে; নামের ঘর নেই, টাইপ করা নামে ব্যাজ মেলে না।
        # লগইন ছাড়া কেউ পাঠালে পাঠানো নাম (ঐচ্ছিক) নেওয়া হয়, না
        # দিলে বেনামে জমা হয় — ব্যাজ কখনোই মেলে না।
        name, role = _commenter_role(s)
        if not name:
            name = (request.form.get("name") or "").strip()
        text = (request.form.get("text") or "").strip()
        if text:
            s.setdefault("comments", []).append(
                {"name": name, "text": text, "created": now_str(),
                 "likes": 0, "role": role, "replies": []})
            save_data(data)
            flash("কমেন্ট পাঠানো হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/story/<int:story_id>/comment/<int:idx>/reply", methods=["POST"])
def add_reply(story_id, idx):
    """কমেন্টের নিচে থ্রেড হিসেবে রিপ্লাই জমা হয় — সবাই সবাইকে রিপ্লাই দিতে পারে।"""
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s) and 0 <= idx < len(s.get("comments", [])):
        name, role = _commenter_role(s)
        if not name:
            name = (request.form.get("name") or "").strip()
        text = (request.form.get("text") or "").strip()
        if text:
            c = s["comments"][idx]
            c.setdefault("replies", []).append(
                {"name": name, "text": text, "created": now_str(), "likes": 0,
                 "role": role})
            save_data(data)
            flash("উত্তর পাঠানো হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id) + f"#comment-{idx}")


@app.route("/story/<int:story_id>/comment/<int:idx>/reply/<int:ridx>/like", methods=["POST"])
def like_reply(story_id, idx, ridx):
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s) and 0 <= idx < len(s.get("comments", [])):
        replies = s["comments"][idx].get("replies", [])
        if 0 <= ridx < len(replies):
            replies[ridx]["likes"] = replies[ridx].get("likes", 0) + 1
            save_data(data)
    return redirect(url_for("story_detail", story_id=story_id) + f"#comment-{idx}")


@app.route("/story/<int:story_id>/comment/<int:idx>/reply/<int:ridx>/delete", methods=["POST"])
def delete_reply(story_id, idx, ridx):
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s) and 0 <= idx < len(s.get("comments", [])):
        replies = s["comments"][idx].get("replies", [])
        if 0 <= ridx < len(replies):
            del replies[ridx]
            save_data(data)
            flash("উত্তর মোছা হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id) + f"#comment-{idx}")


def user_can_edit_story(s):
    """গল্প সম্পাদনা — শুধু নিজের গল্প। অ্যাডমিন লেখকের গল্প
    সরাসরি সম্পাদনা করতে পারে না (ভুল থাকলে সম্পাদনার অনুরোধ
    পাঠায়); অ্যাডমিন শুধু নিজের (অ্যাডমিন নামের) গল্প সম্পাদনা
    করে। ডিলিটে এই নিয়ম নেই — অ্যাডমিন যেকোনো গল্প মুছতে পারে।"""
    u = session_user()
    if not u:
        return False
    author = (s.get("author", "") or "").strip()
    if is_admin():
        return author == "অ্যাডমিন"
    return author == writer_name()


@app.route("/story/<int:story_id>/edit", methods=["GET", "POST"])
def edit_story(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        return page("গল্প পাওয়া যায়নি", "/manage/stories",
                        '<p class="empty">গল্পটি পাওয়া যায়নি।</p>', back=("/", "হোম")), 404
    if not user_can_edit_story(s):
        if is_admin():
            flash("লেখকের গল্প সরাসরি সম্পাদনা করা যায় না — সম্পাদনার অনুরোধ পাঠান")
        else:
            flash("এই গল্পটি আপনার নয়")
        return redirect(url_for("story_detail", story_id=story_id))
    if request.method == "POST":
        title = (request.form.get("title") or "").strip()
        if title:
            s["title"] = title
            # লেখক গল্প অন্য কারো নামে নিতে পারে না — লেখক নিজের নামেই থাকে।
            # অ্যাডমিন সম্পাদনা করলে গল্পের আগের লেখকের নামই থাকে।
            if session_user() and not is_admin():
                s["author"] = writer_name()
            s["genre"] = (request.form.get("genre") or "").strip()
            if (request.form.get("cover_remove") or "") == "1":
                s["cover"] = ""
            else:
                up, up_err = save_cover(request.files.get("cover_file"), story_id)
                if up:
                    s["cover"] = up
            if _story_status(s) == "rejected" and not is_admin():
                s["status"] = "pending"
                for _ch in s.get("chapters", []) or []:
                    if _chapter_status(_ch) == "rejected":
                        _ch["status"] = "pending"
            save_data(data)
            flash(_upload_error_message(up_err) if up_err else
                  ("আবার অনুমোদনের জন্য জমা হয়েছে" if _story_status(s) == "pending" and not is_admin() else "গল্প আপডেট হয়েছে"))
            return redirect(url_for("story_detail", story_id=story_id))
    ch1 = (s.get("chapters") or [{}])[0]
    ex1 = (ch1.get("text") or "").strip()[:3000]
    body = f"""
<div class="card studio">
  <form method="post" enctype="multipart/form-data">
    <input type="text" id="storyTitle" name="title" value="{escape(s["title"])}" required aria-label="গল্পের নাম">
    <div class="studio-meta">
      <div><label>লেখক</label>
      <input type="text" id="storyAuthor" name="author" value="{escape(s.get("author", ""))}"{' readonly' if is_admin() else ''}></div>
      <div><label>ধরন</label>
      <select id="storyGenre" name="genre">
        {''.join(f'<option{" selected" if g == s.get("genre") else ""}>{g}</option>' for g in ["রোমান্টিক", "রোমাঞ্চ", "থ্রিলার", "সামাজিক", "হাস্যরস", "অন্যান্য"])}
      </select></div>
    </div>
    <div class="cover-field" data-photo="{escape(s.get("cover", ""))}">
      <label>কভার ছবি</label>
      <label class="file-drop" for="coverFile">
        <div class="fd-ic">{ICON_IMG}</div>
        <div class="fd-t">ছবি যোগ করুন</div>
        <div class="fd-s">১২০০ × ৬২৮ • সর্বোচ্চ ১৬ MB</div>
        <input type="file" id="coverFile" name="cover_file" accept="image/*">
      </label>
      <div class="file-picked" id="coverPicked" style="display:none">
        <img id="coverThumb" alt="" style="display:none">
        <span id="coverName"></span>
        <button type="button" id="coverRemoveBtn">সরান</button>
      </div>
      {_crop_wide_btn("coverCropBtn")}
      <input type="hidden" id="coverRemove" name="cover_remove" value="0">
    </div>
    <div id="cvFullText" style="display:none">{escape(ex1)}</div>
    <div class="cv-preview" id="cvPreview" data-cover="{escape(s.get("cover", ""))}">
      <img class="cv-img" id="cvImg" alt="" src="{escape(s.get("cover", ""))}" style="display:{'block' if s.get('cover') else 'none'}">
      <div class="cv-body">
        <div class="cv-title" id="cvTitle">{escape(s["title"])}</div>
        <div class="cv-meta" id="cvMeta">{escape((s.get("author", "") + " • " + s.get("genre", "")).strip(" •"))}</div>
        <div class="cv-text" id="cvExcerpt" style="display:none"></div>
        <div class="cv-text" id="cvFull" style="display:none"></div>
        <button type="button" class="cv-more" id="cvMore" style="display:none">আরও পড়ুন</button>
      </div>
    </div>
    <div class="studio-foot"><button type="submit" class="btn-solid">সংরক্ষণ করুন</button></div>
  </form>
</div>
<script>{COVER_JS}</script>
"""
    return page("গল্প সম্পাদনা", "/manage/stories", body, back=(f"/story/{story_id}", "গল্প"))


def _add_notice(data, writer_name, ntype, story_id, text):
    """অ্যাডমিনের নোটিশ — সম্পাদনার অনুরোধ বা রেস্ট্রিকশন — লেখকের
    কাছে জমা হয়; লেখক নিজের হোমে দেখে।"""
    nid = data.get("next_notice_id", 1)
    data.setdefault("writer_notices", []).append({
        "id": nid, "writer_name": writer_name, "type": ntype,
        "story_id": story_id, "text": text, "created": now_str(), "read": False,
    })
    data["next_notice_id"] = nid + 1
    return nid


@app.route("/story/<int:story_id>/approve", methods=["POST"])
@admin_required
def approve_story(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        flash("গল্পটি পাওয়া যায়নি")
        return redirect(url_for("home") + "?section=approve")
    s["status"] = "approved"
    for _ch in s.get("chapters", []) or []:
        if _chapter_status(_ch) == "pending":
            _ch["status"] = "approved"
    _add_notice(data, (s.get("author", "") or "").strip(), "story_approved",
                story_id, "আপনার গল্পটি অনুমোদন হয়েছে — এখন পাঠকের সাইটে আছে।")
    save_data(data)
    flash("গল্প অনুমোদন হয়েছে")
    return redirect(url_for("home") + "?section=approve")


@app.route("/story/<int:story_id>/reject", methods=["POST"])
@admin_required
def reject_story(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        flash("গল্পটি পাওয়া যায়নি")
        return redirect(url_for("home") + "?section=approve")
    s["status"] = "rejected"
    for _ch in s.get("chapters", []) or []:
        if _chapter_status(_ch) == "pending":
            _ch["status"] = "rejected"
    _add_notice(data, (s.get("author", "") or "").strip(), "story_rejected",
                story_id, "আপনার গল্পটি এবার অনুমোদন হয়নি। সম্পাদনা করে আবার জমা দিতে পারবেন।")
    save_data(data)
    flash("গল্প বাতিল হয়েছে")
    return redirect(url_for("home") + "?section=approve")


@app.route("/story/<int:story_id>/chapter/<int:cid>/approve", methods=["POST"])
@admin_required
def approve_chapter(story_id, cid):
    data = load_data()
    s = get_story(data, story_id)
    ch = next((c for c in (s.get("chapters", []) if s else [])
               if c.get("id") == cid), None)
    if not s or not ch:
        flash("পর্বটি পাওয়া যায়নি")
        return redirect(url_for("home") + "?section=approve")
    ch["status"] = "approved"
    _add_notice(data, (s.get("author", "") or "").strip(), "story_approved",
                story_id, "আপনার নতুন পর্বটি অনুমোদন হয়েছে — এখন পাঠকের সাইটে আছে।")
    save_data(data)
    flash("পর্ব অনুমোদন হয়েছে")
    return redirect(url_for("home") + "?section=approve")


@app.route("/story/<int:story_id>/chapter/<int:cid>/reject", methods=["POST"])
@admin_required
def reject_chapter(story_id, cid):
    data = load_data()
    s = get_story(data, story_id)
    ch = next((c for c in (s.get("chapters", []) if s else [])
               if c.get("id") == cid), None)
    if not s or not ch:
        flash("পর্বটি পাওয়া যায়নি")
        return redirect(url_for("home") + "?section=approve")
    ch["status"] = "rejected"
    _add_notice(data, (s.get("author", "") or "").strip(), "story_rejected",
                story_id, "আপনার নতুন পর্বটি এবার অনুমোদন হয়নি।")
    save_data(data)
    flash("পর্ব বাতিল হয়েছে")
    return redirect(url_for("home") + "?section=approve")


@app.route("/story/<int:story_id>/edit-request", methods=["POST"])
@admin_required
def edit_request(story_id):
    """অ্যাডমিনের সম্পাদনার অনুরোধ — লেখকের গল্প সরাসরি না বদলে
    লেখককে ঠিক করতে বলা হয়।"""
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        flash("গল্পটি পাওয়া যায়নি")
        return redirect(url_for("manage_stories"))
    text = (request.form.get("text") or "").strip()
    if not text:
        flash("অনুরোধের কথা লিখুন")
        return redirect(url_for("story_detail", story_id=story_id))
    _add_notice(data, (s.get("author", "") or "").strip(), "edit_request",
                story_id, text)
    save_data(data)
    flash("সম্পাদনার অনুরোধ পাঠানো হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/writers/<int:user_id>/restrict", methods=["POST"])
@admin_required
def restrict_writer(user_id):
    """অ্যাডমিনের রেস্ট্রিকশন — লেখকের কাছে নোটিশ যায়।"""
    data = load_data()
    u = next((x for x in data.get("users", []) if x.get("id") == user_id), None)
    if not u:
        flash("লেখক পাওয়া যায়নি")
        return redirect(url_for("writers_page"))
    text = (request.form.get("text") or "").strip()
    if not text:
        flash("রেস্ট্রিকশনের কথা লিখুন")
        return redirect(url_for("writer_profile", user_id=user_id))
    _add_notice(data, (u.get("name", "") or "").strip(), "restriction", 0, text)
    save_data(data)
    flash("রেস্ট্রিকশন পাঠানো হয়েছে")
    return redirect(url_for("writer_profile", user_id=user_id))


@app.route("/writers/<int:user_id>/stories/delete", methods=["POST"])
@admin_required
def delete_writer_stories(user_id):
    """এক লেখকের সব গল্প একবারে মোছা — অ্যাডমিনের।"""
    data = load_data()
    u = next((x for x in data.get("users", []) if x.get("id") == user_id), None)
    if not u:
        flash("লেখক পাওয়া যায়নি")
        return redirect(url_for("writers_page"))
    name = (u.get("name", "") or "").strip()
    before = len(data.get("stories", []))
    data["stories"] = [s for s in data.get("stories", [])
                       if (s.get("author", "") or "").strip() != name]
    save_data(data)
    flash(f"{bn_num(before - len(data['stories']))}টি গল্প মোছা হয়েছে")
    return redirect(url_for("writer_profile", user_id=user_id))


@app.route("/story/<int:story_id>/delete", methods=["POST"])
def delete_story(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if s and not user_can_story(s):
        flash("এই গল্পটি আপনার নয়")
        return redirect(url_for("home"))
    data["stories"] = [s for s in data["stories"] if s["id"] != story_id]
    save_data(data)
    flash("গল্প মোছা হয়েছে")
    return redirect(url_for("manage_stories"))


@app.route("/story/<int:story_id>/comment/<int:idx>/like", methods=["POST"])
def like_comment(story_id, idx):
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s) and 0 <= idx < len(s.get("comments", [])):
        c = s["comments"][idx]
        c["likes"] = c.get("likes", 0) + 1
        save_data(data)
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/story/<int:story_id>/comment/<int:idx>/delete", methods=["POST"])
def delete_comment(story_id, idx):
    data = load_data()
    s = get_story(data, story_id)
    if s and user_can_story(s) and 0 <= idx < len(s.get("comments", [])):
        del s["comments"][idx]
        save_data(data)
        flash("কমেন্ট মোছা হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/write", methods=["GET", "POST"])
def write():
    if request.method == "POST":
        data = load_data()
        title = (request.form.get("title") or "").strip()
        # লেখকের গল্প সবসময় নিজের নামেই যায়; অ্যাডমিনের গল্প সবসময়
        # "অ্যাডমিন" নামেই যায় — ফর্মে অন্য নাম দিলেও নয়।
        if is_admin():
            author = _real_author_name(data)
        elif session_user():
            author = writer_name()
        else:
            author = (request.form.get("author") or "").strip()
        genre = (request.form.get("genre") or "").strip()
        if title:
            chapters = []
            ch_text = (request.form.get("chapter_text") or "").strip()
            if ch_text:
                chapters.append({
                    "id": 1,
                    "title": (request.form.get("chapter_title") or "").strip() or "পর্ব ১",
                    "text": ch_text,
                    "created": now_str(),
                    "status": "approved" if is_admin() else "pending",
                })
            story_id = data["next_id"]
            cover, cover_err = save_cover(request.files.get("cover_file"), story_id)
            cover = cover or ""
            story = {
                "id": story_id,
                "title": title,
                "author": author,
                "genre": genre,
                "cover": cover or "",
                "created": now_str(),
                "likes": 0,
                "status": "approved" if is_admin() else "pending",
                "chapters": chapters,
                "comments": [],
            }
            data["stories"].append(story)
            data["next_id"] += 1
            save_data(data)
            flash(_upload_error_message(cover_err) if cover_err else
                  ("গল্প প্রকাশ হয়েছে" if is_admin() else "অনুমোদনের অপেক্ষায় জমা হয়েছে"))
            return redirect(url_for("story_detail", story_id=story["id"]))
    author_val = _real_author_name() if is_admin() else writer_name()
    body = f"""
<div class="sec-head studio-head"><h2>লেখার স্টুডিও</h2></div>
<div class="card studio">
  <form method="post" enctype="multipart/form-data">
    <input type="hidden" id="storyAuthor" name="author" value="{escape(author_val)}">
    <label>শিরোনাম</label>
    <input type="text" id="storyTitle" name="title" placeholder="গল্পের নাম…" required aria-label="শিরোনাম">
    <div class="studio-meta"><div><label>ধরন</label>
    <select id="storyGenre" name="genre">
      <option>রোমান্টিক</option>
      <option>রোমাঞ্চ</option>
      <option>থ্রিলার</option>
      <option>সামাজিক</option>
      <option>হাস্যরস</option>
      <option>অন্যান্য</option>
    </select>
    </div><div><label>পর্বের নাম</label>
    <input type="text" name="chapter_title" placeholder="পর্ব ১">
    </div></div>
    <label>লেখা</label>
    <textarea id="chapterText" name="chapter_text" placeholder="এখানে লিখুন…"></textarea>
    <p class="studio-save-note" id="studioSaveNote"></p>
    <div class="studio-cover-preview">
      <div class="cover-field">
        <label>কভার ছবি</label>
        <label class="file-drop" for="coverFile">
          <div class="fd-ic">{ICON_IMG}</div>
          <div class="fd-t">ছবি যোগ করুন</div>
          <div class="fd-s">১২০০ × ৬২৮ • সর্বোচ্চ ১৬ MB</div>
          <input type="file" id="coverFile" name="cover_file" accept="image/*">
        </label>
        <div class="file-picked" id="coverPicked" style="display:none">
          <img id="coverThumb" alt="" style="display:none">
          <span id="coverName"></span>
          <button type="button" id="coverRemoveBtn">সরান</button>
        </div>
        {_crop_wide_btn("coverCropBtn")}
        <input type="hidden" id="coverRemove" name="cover_remove" value="0">
      </div>
      <div class="cv-preview" id="cvPreview">
        <img class="cv-img" id="cvImg" alt="" style="display:none">
        <div class="cv-body">
          <div class="cv-title" id="cvTitle">গল্পের নাম</div>
          <div class="cv-meta" id="cvMeta">{escape(author_val)}</div>
          <div class="cv-text" id="cvExcerpt" style="display:none"></div>
          <div class="cv-text" id="cvFull" style="display:none"></div>
          <button type="button" class="cv-more" id="cvMore" style="display:none">আরও পড়ুন</button>
        </div>
      </div>
    </div>
    <div class="studio-foot"><span class="wc-row"><span id="wordCount">০ শব্দ</span></span><button type="submit" class="btn-solid">{"প্রকাশ করুন" if is_admin() else "জমা দিন"}</button></div>
  </form>
</div>
<script>{WRITE_JS}</script>
<script>{COVER_JS}</script>
"""
    return page("লেখার স্টুডিও", "/write", body, back=("/", "হোম"))


@app.route("/story/<int:story_id>/chapter", methods=["GET", "POST"])
def add_chapter(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        return page("গল্প পাওয়া যায়নি", "/manage/stories",
                        '<p class="empty">গল্পটি পাওয়া যায়নি।</p>', back=("/", "হোম")), 404
    if not user_can_story(s):
        flash("এই গল্পটি আপনার নয়")
        return redirect(url_for("home"))
    if request.method == "POST":
        title = (request.form.get("title") or "").strip()
        text = (request.form.get("text") or "").strip()
        if title and text:
            s.setdefault("chapters", []).append({
                "id": max([c.get("id", 0) for c in s["chapters"]] or [0]) + 1,
                "title": title,
                "text": text,
                "created": now_str(),
                "status": "approved" if is_admin() else "pending",
            })
            save_data(data)
            flash("পর্ব প্রকাশ হয়েছে" if is_admin() else "পর্ব অনুমোদনের অপেক্ষায় জমা হয়েছে")
            return redirect(url_for("story_detail", story_id=story_id))
    body = f"""
<div class="card studio">
  <form method="post">
    <label>পর্বের নাম</label>
    <input type="text" name="title" placeholder="পর্বের নাম লিখুন…" required>
    <label>লেখা</label>
    <textarea name="text" placeholder="লিখুন…" required></textarea>
    <p class="studio-save-note" id="studioSaveNote"></p>
    <div class="studio-foot"><span class="wc-row"><span id="wordCount">০ শব্দ</span></span><button type="submit" class="btn-solid">জমা দিন</button></div>
  </form>
</div>
<script>{WRITE_JS}</script>
"""
    return page("নতুন পর্ব", "/manage/stories", body, back=(f"/story/{story_id}", "গল্প"))


# আলাদা কমেন্ট পাতা নেই — কমেন্ট আর রিপ্লাই গল্পের পেজেই থাকে।
# পুরনো /comments লিংক এলে হোমে পাঠিয়ে দেওয়া হয়।
@app.route("/comments")
def all_comments():
    return redirect(url_for("home"))


# হাউস ব্যানারের ছবি-ড্রপ — অ্যাড কম্পোজারের file-drop-এর মতোই: ফাইল
# বাছলে/টেনে আনলে নাম + থাম্ব দেখায়, "সরান" চাপলে খালি হয়।
BANNER_DROP_JS = """
function bannerDropInit() {
  var media = document.getElementById('bannerMedia');
  var picked = document.getElementById('bannerPicked');
  var thumb = document.getElementById('bannerThumb');
  var nameEl = document.getElementById('bannerName');
  var drop = document.getElementById('bannerDrop');
  var rm = document.getElementById('bannerRemove');
  if (!media) return;
  // হাউস ব্যানারের প্রিভিউ — নতুন ছবি বাছলেই উপরের ব্যানারে সেটা
  // দেখায়; সরালে আগের ব্যানার (বা মেগাফোন) ফিরে আসে।
  var houseMedia = document.getElementById('housePvMedia');
  var houseOrig = houseMedia ? houseMedia.innerHTML : '';
  function houseShow(src) {
    if (!houseMedia) return;
    if (src) houseMedia.innerHTML = '<img src="' + src + '" alt="">';
    else houseMedia.innerHTML = houseOrig;
  }
  function pick(f) {
    var cb = document.getElementById('bannerCropBtn');
    var field = drop ? drop.closest('.field') : null;
    if (cb) cb.style.display = (f || (field && field.getAttribute('data-photo'))) ? 'flex' : 'none';
    if (!f) { if (picked) picked.style.display = 'none'; houseShow(''); return; }
    if (nameEl) nameEl.textContent = f.name;
    if (picked) picked.style.display = 'flex';
    var r = new FileReader();
    r.onload = function (ev) { if (thumb) { thumb.src = ev.target.result; thumb.style.display = 'block'; } houseShow(ev.target.result); };
    r.readAsDataURL(f);
  }
  media.addEventListener('change', function () { pick(media.files && media.files[0]); });
  if (drop) {
    ['dragenter', 'dragover'].forEach(function (ev) { drop.addEventListener(ev, function (e) { e.preventDefault(); drop.classList.add('drag'); }); });
    ['dragleave', 'drop'].forEach(function (ev) { drop.addEventListener(ev, function (e) { e.preventDefault(); drop.classList.remove('drag'); }); });
    drop.addEventListener('drop', function (e) {
      var f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
      if (f) { media.files = e.dataTransfer.files; pick(f); }
    });
  }
  if (rm) rm.addEventListener('click', function () {
    media.value = '';
    var field = drop ? drop.closest('.field') : null;
    if (field) field.removeAttribute('data-photo');
    pick(null);
  });
  (function () {
    var cb = document.getElementById('bannerCropBtn');
    var field = drop ? drop.closest('.field') : null;
    if (cb) cb.style.display = (field && field.getAttribute('data-photo')) ? 'flex' : 'none';
  })();
}
document.addEventListener('DOMContentLoaded', bannerDropInit);
"""


def _ad_days_amount(form):
    """বিজ্ঞাপনের দিন + টাকা — দিন ১–৩৬৫, টাকা = দিন × ৳১০/দিন।
    খারাপ মান এলে ১ দিন ধরা হয়; টাকা সার্ভারেই হিসাব হয়, ফর্মের
    লেখা থেকে নয়। দিন না দিলে (০) টাকাও ০ — বিনামূল্যের বিজ্ঞাপন।"""
    try:
        days = int(form.get("days") or 0)
    except (TypeError, ValueError):
        days = 0
    days = max(0, min(365, days))
    return days, round(days * AD_RATE_PER_DAY, 2)


def _ad_dates(days):
    """বিজ্ঞাপনের মেয়াদ — আজ থেকে দিন সংখ্যা; দিন না থাকলে খালি।"""
    if not days:
        return "", ""
    start = datetime.now()
    end = start + timedelta(days=days)
    return start.strftime("%Y-%m-%d"), end.strftime("%Y-%m-%d")


def _ad_pay_line(a):
    """টাকার হিসাবের এক লাইন — শুধু জমা থাকা তথ্যই; না থাকলে '—'।
    কোনো অঙ্ক বানানো হয় না।"""
    amt = float(a.get("amount") or 0)
    amt_s = _taka(amt) if amt else "—"
    trx = (a.get("trxid") or "").strip() or "—"
    days = int(a.get("days") or 0)
    days_s = bn_num(days) + " দিন" if days else "—"
    return f"{amt_s} • {days_s} • TrxID {trx}"


@app.route("/ads", methods=["GET", "POST"])
@admin_required
def ads_page():
    data = load_data()
    if request.method == "POST" and (request.form.get("form") or "") == "banner":
        settings = data.setdefault("settings", {})
        house = (settings.get("house_banner") or {})
        # ব্যানারের ছবি শুধু আপলোড থেকে আসে (Cloudinary) — লিংক ঘর নেই আর।
        # ছবি না দিলে আগের ছবিটাই থাকে; ছবি দিয়েও আপলোড না হলে কারণ জানানো হয়।
        img_url = (house.get("image_url") or "").strip()
        up, up_err = upload_to_cloudinary(request.files.get("banner_media"))
        if up_err and up_err != "no_file":
            flash(_upload_error_message(up_err))
            return redirect(url_for("ads_page"))
        if up:
            img_url = up
        settings["house_banner"] = {
            "image_url": img_url,
            "link": (request.form.get("banner_link") or "").strip(),
        }
        save_data(data)
        flash("হাউস ব্যানার বদলানো হয়েছে")
        return redirect(url_for("ads_page"))
    if request.method == "POST":
        title = (request.form.get("title") or "").strip()
        text = (request.form.get("text") or "").strip()
        # বিজ্ঞাপনের ছবি শুধু আপলোড থেকে আসে — ছবির লিংক ঘর নেই আর।
        image_url = ""
        link = (request.form.get("link") or "").strip()
        link = normalize_ad_link(link, (request.form.get("button_type") or "website").strip())
        active = request.form.get("active") == "on"
        _demo = request.form.get("demo") == "on"
        _days, _amount = _ad_days_amount(request.form)
        _trxid = (request.form.get("trxid") or "").strip()[:40]
        _start, _end = _ad_dates(_days)
        if title:
            ad_id = data.get("next_ad_id", 1)
            # ছবিই শুধু — ভিডিও ফাইল এলেও জমা হয় না।
            media_file = request.files.get("media")
            up_img = None
            up_err = None
            if media_file and getattr(media_file, "filename", ""):
                _mn = secure_filename(media_file.filename)
                _ext = _mn.rsplit(".", 1)[-1].lower() if "." in _mn else ""
                if _ext in COVER_IMG_EXT:
                    up_img, _up_vid, up_err = save_media(media_file, ad_id)
            if up_err:
                # ছবি না উঠলে ছবি ছাড়া বিজ্ঞাপন বানানো হয় না।
                flash(_upload_error_message(up_err))
                return redirect(url_for("ads_page"))
            if up_img:
                image_url = up_img
            data.setdefault("ads", []).append({
                "id": ad_id,
                "title": title,
                "text": text,
                "image_url": image_url,
                "video_url": "",
                "link": link,
                "active": active,
                "created": now_str(),
                "amount": _amount,
                "trxid": _trxid,
                "days": _days,
                "start_date": _start,
                "end_date": _end,
                "payer": "",
                "demo": _demo,
            })
            data["next_ad_id"] = ad_id + 1
            save_data(data)
            flash("বিজ্ঞাপন যোগ হয়েছে")
            return redirect(url_for("ads_page"))
    def _ad_card_html(media, title, text, link, badge, meta, actions, tag="বিজ্ঞাপন", preview=False):
        """বিজ্ঞাপন দেখার কার্ড — ফিডের বিজ্ঞাপনের মতোই এক ভাষা: ব্যানার
        ছবি কার্ডের কিনারা পর্যন্ত, নিচে ট্যাগ + শিরোনাম + এক লাইন লেখা,
        ভিজিট বোতাম, এক লাইন তথ্য, তারপর একটা হালকা রেখার নিচে পরিচালনার
        বোতামগুলো। বিজ্ঞাপন আর পরিচালনা আলাদা থাকে, তাই এলোমেলো লাগে না।"""
        media_inner = media if media else f'<div class="pv-ph">{MEGAPHONE}</div>'
        text_html = f'<div class="pv-text">{escape(text)}</div>' if (text or "").strip() else ""
        link = (link or "").strip()
        if link:
            if preview:
                # প্রিভিউ — শুধু দেখাবে, কোথাও যাবে না।
                cta_html = (f'<span class="pv-cta ad-visit">{ad_button_icon(link)}'
                            f'<span>{escape(ad_button_label(link))}</span></span>')
            else:
                tgt = "" if link.lower().startswith("tel:") else ' target="_blank" rel="noopener"'
                cta_html = (f'<a class="pv-cta ad-visit" href="{escape(link)}"{tgt}>'
                            f'{ad_button_icon(link)}<span>{escape(ad_button_label(link))}</span></a>')
        else:
            cta_html = ""
        meta_html = f'<p class="meta">{meta}</p>' if (meta or "").strip() else ""
        tag_html = f'<span class="pv-tag">{tag}</span>' if (tag or "").strip() else ""
        return (f'<div class="pv-banner ad-view">'
                f'<div class="pv-media">{media_inner}</div>'
                f'<div class="pv-body">'
                f'<div class="ad-view-head">{tag_html}{badge}</div>'
                f'<div class="pv-title">{escape(title)}</div>'
                f'{text_html}{cta_html}{meta_html}'
                f'<div class="ad-manage"><div class="btn-row">{actions}</div></div>'
                f'</div></div>')

    ads = sorted(data.get("ads", []), key=lambda a: a.get("created", ""), reverse=True)
    rows = ""
    rows_off = ""
    if True:
        for a in ads:
            _expired = bool(a.get("active")) and not _ad_is_live(a)
            badge = ('<span class="pill-off">মেয়াদ শেষ</span>' if _expired
                     else '<span class="pill-on">চালু</span>' if a.get("active")
                     else '<span class="pill-off">বন্ধ</span>')
            if a.get("demo"):
                badge += ' <span class="pill-demo">ডেমো</span>'
            media = ""
            if a.get("demo"):
                media = _demo_brand_media_html()
            elif a.get("video_url"):
                media = (f'<video src="{escape(a["video_url"])}" controls preload="metadata"></video>')
            elif a.get("image_url"):
                media = f'<img src="{escape(cloudinary_thumb(a["image_url"], 800))}" alt="">'
            meta = bn_num(escape(a.get("created", "")))
            actions = f"""
<form method="post" action="/ads/{a["id"]}/toggle" style="display:inline">
  <button type="submit" class="btn light">{"বন্ধ করুন" if a.get("active") else "চালু করুন"}</button>
</form>
<form method="post" action="/ads/{a["id"]}/demo" style="display:inline">
  <button type="submit" class="btn light">{"ডেমো তুলুন" if a.get("demo") else "ডেমো করুন"}</button>
</form>
<form method="post" action="/ads/{a["id"]}/delete" style="display:inline"
      onsubmit="return confirm('এই বিজ্ঞাপনটি মুছে ফেলবেন?')">
  <button type="submit" class="btn danger">মুছুন</button>
</form>"""
            _thumb = (_demo_brand_thumb_html() if a.get("demo") else
                      f'<img class="ad-thumb" src="{escape(cloudinary_thumb(a["image_url"], 200))}" alt="" loading="lazy">'
                      if a.get("image_url") else '<span class="ad-thumb ad-thumb-empty"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m3 11 18-5v12L3 14v-3z"/><path d="M11.6 16.8a3 3 0 1 1-5.8-1.6"/></svg>ছবি নেই</span>')
            _item = (f'<details class="ad-item"><summary>{_thumb}'
                     f'<span class="ad-line">{escape(a["title"])}</span>{badge}</summary>'
                     + _ad_card_html(media, a["title"], a.get("text", ""), a.get("link", ""), badge, meta, actions, tag="")
                     + '</details>')
            if _ad_is_live(a):
                rows += _item
            else:
                rows_off += _item
    pending = [b for b in data.get("ad_bookings", []) if b.get("status", "pending") == "pending"]
    pending = sorted(pending, key=lambda b: b.get("created", ""), reverse=True)
    if not pending:
        booking_rows = '<p class="adm-empty">কোনো বুকিং অনুরোধ নেই।</p>'
    else:
        booking_rows = ''
        for b in pending:
            media = ""
            if b.get("demo"):
                media = _demo_brand_media_html()
            elif b.get("video_url"):
                media = (f'<video src="{escape(b["video_url"])}" controls preload="metadata"></video>')
            elif b.get("image_url"):
                media = f'<img src="{escape(cloudinary_thumb(b["image_url"], 800))}" alt="">'
            meta = (f'{escape(b.get("name", ""))} • {escape(b.get("mobile", ""))} • {bn_num(escape(b.get("created", "")))}'
                    f'<br>{escape(_ad_pay_line(b))}')
            actions = f"""
<form method="post" action="/ads/bookings/{b["id"]}/approve" style="display:inline">
  <button type="submit">অনুমোদন করুন</button>
</form>
<form method="post" action="/ads/bookings/{b["id"]}/approve" style="display:inline">
  <input type="hidden" name="demo" value="1">
  <button type="submit" class="btn light">ডেমো হিসেবে অনুমোদন</button>
</form>
<form method="post" action="/ads/bookings/{b["id"]}/delete" style="display:inline"
      onsubmit="return confirm('এই অনুরোধটি মুছে ফেলবেন?')">
  <button type="submit" class="btn danger">মুছুন</button>
</form>"""
            # অনুমোদনের আগের রিভিউ — ফিডে যেমন দেখাবে ঠিক তেমন প্রিভিউ:
            # ব্যানার + শিরোনাম + লেখা + আইকনসহ বোতাম; বোতামে চাপ দিলে
            # কোথাও যায় না। অনুমোদন/মোছা বোতাম প্রিভিউয়ের সঙ্গেই থাকে।
            _bthumb = (_demo_brand_thumb_html() if b.get("demo") else
                       f'<img class="ad-thumb" src="{escape(cloudinary_thumb(b["image_url"], 200))}" alt="" loading="lazy">'
                       if b.get("image_url") else '<span class="ad-thumb ad-thumb-empty"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m3 11 18-5v12L3 14v-3z"/><path d="M11.6 16.8a3 3 0 1 1-5.8-1.6"/></svg>ছবি নেই</span>')
            booking_rows += (f'<details class="ad-item"><summary>{_bthumb}'
                             f'<span class="ad-line">{escape(b["title"])}</span>{_demo_pill(b)}</summary>'
                             + _ad_card_html(media, b["title"], b.get("text", ""), b.get("link", ""), _demo_pill(b), meta, actions, tag="বিজ্ঞাপন", preview=True)
                             + '</details>')
    house = (data.get("settings", {}).get("house_banner") or {})
    house_img = (house.get("image_url") or "").strip()
    house_media = (f'<img src="{escape(cloudinary_thumb(house_img, 800))}" alt="">' if house_img
                   else f'<div class="pv-ph">{MEGAPHONE}</div>')
    house_html = f"""
<div class="ads-sec-head"><h3>হাউস ব্যানার</h3></div>
<div class="pv-banner">
  <div class="pv-media" id="housePvMedia">{house_media}</div>
  <div class="pv-body">
    <span class="pv-tag">বিজ্ঞাপন</span>
    <div class="pv-title">মাত্র দশ টাকায় বিজ্ঞাপন দিন</div>
    <div style="display:flex;gap:8px;flex-wrap:wrap">
      <span class="pv-cta">বিজ্ঞাপন দিন</span>
      <span class="pv-cta pv-cta-ghost">লেখক লেখিকা হতে চান</span>
    </div>
  </div>
</div>
<div class="card ads-house-form">
  <form method="post" enctype="multipart/form-data">
    <input type="hidden" name="form" value="banner">
    <div class="field" data-photo="{escape(house_img)}">
      <label class="file-drop" for="bannerMedia" id="bannerDrop">
        <div class="fd-ic">{ICON_IMG}</div>
        <div class="fd-t">ছবি যোগ করুন</div>
        <div class="fd-s">১২০০ × ৬২৮ • সর্বোচ্চ ১৬ MB</div>
        <input type="file" id="bannerMedia" name="banner_media" accept="image/*">
      </label>
      <div class="file-picked" id="bannerPicked" style="display:none">
        <img id="bannerThumb" alt="" style="display:none">
        <span id="bannerName"></span>
        <button type="button" id="bannerRemove">সরান</button>
      </div>
      {_crop_wide_btn("bannerCropBtn")}
      <p class="ad-size-note">১২০০ × ৬২৮ ছবি দিলে ক্রপ লাগবে না।</p>
    </div>
    <label>চাপ দিলে যাবে</label>
    <input type="text" name="banner_link" value="{escape(house.get("link", ""))}" placeholder="https://shobder-shohor-dashboard.onrender.com/advertise">
    <button type="submit" class="btn-solid">ব্যানার বদলান</button>
  </form>
</div>
"""
    stories = data.get("stories", [])
    _er = _earnings(data, stories)
    summary_html = (
        '<div class="adm-kpi ads-kpi3">'
        f'<div class="kpi"><div class="num">{bn_num(sum(1 for a in ads if _ad_is_live(a)))}</div><div class="lbl">চালু বিজ্ঞাপন</div></div>'
        f'<div class="kpi"><div class="num">{bn_num(len(pending))}</div><div class="lbl">বুকিং অপেক্ষায়</div></div>'
        f'<div class="kpi"><div class="num">{_taka2(_er["total"])}</div><div class="lbl">মোট বিজ্ঞাপন আয়</div></div>'
        '</div>'
    )
    # হিসাব — প্রতিটি বিজ্ঞাপনের টাকা, TrxID, মেয়াদ, অবস্থা + মোট জমা।
    # শুধু আসল রেকর্ড থেকে; জমা না থাকলে সেই ঘরটা দেখানোই হয় না
    # (৳০ বানানো হয় না)। মোট = জমা থাকা টাকার যোগফল।
    _acc_rows = ""
    _acc_total = 0.0
    for a in ads:
        _amt = float(a.get("amount") or 0)
        if not a.get("demo"):
            _acc_total += _amt
        _sd = (a.get("start_date") or "").strip()
        _ed = (a.get("end_date") or "").strip()
        _bits = []
        _payer = (a.get("payer", "") or "").strip()
        if _payer:
            _bits.append(_payer)
        if _amt:
            _bits.append(_taka(_amt))
        _trx = (a.get("trxid") or "").strip()
        if _trx:
            _bits.append("TrxID " + _trx)
        if _sd or _ed:
            _bits.append(f'{_sd or "—"} → {_ed or "—"}')
        _bits.append(_ad_status_label(a))
        if a.get("demo"):
            _bits.append("ডেমো")
        _acc_rows += (
            f'<div class="acc-row"><span class="acc-t">{escape(a.get("title", ""))}</span>'
            f'<span class="acc-meta">{escape(" • ".join(_bits))}</span></div>'
        )
    if _acc_rows:
        accounting_html = (
            '<details class="balance-detail"><summary>বিজ্ঞাপনের হিসাব</summary>'
            '<div class="acc-card">' + _acc_rows +
            '<div class="acc-total"><span>মোট জমা</span><span>' + _taka(_acc_total) + '</span></div>'
            '</div></details>'
        )
    else:
        accounting_html = "" 
    _live_n = sum(1 for a in ads if _ad_is_live(a))
    body = f"""
<div class="ads-page">
<div class="sec-head"><h2>বিজ্ঞাপন</h2></div>
<nav class="ads-tabs" aria-label="বিজ্ঞাপন">
<button type="button" class="ads-tab active" data-ads-tab="live">চলমান</button>
<button type="button" class="ads-tab" data-ads-tab="booking">বুকিং</button>
<button type="button" class="ads-tab" data-ads-tab="new">নতুন বিজ্ঞাপন</button>
<button type="button" class="ads-tab" data-ads-tab="house">হাউস ব্যানার</button>
</nav>
<section class="ads-sec" data-ads-panel="live">
  <div class="ads-sec-head"><h3>চলমান</h3>{f'<span class="ads-badge">{bn_num(_live_n)}</span>' if _live_n else ''}</div>
  {rows or '<p class="adm-empty">এখনো কোনো চালু বিজ্ঞাপন নেই।</p>'}
  {('<div class="ads-sec-head" style="margin-top:16px"><h3>বন্ধ / মেয়াদ শেষ</h3></div>' + rows_off) if rows_off else ''}
  {accounting_html}
</section>
<section class="ads-sec" data-ads-panel="booking" hidden>
  <div class="ads-sec-head"><h3>বুকিং</h3>{f'<span class="ads-badge">{bn_num(len(pending))}</span>' if pending else ''}</div>
  {booking_rows}
</section>
<section class="ads-sec" data-ads-panel="new" hidden>
  <div class="ads-sec-head"><h3>নতুন বিজ্ঞাপন</h3></div>
<div class="composer ads-composer">
<div class="card">
  <form class="ads-form ads-form-admin" method="post" enctype="multipart/form-data">
    <div class="field">
      <label class="file-drop" for="adMedia" id="fileDrop">
        <div class="fd-ic">{ICON_IMG}</div>
        <div class="fd-t">ছবি যোগ করুন</div>
        <div class="fd-s">১২০০ × ৬২৮ • সর্বোচ্চ ১৬ MB</div>
        <input type="file" id="adMedia" name="media" accept="image/*">
      </label>
      <div class="file-picked" id="mediaPicked" style="display:none">
        <img id="mediaThumb" alt="" style="display:none">
        <span id="mediaName"></span>
        <button type="button" id="mediaRemove">সরান</button>
      </div>
      {_crop_wide_btn("adCropBtn")}
      <p class="ad-size-note">১২০০ × ৬২৮ ছবি দিলে ক্রপ লাগবে না।</p>
    </div>
  <div class="ads-preview">
  <div class="pv-feedhead">
    <div class="pv-avatar">শ</div>
    <div class="pv-who"><b>শব্দের শহর</b><span>এখনই</span></div>
  </div>
  <div class="pv-banner" id="pvCard">
    <div class="pv-media">
      <img id="pvImg" alt="" style="display:none">
      <div class="pv-ph" id="pvPh">{MEGAPHONE}</div>
    </div>
    <div class="pv-body">
      <span class="pv-tag">বিজ্ঞাপন</span>
      <div class="pv-title" id="pvTitle">শিরোনাম লিখুন</div>
      <div class="pv-text" id="pvText">এক লাইনে বিজ্ঞাপনের কথা লিখুন</div>
      <span class="pv-cta" id="pvCta">{ICON_WEB}<span>Visit Website</span></span>
    </div>
  </div>
  </div>
    <div class="field">
      <label for="adTitle">শিরোনাম <span class="char-count" id="titleCount"></span></label>
      <input type="text" id="adTitle" name="title" required>
    </div>
    <div class="field">
      <label for="adText">ছোট লেখা <span class="char-count" id="textCount"></span></label>
      <input type="text" id="adText" name="text">
    </div>
    <div class="field">
      <label for="adBtnType">বোতাম</label>
      <select id="adBtnType" name="button_type">
        <option value="website">ওয়েবসাইট</option>
        <option value="whatsapp">WhatsApp</option>
        <option value="facebook">Facebook</option>
        <option value="call">কল করুন</option>
      </select>
    </div>
    <div class="field">
      <label for="adLink">লিংক</label>
      <input type="text" id="adLink" name="link" placeholder="https://…">
    </div>
    <div class="field days-field">
      <label for="adDays">কত দিন</label>
      <input type="number" id="adDays" name="days" min="0" max="365" value="0">
      <span class="bk-amt" id="adAmt">মোট ৳০</span>
    </div>
    <div class="field">
      <label for="adTrx">TrxID</label>
      <input type="text" id="adTrx" name="trxid" placeholder="বিকাশ TrxID">
    </div>
    <div class="switch-row">
      <div class="sw-text"><b>চালু</b></div>
      <label class="switch" for="adActive"><input type="checkbox" id="adActive" name="active" checked><span class="knob"></span></label>
    </div>
    <div class="switch-row">
      <div class="sw-text"><b>ডেমো</b><span>আয়ে গোনা হবে না</span></div>
      <label class="switch" for="adDemo"><input type="checkbox" id="adDemo" name="demo"><span class="knob"></span></label>
    </div>
    <button type="submit">যোগ করুন</button>
  </form>
</div>
</div>
</section>
<section class="ads-sec" data-ads-panel="house" hidden>
{house_html}
</section>
</div>
<script>(function(){{var t=document.querySelectorAll('[data-ads-tab]');t.forEach(function(b){{b.addEventListener('click',function(){{t.forEach(function(x){{x.classList.toggle('active',x===b)}});document.querySelectorAll('[data-ads-panel]').forEach(function(pn){{pn.hidden=pn.getAttribute('data-ads-panel')!==b.getAttribute('data-ads-tab')}});}})}})}})();</script>
<script>{AD_ICONS_JS}</script>
<script>{BANNER_DROP_JS}</script>
<script>{ADS_PREVIEW_JS}</script>
"""
    return page("বিজ্ঞাপন", "/ads", body, back=("/", "হোম"))


@app.route("/ads/<int:ad_id>/toggle", methods=["POST"])
@admin_required
def toggle_ad(ad_id):
    data = load_data()
    for a in data.get("ads", []):
        if a["id"] == ad_id:
            a["active"] = not a.get("active", False)
            flash("বিজ্ঞাপন চালু হয়েছে" if a["active"] else "বিজ্ঞাপন বন্ধ হয়েছে")
            save_data(data)
            break
    return redirect(url_for("ads_page"))


@app.route("/ads/<int:ad_id>/demo", methods=["POST"])
@admin_required
def toggle_ad_demo(ad_id):
    """ডেমো চিহ্ন উল্টানো — আগের ডেমো বিজ্ঞাপনেও চিহ্ন বসানো যায়,
    আবার তুলে দেওয়াও যায়। চিহ্ন থাকলে আয়ে গোনা হয় না।"""
    data = load_data()
    for a in data.get("ads", []):
        if a["id"] == ad_id:
            a["demo"] = not a.get("demo", False)
            flash("ডেমো হিসেবে চিহ্নিত হয়েছে — আয়ে গোনা হবে না"
                  if a["demo"] else "ডেমো চিহ্ন তুলে দেওয়া হয়েছে")
            save_data(data)
            break
    return redirect(url_for("ads_page"))


@app.route("/ads/<int:ad_id>/delete", methods=["POST"])
@admin_required
def delete_ad(ad_id):
    data = load_data()
    data["ads"] = [a for a in data.get("ads", []) if a["id"] != ad_id]
    save_data(data)
    flash("বিজ্ঞাপন মোছা হয়েছে")
    return redirect(url_for("ads_page"))


@app.route("/advertise", methods=["GET", "POST"])
def advertise():
    """বিজ্ঞাপন বুকিং ফর্ম — সবার জন্য খোলা, লগইন লাগে না।"""
    if request.method == "POST":
        data = load_data()
        name = (request.form.get("name") or "").strip()
        mobile = (request.form.get("mobile") or "").strip()
        title = (request.form.get("title") or "").strip()
        text = (request.form.get("text") or "").strip()
        link = normalize_ad_link((request.form.get("link") or "").strip(),
                                 (request.form.get("button_type") or "website").strip())
        if not (name and mobile and title):
            flash("নাম, মোবাইল আর শিরোনাম দিন")
            return redirect(url_for("advertise"))
        _days, _amount = _ad_days_amount(request.form)
        if _days < 1:
            _days, _amount = 1, AD_RATE_PER_DAY
        _trxid = (request.form.get("trxid") or "").strip()[:40]
        bid = data.get("next_booking_id", 1)
        # ছবিই শুধু — ভিডিও ফাইল এলেও জমা হয় না, লিংক থেকে ছবিও নয়।
        media_file = request.files.get("media")
        up_img = None
        up_err = None
        if media_file and getattr(media_file, "filename", ""):
            _mn = secure_filename(media_file.filename)
            _ext = _mn.rsplit(".", 1)[-1].lower() if "." in _mn else ""
            if _ext in COVER_IMG_EXT:
                up_img, _up_vid, up_err = save_media(media_file, bid)
        if up_err:
            # ছবি না উঠলে ছবি ছাড়া বুকিং নেওয়া হয় না।
            flash(_upload_error_message(up_err))
            return redirect(url_for("advertise"))
        image_url = up_img or ""
        data.setdefault("ad_bookings", []).append({
            "id": bid, "name": name, "mobile": mobile, "title": title,
            "text": text, "image_url": image_url, "video_url": "",
            "link": link, "status": "pending", "created": now_str(),
            "amount": _amount, "trxid": _trxid, "days": _days,
            "demo": False,
        })
        data["next_booking_id"] = bid + 1
        try:
            save_data(data)
        except Exception:
            flash("বুকিং জমা হয়নি, একটু পরে আবার চেষ্টা করো")
            return redirect(url_for("advertise"))
        body = """
<div class="empty-hero">
  <div class="eh-ic"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 12.5l5 5L20 6.5"/></svg></div>
  <h2>অনুরোধ পাঠানো হয়েছে</h2>
  <p>শীঘ্রই যোগাযোগ করব।</p>
</div>
"""
        return page("বিজ্ঞাপন বুক করুন", "", body, back=("/", "হোম"))
    body = f"""
<div class="composer ads-composer">
<div class="card">
  <form class="ads-form" method="post" enctype="multipart/form-data">
    <div class="field">
      <label for="bkName">নাম</label>
      <input type="text" id="bkName" name="name" placeholder="আপনার নাম" required>
    </div>
    <div class="field">
      <label for="bkMobile">মোবাইল</label>
      <input type="tel" id="bkMobile" name="mobile" placeholder="01XXXXXXXXX" required>
    </div>
    <div class="field">
      <label class="file-drop" for="bkMedia" id="bkFileDrop">
        <div class="fd-ic">{ICON_IMG}</div>
        <div class="fd-t">ছবি যোগ করুন</div>
        <div class="fd-s">১২০০ × ৬২৮ • সর্বোচ্চ ১৬ MB</div>
        <input type="file" id="bkMedia" name="media" accept="image/*">
      </label>
      <div class="file-picked" id="bkPicked" style="display:none">
        <img id="bkThumb" alt="" style="display:none">
        <span id="bkFileName"></span>
        <button type="button" id="bkRemove">সরান</button>
      </div>
      {_crop_wide_btn("bkCropBtn")}
      <p class="ad-size-note">১২০০ × ৬২৮ ছবি দিলে ক্রপ লাগবে না।</p>
    </div>
  <div class="ads-preview">
  <div class="pv-feedhead">
    <div class="pv-avatar">শ</div>
    <div class="pv-who"><b>শব্দের শহর</b><span>এখনই</span></div>
  </div>
  <div class="pv-banner" id="bkPvCard">
    <div class="pv-media">
      <img id="bkPvImg" alt="" style="display:none">
      <div class="pv-ph" id="bkPvPh">{MEGAPHONE}</div>
    </div>
    <div class="pv-body">
      <span class="pv-tag">বিজ্ঞাপন</span>
      <div class="pv-title" id="bkPvTitle">শিরোনাম লিখুন</div>
      <div class="pv-text" id="bkPvText">এক লাইনে বিজ্ঞাপনের কথা লিখুন</div>
      <span class="pv-cta" id="bkPvCta">{ICON_WEB}<span>Visit Website</span></span>
    </div>
  </div>
  </div>
    <div class="field">
      <label for="bkTitle">শিরোনাম</label>
      <input type="text" id="bkTitle" name="title" required>
    </div>
    <div class="field">
      <label for="bkText">ছোট লেখা</label>
      <input type="text" id="bkText" name="text">
    </div>
    <div class="field">
      <label for="bkType">বোতাম</label>
      <select id="bkType" name="button_type">
        <option value="website">ওয়েবসাইট</option>
        <option value="whatsapp">WhatsApp</option>
        <option value="facebook">Facebook</option>
        <option value="call">কল করুন</option>
      </select>
    </div>
    <div class="field">
      <label for="bkLink">লিংক</label>
      <input type="text" id="bkLink" name="link" placeholder="https://…">
    </div>
    <div class="field bkash-box">
      <label>পেমেন্ট — বিকাশ</label>
      <p class="bkash-note">বিকাশ <b>Send Money</b> করুন <b>{BKASH_NUMBER}</b> নম্বরে — <b>৳১০/দিন</b>। তারপর নিচে TrxID লিখুন।</p>
    </div>
    <div class="field days-field">
      <label for="bkDays">কত দিন</label>
      <input type="number" id="bkDays" name="days" min="1" max="365" value="1" required>
      <span class="bk-amt" id="bkAmt">মোট ৳১০</span>
    </div>
    <div class="field">
      <label for="bkTrx">TrxID</label>
      <input type="text" id="bkTrx" name="trxid" placeholder="বিকাশ TrxID">
    </div>
    <button type="submit">বুক করুন</button>
  </form>
</div>
</div>
<script>{AD_ICONS_JS}</script>
<script>{BOOK_PREVIEW_JS}</script>
"""
    return page("বিজ্ঞাপন বুক করুন", "", body, back=("/", "হোম"))


@app.route("/ads/bookings/<int:bid>/approve", methods=["POST"])
@admin_required
def approve_booking(bid):
    """বুকিং অনুরোধ অনুমোদন — চালু বিজ্ঞাপন হয়। টাকার হিসাব
    (টাকা/TrxID/দিন/মেয়াদ/দাতা) বিজ্ঞাপনেই জমে, আর বুকিংটা
    "approved" হয়ে রেকর্ড হিসেবে থেকে যায় — মোছা হয় না।"""
    data = load_data()
    bookings = data.get("ad_bookings", [])
    for b in bookings:
        if b["id"] == bid and b.get("status", "pending") == "pending":
            ad_id = data.get("next_ad_id", 1)
            _days = int(b.get("days") or 0)
            _start, _end = _ad_dates(_days)
            # ডেমো হিসেবে অনুমোদন — বুকিংয়ে চিহ্ন থাকলে, বা অনুমোদনের
            # বোতামে demo=1 দিলে, বিজ্ঞাপনটাও ডেমো হয়; আয়ে গোনা হয় না।
            _demo = bool(b.get("demo")) or (request.form.get("demo") or "") == "1"
            data.setdefault("ads", []).append({
                "id": ad_id,
                "title": b.get("title", ""),
                "text": b.get("text", ""),
                "image_url": b.get("image_url", ""),
                "video_url": b.get("video_url", ""),
                "link": b.get("link", ""),
                "active": True,
                "created": now_str(),
                "amount": float(b.get("amount") or 0),
                "trxid": (b.get("trxid") or "").strip(),
                "days": _days,
                "start_date": _start,
                "end_date": _end,
                "payer": (b.get("name") or "").strip(),
                "demo": _demo,
            })
            data["next_ad_id"] = ad_id + 1
            b["status"] = "approved"
            b["demo"] = _demo
            save_data(data)
            flash("বিজ্ঞাপন চালু হয়েছে")
            break
    return redirect(url_for("ads_page"))


@app.route("/ads/bookings/<int:bid>/delete", methods=["POST"])
@admin_required
def delete_booking(bid):
    data = load_data()
    data["ad_bookings"] = [b for b in data.get("ad_bookings", []) if b["id"] != bid]
    save_data(data)
    flash("অনুরোধ মোছা হয়েছে")
    return redirect(url_for("ads_page"))


def _api_comment(c, sid, idx, story):
    """গেটওয়ের জন্য মন্তব্য — আইডিসহ, যাতে উত্তর দেওয়া যায়।
    role নাম দিয়ে যাচাই করে দেওয়া হয় (ব্যাজের নিয়ম একই) —
    টাইপ করা নামে ব্যাজ নেই, গেটওয়েতেও নয়।"""
    return {
        "id": "s%d-%d" % (sid, idx),
        "name": c.get("name", "") or "",
        "text": c.get("text", "") or "",
        "created": c.get("created", "") or "",
        "likes": int(c.get("likes", 0) or 0),
        "role": _validated_comment_role(c, story),
        "replies": [{
            "id": "s%d-%d-r%d" % (sid, idx, j),
            "name": r.get("name", "") or "",
            "text": r.get("text", "") or "",
            "created": r.get("created", "") or "",
            "likes": int(r.get("likes", 0) or 0),
            "role": _validated_comment_role(r, story),
        } for j, r in enumerate(c.get("replies", []) or [])],
    }


def _api_field(name):
    """পাবলিক API-র ঘর — JSON বা ফর্ম, যেটা এসেছে সেটাই।"""
    v = ""
    try:
        if request.is_json:
            v = (request.get_json(silent=True) or {}).get(name, "") or ""
    except Exception:
        v = ""
    if not v:
        v = request.form.get(name, "") or ""
    return str(v).strip()


def _api_comment_index(reply_to):
    """reply_to থেকে মন্তব্যের নম্বর — 's12-3' বা '3' দুটোই চলে।"""
    v = (reply_to or "").strip()
    if v.isdigit():
        return int(v)
    if v.startswith("s") and "-" in v:
        tail = v.rsplit("-", 1)[-1]
        if tail.isdigit():
            return int(tail)
    return None


@app.route("/api/stories")
def api_stories():
    """গেটওয়ের জন্য পাবলিক গল্পের তালিকা — পাঠকের অ্যাকাউন্ট লাগে না।
    অধ্যায়সহ পুরো গল্প, ভিউ/লাইক/কমেন্ট সংখ্যা সহ।"""
    data = load_data()
    out = []
    for st in sorted([x for x in data.get("stories", []) if _is_public_story(x)],
                     key=lambda x: (x.get("created", ""), x.get("id", 0)), reverse=True):
        out.append({
            "id": st["id"], "title": st.get("title", ""),
            "author": st.get("author", ""),
            "author_photo": st.get("author_photo", ""),
            "genre": st.get("genre", ""),
            "cover": st.get("cover", ""), "created": st.get("created", ""),
            "pinned": bool(st.get("pinned")),
            "demo": bool(st.get("demo") or st.get("is_demo")),
            "views": int(st.get("views", 0) or 0),
            "likes": _total_reactions(st),
            "comments": len(st.get("comments", [])),
            "comments_list": [_api_comment(c, st["id"], i, st)
                              for i, c in enumerate(st.get("comments", []) or [])],
            "chapters": [{"id": c.get("id", 0), "title": c.get("title", ""),
                          "text": c.get("text", ""), "created": c.get("created", "")}
                         for c in _public_chapters(st)],
        })
    return jsonify({"stories": out})


def _norm_name(v):
    """লেখকের নাম এক রূপে আনে — আগের-পরের ফাঁকা, ভেতরের বাড়তি ফাঁকা
    আর ইউনিকোডের (NFD) ফারাক মুছে যায়। গল্পের author আর users-এর
    name দেখতে এক হলেও বানান একটু আলাদা হলে (যেমন ড় এক অক্ষরে না
    লিখে ড + ় লেখা) মিলে যায়; নইলে গল্পের লেখক তালিকায় আসে না।
    NFD, NFC নয় — ড়-এর মতো অক্ষর NFC-তে এক হয় না, NFD-তে হয়।"""
    return " ".join(unicodedata.normalize(
        "NFD", str(v or "")).split()).lower()


def _find_user_by_name(data, name):
    """users-এ নাম দিয়ে লেখক খোঁজা — _norm_name-এর ফারাক সহ্য করে;
    সক্রিয় লেখক আগে, তারপর নিষ্ক্রিয়। না মিললে None।"""
    key = _norm_name(name)
    if not key:
        return None
    found = None
    for u in data.get("users", []):
        if _norm_name(u.get("name", "")) == key:
            if u.get("active", True):
                return u
            if found is None:
                found = u
    return found


# গল্পের লেখক হিসেবে আসতে পারে, কিন্তু ভালোবাসা পাওয়ার লেখক নয় —
# অ্যাডমিনের গল্প "অ্যাডমিন" নামে যায়, আর নাম না থাকলে গেটওয়ে
# "শব্দের শহর" বসায়; এদের জন্য ভালোবাসার এন্ট্রি বানানো হয় না।
_NON_WRITER_AUTHORS = ("অ্যাডমিন", "শব্দের শহর")


@app.route("/api/writers")
def api_writers():
    """লেখকদের তালিকা — গেটওয়ের লেখক লেখিকা পাতার জন্য, গল্প না
    থাকলেও লেখক দেখায়। শুধু প্রকাশ্য তথ্যই ফেরে (নাম, ছবি, গল্পের
    সংখ্যা, ভিউ, লিঙ্গ) — মোবাইল, NID, ঠিকানা, ইমেইল, পাসওয়ার্ড
    কখনোই ফেরে না; ওগুলো শুধু অ্যাডমিনের, @admin_required পাতাতেই থাকে।
    গল্পের লেখকও থাকে: users-এ তার রেকর্ড না থাকলে, নিষ্ক্রিয় হলে বা
    নামের বানান একটু আলাদা হলে আগের তালিকায় সে আসত না — তাই তার
    প্রোফাইলে ভালোবাসা বোতামও আসত না। এখন গল্পের author নাম থেকেও
    এন্ট্রি বানানো হয় — users-এ মিললে তার আসল id দিয়ে (donate কলের
    জন্য), না মিললে id ছাড়া (donate_by_name=True) নামে গোনা নিশ্চিত
    ভালোবাসার সংখ্যাসহ।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"writers": []}), 503
    out = []
    seen = set()
    for u in data.get("users", []):
        if not u.get("active", True):
            continue
        name = (u.get("name") or "").strip()
        if not name:
            continue
        # ভেতরের বাড়তি ফাঁকা চাপা হয় — নইলে গল্পের author
        # ("ফারহানা ইসলাম") আর তালিকার নাম ("ফারহানা  ইসলাম") মেলে না।
        name = " ".join(name.split())
        st = _writer_stats(data, name)
        out.append({
            "id": u.get("id"),
            "name": name,
            "photo": (u.get("photo") or "").strip(),
            "gender": (u.get("gender") or "").strip(),
            "stories": int(st["stories"]),
            "views": int(st["views"]),
            "likes": int(st["likes"]),
            "comments": int(st["comments"]),
            "donations": _confirmed_donation_count(
                data, writer_id=u.get("id"), writer_name=name),
            "donate_by_name": False,
        })
        seen.add(_norm_name(name))
    # গল্পের লেখক — users-এর তালিকায় যারা আসেনি, তাদের এখানে ধরা হয়।
    by_name = {}
    for u in data.get("users", []):
        n = (u.get("name") or "").strip()
        if n:
            by_name.setdefault(_norm_name(n), u)
    authors = sorted({(s.get("author") or "").strip()
                      for s in data.get("stories", []) if _is_public_story(s)})
    for author in authors:
        if not author or author in _NON_WRITER_AUTHORS:
            continue
        if _norm_name(author) in seen:
            continue
        seen.add(_norm_name(author))
        u = by_name.get(_norm_name(author))
        st = _writer_stats(data, author)
        photo = (u.get("photo") or "").strip() if u else ""
        if not photo:
            for s in data.get("stories", []):
                if ((s.get("author") or "").strip() == author
                        and (s.get("author_photo") or "").strip()):
                    photo = s["author_photo"].strip()
                    break
        if u is not None:
            donations = _confirmed_donation_count(
                data, writer_id=u.get("id"))
        else:
            donations = _confirmed_donation_count(
                data, writer_name=author)
        out.append({
            "id": u.get("id") if u is not None else None,
            "name": author,
            "photo": photo,
            "gender": (u.get("gender") or "").strip() if u else "",
            "stories": int(st["stories"]),
            "views": int(st["views"]),
            "likes": int(st["likes"]),
            "comments": int(st["comments"]),
            "donations": donations,
            "donate_by_name": u is None,
        })
    out.sort(key=lambda w: (-w["views"], w["name"]))
    return jsonify({"writers": out})


@app.route("/api/stories/<int:story_id>/view", methods=["POST"])
def api_story_view(story_id):
    """গেটওয়ে থেকে ভিউ গোনা — শুধু গেটওয়েই গোনে। গেটওয়ে গল্প খোলা
    রেখে ৬০ সেকেন্ড পড়ার পর এক সেশনে (এক ট্যাবে) একবার পাঠায়।
    ড্যাশবোর্ড কখনো ভিউ গোনে না — শুধু সংখ্যাটা দেখায়।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"error": "unavailable"}), 503
    st = get_story(data, story_id)
    if not st or not _is_public_story(st):
        return jsonify({"error": "not found"}), 404
    st["views"] = int(st.get("views", 0) or 0) + 1
    today = datetime.now().strftime("%Y-%m-%d")
    vbd = st.get("views_by_date")
    if not isinstance(vbd, dict):
        vbd = {}
        st["views_by_date"] = vbd
    vbd[today] = int(vbd.get(today, 0) or 0) + 1
    save_data(data)
    return jsonify({"views": st["views"]})


@app.route("/api/stories/<int:story_id>/react", methods=["POST"])
def api_story_react(story_id):
    """গেটওয়ে থেকে প্রতিক্রিয়া — নাম-মাত্র, অ্যাকাউন্ট ছাড়া।
    set-নিয়ম: এক ব্রাউজার (client চাবি) বা এক নাম এক গল্পে একটাই
    প্রতিক্রিয়া রাখতে পারে; kind খালি হলে তুলে নেওয়া হয়।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"ok": False, "error": "unavailable"}), 503
    st = get_story(data, story_id)
    if not st or not _is_public_story(st):
        return jsonify({"ok": False, "error": "not found"}), 404
    kind = _api_field("kind")
    if kind not in ("like", "sad", "haha", "angry", ""):
        return jsonify({"ok": False, "error": "bad kind"}), 400
    name = _api_field("name")
    client = _api_field("client")
    if name:
        key = "n:" + name[:40]
    elif client:
        key = "r:" + client[:40]
    else:
        return jsonify({"ok": False, "error": "no identity"}), 400
    r = _apply_reaction(st, kind, key)
    save_data(data)
    return jsonify({"ok": True, "kind": kind, "reactions": r, "likes": _total_reactions(st)})


@app.route("/api/stories/<int:story_id>/comment", methods=["POST"])
def api_story_comment(story_id):
    """গেটওয়ে থেকে মন্তব্য — নাম-মাত্র, অ্যাকাউন্ট ছাড়া। reply_to
    সার্ভার-মন্তব্যের আইডি (s<গল্প>-<নম্বর>) বা নম্বর হতে পারে।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"ok": False, "error": "unavailable"}), 503
    st = get_story(data, story_id)
    if not st or not _is_public_story(st):
        return jsonify({"ok": False, "error": "not found"}), 404
    name = _api_field("name")[:40]
    text = _api_field("text")[:2000]
    if not text:
        return jsonify({"ok": False, "error": "empty"}), 400
    cmts = st.get("comments")
    if not isinstance(cmts, list):
        cmts = []
        st["comments"] = cmts
    reply_to = _api_field("reply_to")
    if reply_to:
        idx = _api_comment_index(reply_to)
        if idx is None or idx < 0 or idx >= len(cmts):
            return jsonify({"ok": False, "error": "bad reply_to"}), 400
        parent = cmts[idx]
        reps = parent.get("replies")
        if not isinstance(reps, list):
            reps = []
            parent["replies"] = reps
        reps.append({"name": name, "text": text, "created": now_str(),
                     "likes": 0, "role": ""})
    else:
        cmts.append({"name": name, "text": text, "created": now_str(),
                     "likes": 0, "role": "", "replies": []})
    save_data(data)
    return jsonify({"ok": True, "comments": len(cmts),
                    "comments_list": [_api_comment(c, story_id, i, st)
                                      for i, c in enumerate(cmts)]})


@app.route("/api/letters", methods=["POST"])
def api_letters():
    """গেটওয়ে থেকে পাঠকের চিঠি — গল্পের পোস্ট থেকেই শুধু।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"error": "unavailable"}), 503
    payload = request.get_json(silent=True) or {}
    story_id = payload.get("story_id") or request.form.get("story_id")
    reader = (payload.get("reader_name") or request.form.get("reader_name") or "").strip()
    text = (payload.get("text") or request.form.get("text") or "").strip()
    try:
        story_id = int(story_id)
    except (TypeError, ValueError):
        return jsonify({"error": "story_id"}), 400
    if not reader or not text:
        return jsonify({"error": "name and text required"}), 400
    st = get_story(data, story_id)
    if not st or not _is_public_story(st):
        return jsonify({"error": "not found"}), 404
    lid = data.get("next_letter_id", 1)
    data["letters"].append({
        "id": lid, "story_id": story_id,
        "writer_name": st.get("author", ""), "reader_name": reader,
        "text": text, "created": now_str(), "reply": "", "reply_created": "",
    })
    data["next_letter_id"] = lid + 1
    try:
        save_data(data)
    except Exception:
        return jsonify({"error": "save failed"}), 503
    return jsonify({"ok": True, "id": lid}), 201


@app.route("/api/donations", methods=["POST"])
def api_donations_create():
    """গেটওয়ে থেকে ভালোবাসা — লেখকের প্রোফাইলের ফর্ম থেকে। টাকা
    সরাসরি লেখকের বিকাশে যায়; এখানে শুধু হিসাবটা জমা হয় — অবস্থা
    'অপেক্ষায়', লেখক নিশ্চিত করলেই তবে গোনা হয়। একই TrxID দুইবার
    চলে না।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"ok": False, "error": "unavailable"}), 503
    payload = request.get_json(silent=True) or {}
    try:
        writer_id = int(payload.get("writer_id") or request.form.get("writer_id") or 0)
    except (TypeError, ValueError):
        writer_id = 0
    # লেখক মেলানো — id দিয়ে, না মিললে নাম দিয়ে (গেটওয়ে ফলব্যাক
    # writer_name-ও পাঠায়)। active এখানে শর্ত নয়: active লগইনের
    # শর্ত, প্রকাশিত গল্পের লেখকের বিকাশে ভালোবাসা যাওয়ার শর্ত নয়;
    # গেটওয়ে বোতাম দেখায় শুধু গল্প আছে এমন লেখকেরই। মিললে জমা
    # রেকর্ডে লেখকের আসল id-ই বসে, যাতে নিশ্চিতকরণ মেলে।
    writer = next((u for u in data.get("users", [])
                   if int(u.get("id") or 0) == writer_id), None) if writer_id else None
    if not writer:
        wname = (payload.get("writer_name") or request.form.get("writer_name") or "").strip()
        if wname:
            writer = _find_user_by_name(data, wname)
    if not writer:
        return jsonify({"ok": False, "error": "writer not found"}), 404
    writer_id = int(writer.get("id") or 0)
    donor = (payload.get("donor_name") or request.form.get("donor_name") or "").strip()[:40]
    sender = _valid_mobile(payload.get("sender_mobile") or request.form.get("sender_mobile") or "")
    trxid = _norm_trxid(payload.get("trxid") or request.form.get("trxid") or "")
    try:
        amount = float(payload.get("amount") or request.form.get("amount") or 0)
    except (TypeError, ValueError):
        amount = 0.0
    if not donor:
        return jsonify({"ok": False, "error": "name required"}), 400
    if not sender:
        return jsonify({"ok": False, "error": "bad mobile"}), 400
    if amount <= 0 or amount > 100000:
        return jsonify({"ok": False, "error": "bad amount"}), 400
    if not trxid or len(trxid) < 4 or len(trxid) > 30:
        return jsonify({"ok": False, "error": "bad trxid"}), 400
    for d in data.get("donations", []):
        if _norm_trxid(d.get("trxid", "")) == trxid:
            return jsonify({"ok": False, "error": "duplicate trxid"}), 409
    did = data.get("next_donation_id", 1)
    data["donations"].append({
        "id": did, "writer_id": writer_id,
        "writer_name": writer.get("name", ""),
        "donor_name": donor, "sender_mobile": sender,
        "amount": round(amount, 2), "trxid": trxid,
        "status": "pending", "created": now_str(),
        "confirmed_at": "", "confirmed_by": "",
        "proof_url": "", "proof_expires": "",
    })
    data["next_donation_id"] = did + 1
    try:
        save_data(data)
    except Exception:
        return jsonify({"ok": False, "error": "save failed"}), 503
    return jsonify({"ok": True, "id": did}), 201


@app.route("/api/writers/<int:user_id>/donate")
def api_writer_donate(user_id):
    """ভালোবাসার ফর্মের জন্য এক লেখকের তথ্য — নাম, ছবি, বিকাশ নম্বর
    (join-এ দেওয়া মোবাইল), আর নিশ্চিত ভালোবাসার সংখ্যা। বিকাশ নম্বর
    শুধু এই ফর্মের জন্যই দেখায় — লেখকের তালিকায় কখনো নয়।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"error": "unavailable"}), 503
    # active এখানে শর্ত নয় — /api/donations-এর মন্তব্য দেখো: গল্প আছে
    # এমন লেখকের প্রোফাইলের বোতাম যাতে নিষ্ক্রিয় হলেও ফর্ম খুলতে পারে।
    writer = next((u for u in data.get("users", [])
                   if int(u.get("id") or 0) == user_id), None)
    if not writer:
        return jsonify({"error": "not found"}), 404
    return jsonify({
        "id": writer.get("id"), "name": writer.get("name", ""),
        "photo": (writer.get("photo") or "").strip(),
        "bkash": (writer.get("mobile") or "").strip(),
        "donations": _confirmed_donation_count(data, writer_id=user_id,
                                               writer_name=writer.get("name", "")),
    })


@app.route("/api/writers/by-name")
def api_writer_by_name():
    """নাম দিয়ে এক লেখকের ভালোবাসা-তথ্য — গেটওয়ে ফলব্যাক: /api/writers-এ
    লেখক না থাকলেও (বা নামের বানান একটু আলাদা হলেও) প্রোফাইলের ভালোবাসা
    বোতাম যাতে বিকাশ নম্বরসহ ফর্ম খুলতে পারে। users-এ মিললে তার id +
    /join-এর মোবাইল (বিকাশ) ফেরে; না মিললে id ছাড়া নাম + গল্পের ছবি +
    নামে নিশ্চিত ভালোবাসার সংখ্যা ফেরে — বিকাশ নম্বর না থাকায় তখন
    ফর্ম খোলে না, গেটওয়ে নরম বার্তা দেখায় (টাকা কোথায় যাবে, তা না
    জেনে ফর্ম খোলা হয় না)।"""
    try:
        data = load_data()
    except Exception:
        return jsonify({"error": "unavailable"}), 503
    name = (request.args.get("name") or "").strip()
    if not name:
        return jsonify({"error": "name required"}), 400
    writer = _find_user_by_name(data, name)
    if writer is not None:
        return jsonify({
            "id": writer.get("id"), "name": writer.get("name", ""),
            "photo": (writer.get("photo") or "").strip(),
            "bkash": (writer.get("mobile") or "").strip(),
            "donations": _confirmed_donation_count(data, writer_id=writer.get("id")),
        })
    photo = ""
    for s in data.get("stories", []):
        if ((s.get("author") or "").strip() == name
                and (s.get("author_photo") or "").strip()):
            photo = s["author_photo"].strip()
            break
    return jsonify({
        "id": None, "name": name, "photo": photo, "bkash": "",
        "donations": _confirmed_donation_count(data, writer_name=name),
    })


@app.route("/donations/<int:donation_id>/confirm", methods=["POST"])
@login_required
def donation_confirm(donation_id):
    """লেখকের নিশ্চিতকরণ — বিকাশের মেসেজের স্ক্রিনশট + টিক, দুটোই
    লাগে; একটা ছাড়া নিশ্চিত হয় না। TrxID আবার লিখতে হয় না — যিনি
    পাঠিয়েছেন তিনিই দিয়েছেন। নিশ্চিত হলেই প্রোফাইলের ভালোবাসা ১ বাড়ে।"""
    data = load_data()
    dn = next((d for d in data.get("donations", [])
               if int(d.get("id") or 0) == donation_id), None)
    if not dn:
        flash("এই ভালোবাসাটি পাওয়া যায়নি")
        return redirect(url_for("home"))
    if is_admin():
        flash("নিশ্চিতকরণ লেখকই করবেন")
        return redirect(url_for("home"))
    me = session_user() or {}
    if int(dn.get("writer_id") or 0) != int(me.get("id") or 0):
        flash("এই ভালোবাসাটি আপনার নয়")
        return redirect(url_for("home"))
    if (dn.get("status") or "pending") != "pending":
        flash("এটি আগেই নিশ্চিত হয়েছে")
        return redirect(url_for("home"))
    if request.form.get("received") != "1":
        flash("টাকা পেয়েছেন — টিক দিন")
        return redirect(url_for("home"))
    proof = request.files.get("proof")
    if not proof or not getattr(proof, "filename", ""):
        flash("বিকাশের মেসেজের স্ক্রিনশট দিন")
        return redirect(url_for("home"))
    url, err = upload_to_cloudinary(proof)
    if not url:
        flash(_upload_error_message(err) if err else "ছবিটি ওঠেনি, আবার চেষ্টা করো")
        return redirect(url_for("home"))
    dn["status"] = "confirmed"
    dn["confirmed_at"] = now_str()
    dn["confirmed_by"] = writer_name()
    dn["proof_url"] = url
    dn["proof_expires"] = (datetime.now() + timedelta(days=10)).strftime("%Y-%m-%d")
    save_data(data)
    flash("ভালোবাসা জমা হয়েছে")
    return redirect(url_for("home"))


@app.route("/withdrawals/request", methods=["POST"])
@login_required
def withdrawal_request():
    """টাকা তুলুন — এক চাপে অ্যাডমিনকে খোঁচা। লেখকের বিকাশ নম্বর
    /join-এই দেওয়া আছে, আর চাওয়া হয় না। একই লেখকের অপেক্ষমাণ
    অনুরোধ থাকলে নতুন করে জমা হয় না।"""
    if is_admin():
        flash("টাকা তোলা লেখকদের জন্য")
        return redirect(url_for("home"))
    data = load_data()
    me = session_user() or {}
    wname = writer_name()
    # বিকাশ নম্বর /join-এর রেকর্ড থেকে (সেশনে মোবাইল থাকে না)।
    _u = next((u for u in data.get("users", [])
               if int(u.get("id") or 0) == int(me.get("id") or 0)), None)
    bkash = ((_u or {}).get("mobile") or "").strip()
    pend = next((w for w in data.get("withdrawals", [])
                 if int(w.get("writer_id") or 0) == int(me.get("id") or 0)
                 and (w.get("status") or "pending") == "pending"), None)
    if pend:
        flash("অনুরোধ আগেই পাঠানো হয়েছে — অ্যাডমিন জানেন")
        return redirect(url_for("home"))
    wid = int(data.get("next_withdrawal_id", 1) or 1)
    data.setdefault("withdrawals", []).append({
        "id": wid, "writer_id": int(me.get("id") or 0), "writer_name": wname,
        "bkash": bkash,
        "status": "pending", "created": now_str(),
        "paid_at": "", "paid_by": "", "trxid": "",
        "amount": _writer_available(data, wname),
    })
    data["next_withdrawal_id"] = wid + 1
    save_data(data)
    flash("অ্যাডমিনকে জানানো হয়েছে")
    return redirect(url_for("home"))


@app.route("/withdrawals/<int:wid>/pay", methods=["POST"])
@login_required
def withdrawal_pay(wid):
    """অ্যাডমিন টাকা দিয়েছেন — বিকাশে Send Money করে TrxID লিখে
    নিশ্চিত করেন। ৳৫০০-র ওপরে হলেই দেওয়া যায়, পুরো টাকাটাই দেওয়া হয়।"""
    if not is_admin():
        flash("এটি অ্যাডমিনের কাজ")
        return redirect(url_for("home"))
    data = load_data()
    w = next((x for x in data.get("withdrawals", [])
              if int(x.get("id") or 0) == wid), None)
    if not w:
        flash("এই অনুরোধটি পাওয়া যায়নি")
        return redirect(url_for("home"))
    if (w.get("status") or "pending") != "pending":
        flash("এটি আগেই দেওয়া হয়েছে")
        return redirect(url_for("home"))
    avail = _writer_available(data, w.get("writer_name", ""))
    if avail <= WITHDRAW_MIN:
        flash("এখনো ৳৫০০ হয়নি — দেওয়া যাবে না")
        return redirect(url_for("home"))
    trxid = (request.form.get("trxid") or "").strip()
    if not trxid:
        flash("বিকাশ TrxID লিখুন")
        return redirect(url_for("home"))
    w["status"] = "paid"
    w["amount"] = avail
    w["paid_at"] = now_str()
    w["paid_by"] = writer_name()
    w["trxid"] = trxid
    save_data(data)
    flash("টাকা দেওয়া হয়েছে বলে জমা হলো")
    return redirect(url_for("home"))


@app.route("/api/ads")
def api_ads():
    """সক্রিয় বিজ্ঞাপনগুলো — গল্পের সাইট (গেটওয়ে) এখান থেকে নিয়ে ফিডে দেখায়।"""
    data = load_data()
    active = [
        {
            "title": a["title"],
            "text": a.get("text", ""),
            # ডেমোতে অন্য ব্র্যান্ডের ছবি/ভিডিও পাঠানো হয় না — গেটওয়ে
            # শব্দের শহরের নিজের ডেমো দৃশ্য দেখায়।
            "image_url": "" if a.get("demo") else a.get("image_url", ""),
            "video_url": "" if a.get("demo") else a.get("video_url", ""),
            "link": a.get("link", ""),
            "button_type": ad_button_type(a.get("link", "")),
            "button_label": ad_button_label(a.get("link", "")),
            "demo": bool(a.get("demo")),
        }
        for a in data.get("ads", [])
        # ডেমো বিজ্ঞাপন মেয়াদ শেষ হলেও ফিডে "ডেমো" লেবেলসহ দেখা যাবে
        # (সক্রিয় ডেমো প্রদর্শন); আয়ে কখনো গোনা নয়।
        if _ad_is_live(a) or a.get("demo")
    ]
    house = (data.get("settings", {}).get("house_banner") or {})
    return jsonify({"ads": active, "book_url": ADVERTISE_URL,
                    "house_banner": {"image_url": house.get("image_url", ""),
                                     "link": house.get("link", "")}})


# ---------------------------------------------------------------------------
if __name__ == "__main__":
    port = int(os.environ.get("PORT", "10000"))
    app.run(host="0.0.0.0", port=port)

