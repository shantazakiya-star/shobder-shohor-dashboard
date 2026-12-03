# -*- coding: utf-8 -*-
"""
শব্দের শহর — ড্যাশবোর্ড

এক ফাইলের Flask অ্যাপ। গল্প লেখা, পর্ব যোগ করা, গল্পের তালিকা, কমেন্ট ও
লাইক-পরিসংখ্যান দেখা যায়। ডেটা পাশের stories.json ফাইলে থাকে — কোনো
আলাদা ডেটাবেস নেই।

চালানো:  python main.py
Render:  Build: pip install -r requirements.txt | Start: python main.py
"""
import json
import os
from datetime import datetime

from flask import (Flask, flash, get_flashed_messages, jsonify, redirect,
                   request, send_from_directory, url_for)
from markupsafe import escape
from werkzeug.utils import secure_filename

app = Flask(__name__)
app.secret_key = os.environ.get("FLASK_SECRET_KEY", "shobder-shohor-local")

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_FILE = os.path.join(BASE_DIR, "stories.json")

# বিজ্ঞাপনের ছবি/ভিডিও আপলোড — সার্ভারের uploads/ ফোল্ডারে থাকে।
# সতর্কতা: Render ফ্রি প্ল্যানে স্থায়ী ডিস্ক নেই, তাই রিস্টার্ট/রিডিপ্লয়ে
# আপলোড করা ফাইল মুছে যেতে পারে। দীর্ঘমেয়াদে রাখতে Cloudinary লিংক ব্যবহার করুন।
UPLOAD_DIR = os.path.join(BASE_DIR, "uploads")
ALLOWED_EXT = {"png", "jpg", "jpeg", "gif", "webp", "mp4", "webm", "mov"}
VIDEO_EXT = {"mp4", "webm", "mov"}

app.config["MAX_CONTENT_LENGTH"] = 16 * 1024 * 1024  # সর্বোচ্চ ১৬ MB


def save_media(file_storage, ad_id):
    """বিজ্ঞাপনের ছবি/ভিডিও ফাইল সার্ভারে রাখে। (image_url, video_url) ফেরত দেয়।"""
    if not file_storage or not file_storage.filename:
        return None, None
    name = secure_filename(file_storage.filename)
    ext = name.rsplit(".", 1)[-1].lower() if "." in name else ""
    if ext not in ALLOWED_EXT:
        return None, None
    os.makedirs(UPLOAD_DIR, exist_ok=True)
    fname = f"ad_{ad_id}_{name}"
    file_storage.save(os.path.join(UPLOAD_DIR, fname))
    url = f"/uploads/{fname}"
    if ext in VIDEO_EXT:
        return None, url
    return url, None


# ---------------------------------------------------------------------------
# ডেটা স্টোর (JSON ফাইল)
# ---------------------------------------------------------------------------
def load_data():
    if not os.path.exists(DATA_FILE):
        return {"stories": [], "next_id": 1, "ads": [], "next_ad_id": 1}
    try:
        with open(DATA_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        data.setdefault("stories", [])
        data.setdefault("next_id", 1)
        data.setdefault("ads", [])
        data.setdefault("next_ad_id", 1)
        return data
    except (json.JSONDecodeError, OSError):
        return {"stories": [], "next_id": 1, "ads": [], "next_ad_id": 1}


def save_data(data):
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    os.replace(tmp, DATA_FILE)


def now_str():
    return datetime.now().strftime("%Y-%m-%d %H:%M")


def get_story(data, story_id):
    for s in data["stories"]:
        if s["id"] == story_id:
            return s
    return None


# ---------------------------------------------------------------------------
# UI — নরম রোমান্টিক সাজ (blush / rosewood / gold, Noto Serif Bengali)
# ---------------------------------------------------------------------------
CSS = """
* { box-sizing: border-box; }
:root {
  --blush: #fdf6f3;
  --blush-2: #f9e8ec;
  --rose: #8e2a46;
  --rose-soft: #a8435f;
  --rose-deep: #6e1e35;
  --gold: #c49a3c;
  --gold-soft: #e6cf9a;
  --ink: #4a2c35;
  --muted: #8a6a72;
  --line: #f0d4da;
  --card: #fffdfc;
}
html { -webkit-text-size-adjust: 100%; }
body {
  margin: 0;
  padding-bottom: 96px;
  background:
    radial-gradient(640px 320px at 50% -80px, #fbe3e7 0, rgba(251, 227, 231, 0) 70%),
    #fdf6f3;
  color: var(--ink);
  font-family: 'Noto Serif Bengali', serif; line-height: 1.8;
}
a { color: var(--rose); text-decoration: none; }

/* ——— মাথা (মাস্টহেড) ——— */
header { text-align: center; padding: 30px 16px 6px; }
header h1 { margin: 0; font-size: 2.1rem; font-weight: 700; letter-spacing: .5px; line-height: 1.25; color: var(--rose); }
header p { margin: 6px 0 0; font-size: .88rem; letter-spacing: 2px; text-transform: uppercase; color: var(--muted); }
.orn { display: flex; align-items: center; justify-content: center; gap: 12px; margin-top: 12px; color: var(--gold); font-size: .95rem; }
.orn span { display: block; width: 52px; height: 1px; background: linear-gradient(90deg, transparent, #d9b45b); }
.orn span:last-child { background: linear-gradient(90deg, #d9b45b, transparent); }

/* ——— নেভিগেশন ——— */
nav {
  position: fixed; left: 50%; transform: translateX(-50%); bottom: 14px; z-index: 30;
  display: flex; gap: 4px;
  padding: 6px; background: rgba(255, 253, 252, .96);
  backdrop-filter: blur(10px);
  border: 1px solid var(--line); border-radius: 999px;
  box-shadow: 0 10px 30px rgba(142, 42, 70, .18);
  max-width: calc(100vw - 20px);
}
nav a {
  display: inline-flex; align-items: center; gap: 6px;
  border-radius: 999px; padding: 8px 14px; min-height: 44px; font-size: .92rem; color: var(--rose);
  white-space: nowrap; transition: all .18s ease;
}
nav a svg { flex: none; }
nav a.active {
  background: linear-gradient(135deg, var(--rose-soft), var(--rose));
  color: #fff;
  box-shadow: 0 4px 12px rgba(142, 42, 70, .3);
}
nav a .lbl-short { display: none; }

main { max-width: 720px; margin: 0 auto; padding: 10px 16px 40px; }

h2 {
  text-align: center; color: var(--rose); font-size: 1.45rem;
  margin: 30px 0 8px; line-height: 1.4;
}
h2:first-child { margin-top: 10px; }
h3 { color: var(--rose); margin: 0 0 4px; }
.lead { color: var(--muted); margin: 2px 0 14px; text-align: center; }

/* ——— কার্ড ——— */
.card {
  background: var(--card); border: 1px solid var(--line); border-radius: 20px;
  padding: 20px 22px; margin: 16px 0;
  box-shadow: 0 6px 22px rgba(142, 42, 70, .06);
}
.card.link { transition: transform .18s ease, box-shadow .18s ease; }
.card.link:hover { transform: translateY(-2px); box-shadow: 0 10px 26px rgba(142, 42, 70, .12); }

/* ——— পরিসংখ্যান ——— */
.stats {
  display: grid; grid-template-columns: repeat(4, 1fr); gap: 1px;
  background: var(--line); border: 1px solid var(--line); border-radius: 20px;
  overflow: hidden; margin-top: 16px;
  box-shadow: 0 6px 22px rgba(142, 42, 70, .06);
}
.stat { background: var(--card); padding: 18px 6px 16px; text-align: center; }
.stat .ic {
  width: 38px; height: 38px; margin: 2px auto 6px; border-radius: 50%;
  background: var(--blush-2); color: var(--rose);
  display: flex; align-items: center; justify-content: center;
}
.stat .num { font-size: 2rem; font-weight: 700; color: var(--rose); line-height: 1.15; }
.stat .lbl { font-size: .9rem; color: var(--muted); }

/* ——— ব্যাজ ও মেটা ——— */
.meta { font-size: .85rem; color: var(--muted); }
.badge {
  display: inline-block; background: var(--blush-2); color: var(--rose);
  border: 1px solid #e8c8cf; border-radius: 999px; padding: 1px 11px;
  font-size: .82rem; vertical-align: middle;
}
.badge.gold { background: #f8efdb; color: #7a5c14; border-color: #e3cd9a; }
.pill-on, .pill-off {
  display: inline-block; border-radius: 999px; padding: 1px 11px; font-size: .82rem;
}
.pill-on { background: #f3e8c8; color: #7a5c14; border: 1px solid #e3cd9a; }
.pill-off { background: #f0e6e8; color: var(--muted); border: 1px solid #e0cdd2; }

/* ——— পর্ব ও কমেন্ট ——— */
.chapter { white-space: pre-wrap; font-size: 1.05rem; line-height: 2; }
.chapter::first-letter {
  font-size: 2.7em; float: left; line-height: .9; padding: 4px 10px 0 0;
  color: var(--rose); font-weight: 700;
}
.comment { display: flex; gap: 12px; align-items: flex-start; }
.avatar {
  flex: none; width: 38px; height: 38px; border-radius: 50%;
  display: inline-flex; align-items: center; justify-content: center;
  color: #fff; font-weight: 700; font-size: 1.05rem;
  box-shadow: inset 0 0 0 2px rgba(255,255,255,.35);
}
.comment .cbody { flex: 1; min-width: 0; }
.comment .cbody p { margin: 2px 0 0; }

/* ——— ফর্ম ——— */
label { display: block; margin: 14px 0 5px; font-weight: 600; color: var(--rose); font-size: .95rem; }
input[type=text], select, textarea {
  width: 100%; padding: 12px 14px; border: 1.5px solid #e6c3cb; border-radius: 12px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem; background: #fff; color: var(--ink);
  transition: border-color .15s ease, box-shadow .15s ease;
}
input[type=text]:focus, select:focus, textarea:focus {
  outline: none; border-color: var(--rose);
  box-shadow: 0 0 0 3px rgba(142, 42, 70, .12);
}
textarea { min-height: 180px; line-height: 1.9; resize: vertical; }
input[type=checkbox] { width: 18px; height: 18px; accent-color: var(--rose); vertical-align: -3px; }
button, .btn {
  display: inline-flex; align-items: center; justify-content: center; gap: 8px;
  background: linear-gradient(135deg, var(--rose-soft), var(--rose));
  color: #fff; border: none; border-radius: 999px; padding: 11px 24px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem; font-weight: 600;
  cursor: pointer; margin-top: 14px; min-height: 48px;
  box-shadow: 0 6px 16px rgba(142, 42, 70, .25);
  transition: transform .15s ease, box-shadow .15s ease;
  text-decoration: none;
}
button:hover, .btn:hover { transform: translateY(-1px); box-shadow: 0 9px 20px rgba(142, 42, 70, .3); }
button:active, .btn:active { transform: translateY(0); }
.btn.gold { background: linear-gradient(135deg, #d9b45b, var(--gold)); color: #4a3410; }
.btn.light { background: #fff; color: var(--rose); border: 1.5px solid #e0b8c2; box-shadow: none; }
.btn.light:hover { border-color: var(--rose); }
.btn.danger { background: #fff; color: #a33; border: 1.5px solid #e5b8b8; box-shadow: none; }
.btn.danger:hover { border-color: #a33; }
.btn-row { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; }
.btn-row .btn, .btn-row button { margin-top: 10px; }

/* ——— খালি অবস্থা ও ফুটার ——— */
.empty { text-align: center; color: var(--muted); padding: 34px 12px; }
footer { text-align: center; color: #b08a93; font-size: .82rem; padding: 10px 16px 26px; }
footer .orn { color: var(--gold); margin: 0 0 6px; }
.ad-img { max-width: 100%; border-radius: 12px; display: block; margin: 8px 0; }
.story-title { margin: 0 0 2px; }

/* ——— ফিড-স্টাইল সারি (গল্পের তালিকা) ——— */
.row { display: flex; gap: 14px; align-items: flex-start; color: inherit; }
.row-cover {
  flex: none; width: 62px; height: 62px; border-radius: 16px;
  background: linear-gradient(135deg, #f9e8ec, #f3dde3);
  border: 1px solid var(--line);
  display: flex; align-items: center; justify-content: center;
  font-size: 1.5rem; font-weight: 700; color: var(--rose);
}
.row-body { flex: 1; min-width: 0; }
.row-title { display: block; font-size: 1.12rem; font-weight: 700; color: var(--rose); line-height: 1.5; }
.row-meta { display: block; font-size: .85rem; color: var(--muted); margin-top: 2px; }

/* ——— লেখার স্টুডিও (ডিসট্রাকশন-ফ্রি) ——— */
.card.studio { background: transparent; border: none; box-shadow: none; padding: 4px 2px; }
.card.studio input[name=title] {
  border: none; border-bottom: 1.5px solid #e6c3cb; border-radius: 0;
  background: transparent; padding: 8px 2px;
  font-size: 1.35rem; font-weight: 700; color: var(--rose);
}
.card.studio input[name=title]:focus { box-shadow: none; border-bottom-color: var(--rose); }
.card.studio textarea {
  border: none; background: transparent; padding: 8px 2px;
  font-size: 1.08rem; line-height: 2; min-height: 320px;
}
.card.studio textarea:focus { box-shadow: none; }

/* ——— টুলবার (খোঁজা + প্রাইমারি অ্যাকশন) ——— */
.toolbar { display: flex; gap: 10px; align-items: center; margin: 16px 0 4px; }
.toolbar input[type=search] {
  flex: 1; min-width: 0; padding: 11px 16px; border: 1.5px solid #e6c3cb;
  border-radius: 999px; font-family: 'Noto Serif Bengali', serif; font-size: 1rem;
  background: #fff; color: var(--ink);
}
.toolbar input[type=search]:focus { outline: none; border-color: var(--rose); box-shadow: 0 0 0 3px rgba(142, 42, 70, .12); }
.toolbar .btn { margin-top: 0; flex: none; white-space: nowrap; }

/* ——— টোস্ট ফিডব্যাক ——— */
.toasts {
  position: fixed; top: 14px; left: 50%; transform: translateX(-50%); z-index: 60;
  display: flex; flex-direction: column; gap: 8px; align-items: center;
  width: max-content; max-width: calc(100vw - 32px); pointer-events: none;
}
.toast {
  background: var(--rose); color: #fff; border-radius: 999px; padding: 10px 20px;
  font-size: .95rem; box-shadow: 0 10px 24px rgba(142, 42, 70, .35);
  transition: opacity .4s ease, transform .4s ease;
  max-width: 100%; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;
}

/* ——— বিজ্ঞাপন: একটাই শান্ত কলাম — উপরে ফিডের মতো প্রিভিউ, নিচে ফর্ম ——— */
.composer { margin-top: 18px; }
.pv-label { display: flex; justify-content: flex-end; margin: 4px 2px 10px; }
.pv-state { font-size: .78rem; color: var(--rose); background: var(--blush-2); border: 1px solid var(--line); border-radius: 999px; padding: 2px 10px; white-space: nowrap; }
.pv-feedhead { display: flex; align-items: center; gap: 10px; padding: 0 4px 10px; }
.pv-avatar { width: 38px; height: 38px; border-radius: 50%; background: linear-gradient(135deg, var(--rose-soft), var(--rose)); color: #fff; display: flex; align-items: center; justify-content: center; font-weight: 700; font-size: 1.05rem; flex: none; }
.pv-feedhead .pv-who { line-height: 1.35; }
.pv-feedhead .pv-who b { color: var(--rose); font-size: .95rem; display: block; }
.pv-feedhead .pv-who span { font-size: .8rem; color: var(--muted); }
.pv-banner { display: block; background: #fff; border: 1px solid var(--line); border-radius: 18px; overflow: hidden; box-shadow: 0 6px 20px rgba(142, 42, 70, .08); }
.pv-media { position: relative; aspect-ratio: 16 / 9; overflow: hidden; background: linear-gradient(135deg, #b23a5e 0%, #8e2a46 55%, #5f1a30 100%); }
.pv-media img, .pv-media video { width: 100%; height: 100%; object-fit: cover; display: block; }
.pv-ph { position: absolute; inset: 0; display: flex; align-items: center; justify-content: center; }
.pv-ph svg { width: 64px; height: 64px; opacity: .9; }
.pv-body { padding: 12px 14px 14px; }
.pv-tag { font-size: .72rem; color: var(--muted); letter-spacing: 1px; }
.pv-title { font-size: 1.05rem; font-weight: 700; color: var(--rose-deep); margin: 2px 0; line-height: 1.5; }
.pv-text { font-size: .92rem; color: var(--ink); margin: 0 0 10px; }
.pv-text.ph, .pv-title.ph { color: var(--muted); font-style: italic; font-weight: 400; }
.pv-cta { display: inline-block; background: linear-gradient(135deg, var(--rose-soft), var(--rose)); color: #fff; border-radius: 999px; padding: 8px 20px; font-size: .92rem; font-weight: 700; }

/* ——— বিজ্ঞাপন ফর্ম: প্রশস্ত ফাঁকা জায়গা, একটাই স্পষ্ট ক্রম ——— */
.composer .card { padding: 26px 22px 28px; margin-top: 26px; }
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
.file-drop:hover, .file-drop.drag { border-color: var(--rose); background: #fdf6f3; box-shadow: 0 0 0 3px rgba(142, 42, 70, .08); }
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
#mediaRemove:hover { transform: none; box-shadow: none; }
.switch-row { display: flex; align-items: center; justify-content: space-between; gap: 12px; margin: 24px 0 4px; }
.switch-row .sw-text b { display: block; color: var(--rose); font-weight: 600; font-size: .95rem; }
.switch { position: relative; width: 52px; height: 30px; flex: none; margin: 0; }
.switch input[type=checkbox] { position: absolute; inset: 0; opacity: 0; width: 100%; height: 100%; margin: 0; cursor: pointer; }
.switch .knob { position: absolute; inset: 0; background: #e8cdd4; border-radius: 999px; transition: background .2s ease; }
.switch .knob::after { content: ""; position: absolute; top: 3px; left: 3px; width: 24px; height: 24px; background: #fff; border-radius: 50%; box-shadow: 0 1px 4px rgba(0,0,0,.2); transition: transform .2s ease; }
.switch input[type=checkbox]:checked + .knob { background: linear-gradient(135deg, var(--rose-soft), var(--rose)); }
.switch input[type=checkbox]:checked + .knob::after { transform: translateX(22px); }
.switch input[type=checkbox]:focus-visible + .knob { box-shadow: 0 0 0 3px rgba(142, 42, 70, .25); }
.composer form > button[type=submit] { width: 100%; margin-top: 24px; }
@media (max-width: 520px) {
  .composer .card { padding: 22px 16px 24px; }
}

@media (max-width: 640px) {
  .stats { grid-template-columns: 1fr 1fr; }
  main { padding: 8px 14px 30px; }
}
@media (max-width: 520px) {
  nav { gap: 2px; padding: 5px; bottom: 10px; }
  nav a { padding: 8px 10px; font-size: .85rem; gap: 4px; }
  nav a .lbl-long { display: none; }
  nav a .lbl-short { display: inline; }
  header h1 { font-size: 1.7rem; }
  .stat .num { font-size: 1.7rem; }
  form button[type=submit] { width: 100%; }
  .btn-row .btn, .btn-row button { flex: 1 1 auto; }
}
"""

def _icon(paths, size=15):
    return ('<svg viewBox="0 0 24 24" width="%d" height="%d" fill="none" stroke="currentColor" '
            'stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">%s</svg>'
            % (size, size, paths))


ICON_HOME = _icon('<path d="M3 9l9-7 9 7v11a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z"/><path d="M9 22V12h6v10"/>')
ICON_BOOK = _icon('<path d="M2 3h6a4 4 0 0 1 4 4v14a3 3 0 0 0-3-3H2z"/><path d="M22 3h-6a4 4 0 0 0-4 4v14a3 3 0 0 1 3-3h7z"/>')
ICON_PEN = _icon('<path d="M12 20h9"/><path d="M16.5 3.5a2.121 2.121 0 0 1 3 3L7 19l-4 1 1-4L16.5 3.5z"/>')
ICON_CHAT = _icon('<path d="M21 11.5a8.38 8.38 0 0 1-.9 3.8 8.5 8.5 0 0 1-7.6 4.7 8.38 8.38 0 0 1-3.8-.9L3 21l1.9-5.7a8.38 8.38 0 0 1-.9-3.8 8.5 8.5 0 0 1 4.7-7.6 8.38 8.38 0 0 1 3.8-.9h.5a8.48 8.48 0 0 1 8 8v.5z"/>')
ICON_TAG = _icon('<path d="M20.59 13.41l-7.17 7.17a2 2 0 0 1-2.83 0L2 12V2h10l8.59 8.59a2 2 0 0 1 0 2.82z"/><circle cx="7" cy="7" r="1.4"/>')
ICON_FILE = _icon('<path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z"/><path d="M14 2v6h6"/><path d="M9 13h6"/><path d="M9 17h6"/>', 20)
ICON_HEART = _icon('<path d="M20.84 4.61a5.5 5.5 0 0 0-7.78 0L12 5.67l-1.06-1.06a5.5 5.5 0 0 0-7.78 7.78l1.06 1.06L12 21.23l7.78-7.78 1.06-1.06a5.5 5.5 0 0 0 0-7.78z"/>', 20)
ICON_IMG = _icon('<rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><path d="M21 15l-5-5L5 21"/>', 20)
# মেগাফোন — গেটওয়ের ব্যানার ফলব্যাকের মতোই; ছবি না থাকলে প্রিভিউতে এটাই দেখায়।
MEGAPHONE = ('<svg viewBox="0 0 24 24" fill="none" stroke="#fff" stroke-width="1.6" '
             'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
             '<path d="M3 11v3a1 1 0 0 0 1 1h2l4 4V6L6 10H4a1 1 0 0 0-1 1z" fill="#fff" stroke="none"/>'
             '<path d="M14 9a4 4 0 0 1 0 6"/><path d="M17 6.5a8 8 0 0 1 0 11"/></svg>')

NAV = [
    ("/", "হোম", "হোম", ICON_HOME),
    ("/stories", "গল্পের তালিকা", "গল্প", ICON_BOOK),
    ("/write", "লেখার স্টুডিও", "লেখা", ICON_PEN),
    ("/comments", "কমেন্ট", "কমেন্ট", ICON_CHAT),
    ("/ads", "বিজ্ঞাপন", "বিজ্ঞাপন", ICON_TAG),
]


AVATAR_COLORS = ["#8e2a46", "#c49a3c", "#a8435f", "#7a5c8a", "#b0703c", "#5f7a54", "#4a6b8a"]


def avatar(name):
    name = (name or "পাঠক").strip() or "পাঠক"
    color = AVATAR_COLORS[sum(name.encode("utf-8")) % len(AVATAR_COLORS)]
    return (f'<span class="avatar" style="background:{color}">'
            f'{escape(name[:1])}</span>')


def page(title, active, body):
    nav = "".join(
        f'<a href="{href}" class="{"active" if href == active else ""}">{icon}'
        f'<span class="lbl-long">{label}</span><span class="lbl-short">{short}</span></a>'
        for href, label, short, icon in NAV
    )
    msgs = get_flashed_messages()
    toast_html = ""
    if msgs:
        inner = "".join('<div class="toast">' + escape(m) + "</div>" for m in msgs)
        toast_html = '<div class="toasts">' + inner + "</div><script>" + TOAST_JS + "</script>"
    return f"""<!DOCTYPE html>
<html lang="bn">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} — শব্দের শহর</title>
<link href="https://fonts.googleapis.com/css2?family=Noto+Serif+Bengali:wght@400;600;700&display=swap" rel="stylesheet">
<style>{CSS}</style>
</head>
<body>
{toast_html}
<header><h1>শব্দের শহর</h1></header>
<main>{body}</main>
<nav>{nav}</nav>
<footer>শব্দের শহর • ড্যাশবোর্ড</footer>
</body>
</html>"""


# টোস্ট ফিডব্যাক — কাজ শেষ হলে নরম বার্তা দেখিয়ে নিজে মিলিয়ে যায়।
TOAST_JS = """
setTimeout(function() {
  var ts = document.querySelectorAll('.toast');
  ts.forEach(function(t) { t.style.opacity = '0'; t.style.transform = 'translateY(-8px)'; });
  setTimeout(function() {
    ts.forEach(function(t) { t.remove(); });
  }, 400);
}, 2800);
"""

# গল্পের তালিকায় খোঁজা — টাইপ করলেই কার্ড ছাঁকা হয় (সার্ভারে যাওয়ার দরকার নেই)।
STORY_SEARCH_JS = """
function storySearchInit() {
  var input = document.getElementById('storySearch');
  if (!input) return;
  input.addEventListener('input', function() {
    var q = input.value.trim().toLowerCase();
    var cards = document.querySelectorAll('.card.link');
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

# বিজ্ঞাপন কম্পোজারের লাইভ প্রিভিউ — গেটওয়ের ব্যানারের হুবহু ছবি।
# শিরোনাম/লেখা/ছবি কিছু না দিলে হাউস স্লট ("মাত্র দশ টাকায় বিজ্ঞাপন দিন")
# দেখায়; কিছু লিখলেই সেটা পেইড বিজ্ঞাপনের প্রিভিউ হয়ে যায়।
ADS_PREVIEW_JS = """
var FB_PAGE_URL = 'https://www.facebook.com/61570767668269';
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
function pvShowMedia(src, isVideo) {
  var img = document.getElementById('pvImg');
  var vid = document.getElementById('pvVid');
  var ph = document.getElementById('pvPh');
  if (!img || !vid || !ph) return;
  if (src && isVideo) {
    vid.src = src; vid.style.display = 'block';
    img.style.display = 'none'; ph.style.display = 'none';
  } else if (src) {
    img.src = src; img.style.display = 'block';
    vid.style.display = 'none'; ph.style.display = 'none';
  } else {
    img.style.display = 'none'; vid.style.display = 'none'; ph.style.display = 'flex';
  }
}
function pvUpdate() {
  var t = document.getElementById('adTitle');
  var x = document.getElementById('adText');
  var u = document.getElementById('adImgUrl');
  var l = document.getElementById('adLink');
  var title = t ? t.value.trim() : '';
  var text = x ? x.value.trim() : '';
  var url = u ? u.value.trim() : '';
  var link = l ? l.value.trim() : '';
  pvSetCount('titleCount', t ? t.value.length : 0, 60);
  pvSetCount('textCount', x ? x.value.length : 0, 90);
  var card = document.getElementById('pvCard');
  var cta = document.getElementById('pvCta');
  var state = document.getElementById('pvState');
  var house = !title && !window._pvFileSrc && !url;
  if (house) {
    pvSetText('pvTitle', 'মাত্র দশ টাকায় বিজ্ঞাপন দিন', '', false);
    pvSetText('pvText', 'ফেসবুক পেজে মেসেজ করে বিজ্ঞাপন বুক করুন', '', false);
    if (cta) cta.textContent = 'যোগাযোগ করুন';
    if (card) card.href = FB_PAGE_URL;
    if (state) state.textContent = 'হাউস বিজ্ঞাপন';
    pvShowMedia('', false);
  } else {
    pvSetText('pvTitle', title, 'শিরোনাম লিখুন', !title);
    pvSetText('pvText', text, 'এক লাইনে বিজ্ঞাপনের কথা লিখুন', !text);
    if (cta) cta.textContent = 'বিস্তারিত দেখুন';
    if (card) card.href = link || '#';
    if (state) state.textContent = 'পেইড বিজ্ঞাপন';
    if (!window._pvFileSrc) pvShowMedia(url, false);
  }
}
function pvPickFile(f) {
  var picked = document.getElementById('mediaPicked');
  var thumb = document.getElementById('mediaThumb');
  var kind = document.getElementById('mediaKind');
  var nameEl = document.getElementById('mediaName');
  if (!f) {
    window._pvFileSrc = '';
    if (picked) picked.style.display = 'none';
    pvUpdate();
    return;
  }
  if (nameEl) nameEl.textContent = f.name;
  if (picked) picked.style.display = 'flex';
  var isVideo = f.type.indexOf('video') === 0;
  if (thumb) thumb.style.display = isVideo ? 'none' : 'block';
  if (kind) kind.style.display = isVideo ? 'flex' : 'none';
  var r = new FileReader();
  r.onload = function(ev) {
    window._pvFileSrc = ev.target.result;
    if (!isVideo && thumb) thumb.src = ev.target.result;
    pvShowMedia(ev.target.result, isVideo);
    pvUpdate();
  };
  r.readAsDataURL(f);
}
function pvInit() {
  var ids = ['adTitle', 'adText', 'adImgUrl', 'adLink'];
  ids.forEach(function(id) {
    var el = document.getElementById(id);
    if (el) el.addEventListener('input', pvUpdate);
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
  pvUpdate();
}
document.addEventListener('DOMContentLoaded', pvInit);
"""


# CORS — গেটওয়ে (অন্য অরিজিন) যাতে /api/ads ও /health পড়তে পারে।
@app.after_request
def add_cors_headers(response):
    response.headers["Access-Control-Allow-Origin"] = "*"
    response.headers["Access-Control-Allow-Headers"] = "Content-Type"
    response.headers["Access-Control-Allow-Methods"] = "GET, OPTIONS"
    return response


@app.before_request
def handle_preflight():
    if request.method == "OPTIONS":
        return ("", 204)


# ---------------------------------------------------------------------------
# রুট
# ---------------------------------------------------------------------------
@app.route("/health")
def health():
    return jsonify({"status": "ok"})


@app.route("/uploads/<path:filename>")
def uploaded_file(filename):
    """সার্ভারে আপলোড করা বিজ্ঞাপনের ছবি/ভিডিও পরিবেশন করে।"""
    return send_from_directory(UPLOAD_DIR, filename)


@app.route("/")
def home():
    data = load_data()
    stories = data["stories"]
    chapters = sum(len(s.get("chapters", [])) for s in stories)
    likes = sum(s.get("likes", 0) for s in stories)
    comments = sum(len(s.get("comments", [])) for s in stories)
    recent = sorted(stories, key=lambda s: s.get("created", ""), reverse=True)[:3]
    cards = ""
    for s in recent:
        cards += (
            f'<div class="card link"><a class="row" href="/story/{s["id"]}">'
            f'<span class="row-cover">{escape((s.get("genre", "") or "গ")[:1])}</span>'
            f'<span class="row-body">'
            f'<span class="row-title">{escape(s["title"])}</span>'
            f'<span class="row-meta">{escape(s.get("author", ""))} • {escape(s.get("genre", ""))}</span>'
            f'<span class="row-meta">{len(s.get("chapters", []))} পর্ব • ♥ {s.get("likes", 0)} লাইক • '
            f'{len(s.get("comments", []))} কমেন্ট</span>'
            f'</span></a></div>'
        )
    if not cards:
        cards = '<p class="empty">এখনো কোনো গল্প লেখা হয়নি। লেখার স্টুডিও থেকে প্রথম গল্পটি লিখুন।</p>'
    body = f"""
<h2>এক নজরে</h2>
<div class="stats">
  <div class="stat"><div class="ic">{ICON_BOOK}</div><div class="num">{len(stories)}</div><div class="lbl">গল্প</div></div>
  <div class="stat"><div class="ic">{ICON_FILE}</div><div class="num">{chapters}</div><div class="lbl">পর্ব</div></div>
  <div class="stat"><div class="ic">{ICON_HEART}</div><div class="num">{likes}</div><div class="lbl">লাইক</div></div>
  <div class="stat"><div class="ic">{ICON_CHAT}</div><div class="num">{comments}</div><div class="lbl">কমেন্ট</div></div>
</div>
<h2>সাম্প্রতিক গল্প</h2>
{cards}
<p><a class="btn" href="/write">{ICON_PEN} নতুন গল্প লিখুন</a></p>
"""
    return page("হোম", "/", body)


@app.route("/stories")
def story_list():
    data = load_data()
    stories = sorted(data["stories"], key=lambda s: s.get("created", ""), reverse=True)
    if not stories:
        body = ('<h2>গল্পের তালিকা</h2>'
                '<div class="toolbar"><input type="search" id="storySearch" placeholder="গল্প খুঁজুন…" aria-label="গল্প খুঁজুন">'
                '<a class="btn" href="/write">＋ নতুন গল্প</a></div>'
                '<p class="empty">এখনো কোনো গল্প নেই।</p>')
    else:
        items = ""
        for s in stories:
            items += (
                f'<div class="card link"><a class="row" href="/story/{s["id"]}">'
                f'<span class="row-cover">{escape((s.get("genre", "") or "গ")[:1])}</span>'
                f'<span class="row-body">'
                f'<span class="row-title">{escape(s["title"])}</span>'
                f'<span class="row-meta">{escape(s.get("author", ""))} • {escape(s.get("genre", ""))} • '
                f'{escape(s.get("created", ""))}</span>'
                f'<span class="row-meta">{len(s.get("chapters", []))} পর্ব • ♥ {s.get("likes", 0)} লাইক • '
                f'{len(s.get("comments", []))} কমেন্ট</span>'
                f'</span></a></div>'
            )
        body = (f"<h2>গল্পের তালিকা ({len(stories)}টি)</h2>"
                f'<div class="toolbar"><input type="search" id="storySearch" placeholder="গল্প খুঁজুন…" aria-label="গল্প খুঁজুন">'
                f'<a class="btn" href="/write">＋ নতুন গল্প</a></div>{items}'
                f'<p class="empty" id="searchEmpty" style="display:none">খুঁজে পাওয়া যায়নি।</p>'
                f'<script>{STORY_SEARCH_JS}</script>')
    return page("গল্পের তালিকা", "/stories", body)


@app.route("/story/<int:story_id>")
def story_detail(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        return page("গল্প পাওয়া যায়নি", "/stories",
                    '<p class="empty">এই গল্পটি খুঁজে পাওয়া যায়নি।</p>'), 404
    chapters_html = ""
    for ch in s.get("chapters", []):
        chapters_html += (
            f'<div class="card"><h3>{escape(ch["title"])}</h3>'
            f'<div class="chapter">{escape(ch["text"])}</div>'
            f'<p class="meta">{escape(ch.get("created", ""))}</p></div>'
        )
    if not chapters_html:
        chapters_html = '<p class="empty">এখনো কোনো পর্ব যোগ হয়নি।</p>'
    comments_html = ""
    for c in s.get("comments", []):
        comments_html += (
            f'<div class="card"><div class="comment">{avatar(c.get("name", "পাঠক"))}'
            f'<div class="cbody"><b>{escape(c.get("name", "পাঠক"))}</b> '
            f'<span class="meta">{escape(c.get("created", ""))}</span>'
            f'<p>{escape(c["text"])}</p></div></div></div>'
        )
    if not comments_html:
        comments_html = '<p class="empty">এখনো কোনো কমেন্ট নেই।</p>'
    body = f"""
<h2>{escape(s["title"])}</h2>
<p><span class="badge">{escape(s.get("genre", ""))}</span>
<span class="meta">{escape(s.get("author", ""))} • {escape(s.get("created", ""))}</span></p>
<div class="btn-row">
<form method="post" action="/story/{s["id"]}/like" style="display:inline">
  <button type="submit">♥ লাইক ({s.get("likes", 0)})</button>
</form>
<a class="btn light" href="/story/{s["id"]}/chapter">＋ নতুন পর্ব যোগ করুন</a>
</div>
<h2>পর্বসমূহ</h2>
{chapters_html}
<h2>কমেন্ট ({len(s.get("comments", []))})</h2>
{comments_html}
<div class="card">
  <h3>কমেন্ট লিখুন</h3>
  <form method="post" action="/story/{s["id"]}/comment">
    <label>নাম</label>
    <input type="text" name="name" placeholder="আপনার নাম" required>
    <label>কমেন্ট</label>
    <textarea name="text" rows="3" style="min-height:90px" placeholder="কেমন লাগলো জানান…" required></textarea>
    <button type="submit">কমেন্ট পাঠান</button>
  </form>
</div>
"""
    return page(s["title"], "/stories", body)


@app.route("/story/<int:story_id>/like", methods=["POST"])
def like_story(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if s:
        s["likes"] = s.get("likes", 0) + 1
        save_data(data)
        flash("লাইক যোগ হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/story/<int:story_id>/comment", methods=["POST"])
def add_comment(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if s:
        name = (request.form.get("name") or "পাঠক").strip()
        text = (request.form.get("text") or "").strip()
        if text:
            s.setdefault("comments", []).append(
                {"name": name, "text": text, "created": now_str()})
            save_data(data)
            flash("কমেন্ট পাঠানো হয়েছে")
    return redirect(url_for("story_detail", story_id=story_id))


@app.route("/write", methods=["GET", "POST"])
def write():
    if request.method == "POST":
        data = load_data()
        title = (request.form.get("title") or "").strip()
        author = (request.form.get("author") or "").strip()
        genre = (request.form.get("genre") or "").strip()
        if title:
            story = {
                "id": data["next_id"],
                "title": title,
                "author": author,
                "genre": genre,
                "created": now_str(),
                "likes": 0,
                "chapters": [],
                "comments": [],
            }
            data["stories"].append(story)
            data["next_id"] += 1
            save_data(data)
            flash("গল্প তৈরি হয়েছে")
            return redirect(url_for("story_detail", story_id=story["id"]))
    body = """
<h2>লেখার স্টুডিও</h2>
<p class="lead">নতুন গল্প তৈরি করুন। গল্প তৈরি হলে তার পাতা থেকে পর্ব যোগ করতে পারবেন।</p>
<div class="card studio">
  <form method="post">
    <label>গল্পের নাম</label>
    <input type="text" name="title" placeholder="গল্পের নাম লিখুন…" required>
    <label>লেখক</label>
    <input type="text" name="author" placeholder="লেখকের নাম">
    <label>ধরন</label>
    <select name="genre">
      <option>রোমান্টিক</option>
      <option>রোমাঞ্চ</option>
      <option>থ্রিলার</option>
      <option>সামাজিক</option>
      <option>হাস্যরস</option>
      <option>অন্যান্য</option>
    </select>
    <button type="submit">গল্প তৈরি করুন</button>
  </form>
</div>
"""
    return page("লেখার স্টুডিও", "/write", body)


@app.route("/story/<int:story_id>/chapter", methods=["GET", "POST"])
def add_chapter(story_id):
    data = load_data()
    s = get_story(data, story_id)
    if not s:
        return page("গল্প পাওয়া যায়নি", "/stories",
                    '<p class="empty">এই গল্পটি খুঁজে পাওয়া যায়নি।</p>'), 404
    if request.method == "POST":
        title = (request.form.get("title") or "").strip()
        text = (request.form.get("text") or "").strip()
        if title and text:
            s.setdefault("chapters", []).append({
                "id": len(s["chapters"]) + 1,
                "title": title,
                "text": text,
                "created": now_str(),
            })
            save_data(data)
            flash("পর্ব যোগ হয়েছে")
            return redirect(url_for("story_detail", story_id=story_id))
    body = f"""
<h2>নতুন পর্ব — {escape(s["title"])}</h2>
<div class="card studio">
  <form method="post">
    <label>পর্বের নাম</label>
    <input type="text" name="title" placeholder="পর্বের নাম লিখুন…" required>
    <label>পর্বের লেখা</label>
    <textarea name="text" placeholder="এখানে গল্পের পর্বটি লিখুন…" required></textarea>
    <button type="submit">পর্ব যোগ করুন</button>
  </form>
</div>
<p><a href="/story/{s["id"]}">← গল্পে ফিরে যান</a></p>
"""
    return page("নতুন পর্ব", "/stories", body)


@app.route("/comments")
def all_comments():
    data = load_data()
    items = []
    for s in data["stories"]:
        for c in s.get("comments", []):
            items.append((s, c))
    items.sort(key=lambda sc: sc[1].get("created", ""), reverse=True)
    if not items:
        body = '<h2>কমেন্ট</h2><p class="empty">এখনো কোনো কমেন্ট আসেনি।</p>'
    else:
        rows = ""
        for s, c in items:
            rows += (
                f'<div class="card"><div class="comment">{avatar(c.get("name", "পাঠক"))}'
                f'<div class="cbody"><b>{escape(c.get("name", "পাঠক"))}</b> '
                f'→ <a href="/story/{s["id"]}">{escape(s["title"])}</a> '
                f'<span class="meta">{escape(c.get("created", ""))}</span>'
                f'<p>{escape(c["text"])}</p></div></div></div>'
            )
        body = f"<h2>সব কমেন্ট ({len(items)}টি)</h2>{rows}"
    return page("কমেন্ট", "/comments", body)


@app.route("/ads", methods=["GET", "POST"])
def ads_page():
    data = load_data()
    if request.method == "POST":
        title = (request.form.get("title") or "").strip()
        text = (request.form.get("text") or "").strip()
        image_url = (request.form.get("image_url") or "").strip()
        link = (request.form.get("link") or "").strip()
        active = request.form.get("active") == "on"
        if title:
            ad_id = data.get("next_ad_id", 1)
            up_img, up_vid = save_media(request.files.get("media"), ad_id)
            if up_img:
                image_url = up_img
            data.setdefault("ads", []).append({
                "id": ad_id,
                "title": title,
                "text": text,
                "image_url": image_url,
                "video_url": up_vid or "",
                "link": link,
                "active": active,
                "created": now_str(),
            })
            data["next_ad_id"] = ad_id + 1
            save_data(data)
            flash("বিজ্ঞাপন যোগ হয়েছে")
            return redirect(url_for("ads_page"))
    ads = sorted(data.get("ads", []), key=lambda a: a.get("created", ""), reverse=True)
    if not ads:
        rows = '<p class="empty">এখনো কিছু যোগ হয়নি।</p>'
    else:
        rows = ""
        for a in ads:
            status = ('<span class="pill-on">চালু</span>' if a.get("active")
                      else '<span class="pill-off">বন্ধ</span>')
            media = ""
            if a.get("video_url"):
                media = (f'<video src="{escape(a["video_url"])}" controls preload="metadata" '
                         f'class="ad-img"></video>')
            elif a.get("image_url"):
                media = f'<img src="{escape(a["image_url"])}" alt="" class="ad-img">'
            link_html = (f'<p><span class="meta">লিংক:</span> '
                         f'<a href="{escape(a.get("link", ""))}" target="_blank" '
                         f'rel="noopener">{escape(a.get("link", ""))}</a></p>'
                         if a.get("link") else "")
            rows += f"""<div class="card">
<h3 class="story-title">{escape(a["title"])}</h3>
<p>{status} <span class="meta">• {escape(a.get("created", ""))}</span></p>
{media}
<p>{escape(a.get("text", ""))}</p>
{link_html}
<div class="btn-row">
<form method="post" action="/ads/{a["id"]}/toggle" style="display:inline">
  <button type="submit">{"বন্ধ করুন" if a.get("active") else "চালু করুন"}</button>
</form>
<form method="post" action="/ads/{a["id"]}/delete" style="display:inline"
      onsubmit="return confirm('এই বিজ্ঞাপনটি মুছে ফেলবেন?')">
  <button type="submit" class="btn danger">মুছুন</button>
</form>
</div>
</div>"""
    body = f"""
<div class="composer">
  <p class="pv-label"><span class="pv-state" id="pvState">হাউস বিজ্ঞাপন</span></p>
  <div class="pv-feedhead">
    <div class="pv-avatar">শ</div>
    <div class="pv-who"><b>শব্দের শহর</b><span>এখনই</span></div>
  </div>
  <a class="pv-banner" id="pvCard" href="https://www.facebook.com/61570767668269" target="_blank" rel="noopener">
    <div class="pv-media">
      <img id="pvImg" alt="" style="display:none">
      <video id="pvVid" muted loop playsinline style="display:none"></video>
      <div class="pv-ph" id="pvPh">{MEGAPHONE}</div>
    </div>
    <div class="pv-body">
      <span class="pv-tag">বিজ্ঞাপন</span>
      <div class="pv-title" id="pvTitle">মাত্র দশ টাকায় বিজ্ঞাপন দিন</div>
      <div class="pv-text" id="pvText">ফেসবুক পেজে মেসেজ করে বিজ্ঞাপন বুক করুন</div>
      <span class="pv-cta" id="pvCta">যোগাযোগ করুন</span>
    </div>
  </a>
<div class="card">
  <form method="post" enctype="multipart/form-data">
    <div class="field">
      <label class="file-drop" for="adMedia" id="fileDrop">
        <div class="fd-ic">{ICON_IMG}</div>
        <div class="fd-t">ছবি বা ভিডিও যোগ করুন</div>
        <div class="fd-s">সর্বোচ্চ ১৬ MB</div>
        <input type="file" id="adMedia" name="media" accept="image/*,video/*">
      </label>
      <div class="file-picked" id="mediaPicked" style="display:none">
        <img id="mediaThumb" alt="" style="display:none">
        <span class="file-kind" id="mediaKind" style="display:none">ভিডিও</span>
        <span id="mediaName"></span>
        <button type="button" id="mediaRemove">সরান</button>
      </div>
    </div>
    <div class="field">
      <label for="adImgUrl">ছবির লিংক</label>
      <input type="text" id="adImgUrl" name="image_url" placeholder="https://res.cloudinary.com/…">
    </div>
    <div class="field">
      <label for="adTitle">শিরোনাম <span class="char-count" id="titleCount"></span></label>
      <input type="text" id="adTitle" name="title" placeholder="যেমন: মাত্র দশ টাকায় বিজ্ঞাপন দিন" required>
    </div>
    <div class="field">
      <label for="adText">ছোট লেখা <span class="char-count" id="textCount"></span></label>
      <input type="text" id="adText" name="text">
    </div>
    <div class="field">
      <label for="adLink">লিংক</label>
      <input type="text" id="adLink" name="link" placeholder="https://…">
    </div>
    <div class="switch-row">
      <div class="sw-text"><b>চালু</b></div>
      <label class="switch" for="adActive"><input type="checkbox" id="adActive" name="active" checked><span class="knob"></span></label>
    </div>
    <button type="submit">যোগ করুন</button>
  </form>
</div>
</div>
<script>{ADS_PREVIEW_JS}</script>
{rows}
"""
    return page("বিজ্ঞাপন", "/ads", body)


@app.route("/ads/<int:ad_id>/toggle", methods=["POST"])
def toggle_ad(ad_id):
    data = load_data()
    for a in data.get("ads", []):
        if a["id"] == ad_id:
            a["active"] = not a.get("active", False)
            flash("বিজ্ঞাপন চালু হয়েছে" if a["active"] else "বিজ্ঞাপন বন্ধ হয়েছে")
            save_data(data)
            break
    return redirect(url_for("ads_page"))


@app.route("/ads/<int:ad_id>/delete", methods=["POST"])
def delete_ad(ad_id):
    data = load_data()
    data["ads"] = [a for a in data.get("ads", []) if a["id"] != ad_id]
    save_data(data)
    flash("বিজ্ঞাপন মোছা হয়েছে")
    return redirect(url_for("ads_page"))


@app.route("/api/ads")
def api_ads():
    """সক্রিয় বিজ্ঞাপনগুলো — গল্পের সাইট (গেটওয়ে) এখান থেকে নিয়ে ফিডে দেখায়।"""
    data = load_data()
    active = [
        {
            "title": a["title"],
            "text": a.get("text", ""),
            "image_url": a.get("image_url", ""),
            "video_url": a.get("video_url", ""),
            "link": a.get("link", ""),
        }
        for a in data.get("ads", [])
        if a.get("active")
    ]
    return jsonify({"ads": active})


# ---------------------------------------------------------------------------
if __name__ == "__main__":
    port = int(os.environ.get("PORT", "10000"))
    app.run(host="0.0.0.0", port=port)
