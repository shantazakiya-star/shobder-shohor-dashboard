# -*- coding: utf-8 -*-
"""
শব্দের শহর — অ্যাডমিন ড্যাশবোর্ড (City of Words — Admin Dashboard)

এক ফাইলের Flask অ্যাপ। গল্প লেখা, পর্ব যোগ করা, গল্পের তালিকা, কমেন্ট ও
লাইক-পরিসংখ্যান দেখা যায়। ডেটা পাশের stories.json ফাইলে থাকে — কোনো
আলাদা ডেটাবেস নেই।

চালানো:  python main.py
Render:  Build: pip install -r requirements.txt | Start: python main.py
"""
import json
import os
from datetime import datetime

from flask import Flask, jsonify, redirect, request, url_for
from markupsafe import escape

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_FILE = os.path.join(BASE_DIR, "stories.json")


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
body {
  margin: 0; background: #fdf6f3; color: #4a2c35;
  font-family: 'Noto Serif Bengali', serif; line-height: 1.8;
}
a { color: #8e2a46; text-decoration: none; }
header {
  background: #8e2a46; color: #fdf6f3; padding: 18px 16px 14px;
  text-align: center; border-bottom: 3px solid #c49a3c;
}
header h1 { margin: 0; font-size: 1.6rem; letter-spacing: .5px; }
header p { margin: 2px 0 0; font-size: .9rem; opacity: .85; }
nav {
  display: flex; justify-content: center; flex-wrap: wrap; gap: 8px;
  padding: 12px 10px; background: #f9e8ec; border-bottom: 1px solid #e8c8cf;
}
nav a {
  background: #fff; border: 1px solid #e0b8c2; border-radius: 999px;
  padding: 6px 16px; font-size: .95rem;
}
nav a.active { background: #8e2a46; color: #fff; border-color: #8e2a46; }
main { max-width: 760px; margin: 0 auto; padding: 18px 16px 60px; }
h2 { color: #8e2a46; border-bottom: 1px solid #e8c8cf; padding-bottom: 6px; }
h3 { color: #8e2a46; margin-bottom: 4px; }
.card {
  background: #fff; border: 1px solid #f0d4da; border-radius: 14px;
  padding: 16px 18px; margin: 14px 0; box-shadow: 0 2px 8px rgba(142,42,70,.06);
}
.stats { display: grid; grid-template-columns: 1fr 1fr; gap: 12px; }
.stat {
  background: #fff; border: 1px solid #f0d4da; border-radius: 14px;
  padding: 16px; text-align: center;
}
.stat .num { font-size: 2rem; color: #8e2a46; line-height: 1.2; }
.stat .lbl { font-size: .9rem; color: #7a4a58; }
.meta { font-size: .85rem; color: #8a6a72; }
.chapter { white-space: pre-wrap; background: #fdf6f3; border-radius: 10px;
  padding: 14px; margin: 10px 0; }
label { display: block; margin: 12px 0 4px; font-weight: bold; color: #8e2a46; }
input[type=text], select, textarea {
  width: 100%; padding: 10px 12px; border: 1px solid #e0b8c2; border-radius: 10px;
  font-family: 'Noto Serif Bengali', serif; font-size: 1rem; background: #fff;
}
textarea { min-height: 180px; line-height: 1.9; resize: vertical; }
button, .btn {
  display: inline-block; background: #8e2a46; color: #fff; border: none;
  border-radius: 999px; padding: 10px 22px; font-family: 'Noto Serif Bengali', serif;
  font-size: 1rem; cursor: pointer; margin-top: 14px;
}
.btn.gold { background: #c49a3c; }
.btn.light { background: #fff; color: #8e2a46; border: 1px solid #e0b8c2; }
.empty { text-align: center; color: #8a6a72; padding: 30px 10px; }
footer { text-align: center; color: #a5838c; font-size: .85rem; padding: 20px; }
@media (max-width: 520px) {
  header h1 { font-size: 1.35rem; }
  .stats { grid-template-columns: 1fr 1fr; }
}
"""

NAV = [
    ("/", "হোম"),
    ("/stories", "গল্পের তালিকা"),
    ("/write", "লেখার স্টুডিও"),
    ("/comments", "কমেন্ট"),
    ("/ads", "বিজ্ঞাপন"),
]


def page(title, active, body):
    nav = "".join(
        f'<a href="{href}" class="{"active" if href == active else ""}">{label}</a>'
        for href, label in NAV
    )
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
<header><h1>শব্দের শহর</h1><p>অ্যাডমিন ড্যাশবোর্ড — City of Words</p></header>
<nav>{nav}</nav>
<main>{body}</main>
<footer>শব্দের শহর • ড্যাশবোর্ড</footer>
</body>
</html>"""


# ---------------------------------------------------------------------------
# রুট
# ---------------------------------------------------------------------------
@app.route("/health")
def health():
    return jsonify({"status": "ok"})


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
            f'<div class="card"><h3><a href="/story/{s["id"]}">{escape(s["title"])}</a></h3>'
            f'<p class="meta">{escape(s.get("author", ""))} • {escape(s.get("genre", ""))} • '
            f'{len(s.get("chapters", []))} পর্ব • ♥ {s.get("likes", 0)} • '
            f'💬 {len(s.get("comments", []))}</p></div>'
        )
    if not cards:
        cards = '<p class="empty">এখনো কোনো গল্প লেখা হয়নি। লেখার স্টুডিও থেকে প্রথম গল্পটি লিখুন।</p>'
    body = f"""
<h2>এক নজরে</h2>
<div class="stats">
  <div class="stat"><div class="num">{len(stories)}</div><div class="lbl">গল্প</div></div>
  <div class="stat"><div class="num">{chapters}</div><div class="lbl">পর্ব</div></div>
  <div class="stat"><div class="num">{likes}</div><div class="lbl">লাইক</div></div>
  <div class="stat"><div class="num">{comments}</div><div class="lbl">কমেন্ট</div></div>
</div>
<h2>সাম্প্রতিক গল্প</h2>
{cards}
<p><a class="btn" href="/write">✍ নতুন গল্প লিখুন</a></p>
"""
    return page("হোম", "/", body)


@app.route("/stories")
def story_list():
    data = load_data()
    stories = sorted(data["stories"], key=lambda s: s.get("created", ""), reverse=True)
    if not stories:
        body = '<h2>গল্পের তালিকা</h2><p class="empty">এখনো কোনো গল্প নেই।</p>'
    else:
        items = ""
        for s in stories:
            items += (
                f'<div class="card"><h3><a href="/story/{s["id"]}">{escape(s["title"])}</a></h3>'
                f'<p class="meta">{escape(s.get("author", ""))} • {escape(s.get("genre", ""))} • '
                f'{escape(s.get("created", ""))}</p>'
                f'<p>{len(s.get("chapters", []))} পর্ব • ♥ {s.get("likes", 0)} লাইক • '
                f'💬 {len(s.get("comments", []))} কমেন্ট</p></div>'
            )
        body = f"<h2>গল্পের তালিকা ({len(stories)}টি)</h2>{items}"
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
            f'<div class="card"><b>{escape(c.get("name", "পাঠক"))}</b> '
            f'<span class="meta">{escape(c.get("created", ""))}</span>'
            f'<p>{escape(c["text"])}</p></div>'
        )
    if not comments_html:
        comments_html = '<p class="empty">এখনো কোনো কমেন্ট নেই।</p>'
    body = f"""
<h2>{escape(s["title"])}</h2>
<p class="meta">{escape(s.get("author", ""))} • {escape(s.get("genre", ""))} • {escape(s.get("created", ""))}</p>
<form method="post" action="/story/{s["id"]}/like" style="display:inline">
  <button type="submit">♥ লাইক ({s.get("likes", 0)})</button>
</form>
<a class="btn light" href="/story/{s["id"]}/chapter">＋ নতুন পর্ব যোগ করুন</a>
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
            return redirect(url_for("story_detail", story_id=story["id"]))
    body = """
<h2>লেখার স্টুডিও</h2>
<p>নতুন গল্প তৈরি করুন। গল্প তৈরি হলে তার পাতা থেকে পর্ব যোগ করতে পারবেন।</p>
<div class="card">
  <form method="post">
    <label>গল্পের নাম</label>
    <input type="text" name="title" placeholder="যেমন: রক্তজবা রাজনীতি" required>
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
            return redirect(url_for("story_detail", story_id=story_id))
    body = f"""
<h2>নতুন পর্ব — {escape(s["title"])}</h2>
<div class="card">
  <form method="post">
    <label>পর্বের নাম</label>
    <input type="text" name="title" placeholder="যেমন: পর্ব ১" required>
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
                f'<div class="card"><b>{escape(c.get("name", "পাঠক"))}</b> '
                f'→ <a href="/story/{s["id"]}">{escape(s["title"])}</a> '
                f'<span class="meta">{escape(c.get("created", ""))}</span>'
                f'<p>{escape(c["text"])}</p></div>'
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
            data.setdefault("ads", []).append({
                "id": data.get("next_ad_id", 1),
                "title": title,
                "text": text,
                "image_url": image_url,
                "link": link,
                "active": active,
                "created": now_str(),
            })
            data["next_ad_id"] = data.get("next_ad_id", 1) + 1
            save_data(data)
            return redirect(url_for("ads_page"))
    ads = sorted(data.get("ads", []), key=lambda a: a.get("created", ""), reverse=True)
    if not ads:
        rows = '<p class="empty">এখনো কোনো বিজ্ঞাপন যোগ হয়নি।</p>'
    else:
        rows = ""
        for a in ads:
            status = "✅ চালু" if a.get("active") else "⏸ বন্ধ"
            img = (f'<p><img src="{escape(a.get("image_url", ""))}" alt="" '
                   f'style="max-width:100%;border-radius:10px"></p>'
                   if a.get("image_url") else "")
            link_html = (f'<p><a href="{escape(a.get("link", ""))}" target="_blank" '
                         f'rel="noopener">🔗 {escape(a.get("link", ""))}</a></p>'
                         if a.get("link") else "")
            rows += f"""<div class="card">
<h3>{escape(a["title"])}</h3>
<p class="meta">{status} • {escape(a.get("created", ""))}</p>
{img}
<p>{escape(a.get("text", ""))}</p>
{link_html}
<form method="post" action="/ads/{a["id"]}/toggle" style="display:inline">
  <button type="submit" class="btn light">{"বন্ধ করুন" if a.get("active") else "চালু করুন"}</button>
</form>
<form method="post" action="/ads/{a["id"]}/delete" style="display:inline"
      onsubmit="return confirm('এই বিজ্ঞাপনটি মুছে ফেলবেন?')">
  <button type="submit" class="btn light">🗑 মুছুন</button>
</form>
</div>"""
    body = f"""
<h2>বিজ্ঞাপন</h2>
<p>নিজেদের বিজ্ঞাপন ব্যবস্থা — Google AdSense নয়। ছবি Cloudinary থেকে আসে।
চালু বিজ্ঞাপনগুলো <code>/api/ads</code> থেকে গল্পের সাইটে দেখানো হয়।</p>
<div class="card">
  <h3>নতুন বিজ্ঞাপন যোগ করুন</h3>
  <form method="post">
    <label>শিরোনাম</label>
    <input type="text" name="title" placeholder="যেমন: নতুন বইয়ের বিজ্ঞাপন" required>
    <label>ছোট লেখা</label>
    <input type="text" name="text" placeholder="বিজ্ঞাপনের ছোট বিবরণ">
    <label>ছবির লিংক (Cloudinary)</label>
    <input type="text" name="image_url" placeholder="https://res.cloudinary.com/…">
    <label>ক্লিক করলে যাবে (লিংক)</label>
    <input type="text" name="link" placeholder="https://…">
    <label><input type="checkbox" name="active" checked style="width:auto"> চালু রাখুন</label>
    <button type="submit">বিজ্ঞাপন যোগ করুন</button>
  </form>
</div>
<h2>সব বিজ্ঞাপন ({len(ads)}টি)</h2>
{rows}
"""
    return page("বিজ্ঞাপন", "/ads", body)


@app.route("/ads/<int:ad_id>/toggle", methods=["POST"])
def toggle_ad(ad_id):
    data = load_data()
    for a in data.get("ads", []):
        if a["id"] == ad_id:
            a["active"] = not a.get("active", False)
            save_data(data)
            break
    return redirect(url_for("ads_page"))


@app.route("/ads/<int:ad_id>/delete", methods=["POST"])
def delete_ad(ad_id):
    data = load_data()
    data["ads"] = [a for a in data.get("ads", []) if a["id"] != ad_id]
    save_data(data)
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
