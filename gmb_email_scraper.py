#!/usr/bin/env python3
"""
gmb_email_scraper.py

Find businesses by keyword + area using the Google Places API, then extract
publicly listed contact emails from each business's own website.

    python gmb_email_scraper.py --keyword "hotel" --area "Colombo, Sri Lanka"

Google Maps does not expose email addresses through any API field, so step 2
(visiting the business's own site) is where emails actually come from.

Politeness: honours robots.txt, sends a real User-Agent, rate limits itself,
and only reads pages a business publishes for the purpose of being contacted.
"""

from __future__ import annotations

import argparse
import csv
import html as htmllib
import os
import re
import sys
import threading
import time
import urllib.parse
import urllib.robotparser
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

try:
    import requests
except ImportError:
    sys.exit("Missing dependency. Run:  pip install requests")


# --------------------------------------------------------------------------
# Config
# --------------------------------------------------------------------------

PLACES_SEARCH_URL = "https://places.googleapis.com/v1/places:searchText"

FIELD_MASK = ",".join([
    "places.id",
    "places.displayName",
    "places.formattedAddress",
    "places.nationalPhoneNumber",
    "places.websiteUri",
    "places.rating",
    "nextPageToken",
])

USER_AGENT = (
    "Mozilla/5.0 (compatible; BusinessContactLookup/1.0; respects robots.txt)"
)

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9\-]+(?:\.[A-Za-z0-9\-]+)+")
HREF_RE = re.compile(r"""href\s*=\s*["']([^"'>]+)["']""", re.I)
TLD_RE = re.compile(r"^[A-Za-z]{2,24}$")

# Filenames and placeholder addresses that look like emails but aren't.
BAD_EXTS = (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".css", ".js",
            ".ico", ".bmp", ".tiff", ".mp4", ".woff", ".woff2", ".pdf")
BAD_DOMAINS = {"example.com", "example.org", "domain.com", "yourdomain.com",
               "email.com", "company.com", "yoursite.com", "site.com",
               "schema.org", "w3.org", "test.com"}
BAD_DOMAIN_PARTS = ("sentry", "wixpress", "cloudflare", "godaddy.net",
                    "jquery", "bootstrapcdn")
BAD_LOCAL_PARTS = {"email", "youremail", "your-email", "name", "user", "test",
                   "username", "someone", "example"}

# Aggregators / social pages: rarely yield a business email, often block bots.
SKIP_HOSTS = ("facebook.com", "instagram.com", "twitter.com", "x.com",
              "linkedin.com", "youtube.com", "tiktok.com", "booking.com",
              "agoda.com", "tripadvisor.", "expedia.", "airbnb.",
              "hotels.com", "trivago.", "makemytrip.")

# Words that suggest a page is likely to hold contact details.
CONTACT_HINTS = ("contact", "kontakt", "contacto", "about", "impressum",
                 "imprint", "get-in-touch", "reach-us", "support",
                 "reservation", "booking", "enquiry", "inquiry", "team",
                 "legal-notice")

# Mailbox prefixes worth ranking first.
PREFERRED_PREFIXES = ("info", "contact", "hello", "enquiries", "enquiry",
                      "reservations", "reservation", "booking", "bookings",
                      "sales", "office", "admin", "frontdesk", "reception")


@dataclass
class Business:
    name: str = ""
    address: str = ""
    phone: str = ""
    website: str = ""
    rating: str = ""
    emails: Dict[str, str] = field(default_factory=dict)  # email -> source URL
    note: str = ""


# --------------------------------------------------------------------------
# Step 1 — find businesses via Google Places API
# --------------------------------------------------------------------------

def find_places(api_key: str, keyword: str, area: str, limit: int,
                session: requests.Session) -> List[Business]:
    """Text search against the Places API. Returns up to `limit` businesses."""
    query = f"{keyword} in {area}"
    headers = {
        "Content-Type": "application/json",
        "X-Goog-Api-Key": api_key,
        "X-Goog-FieldMask": FIELD_MASK,
    }

    results: List[Business] = []
    page_token: Optional[str] = None

    while len(results) < limit:
        body: Dict[str, object] = {"textQuery": query, "pageSize": 20}
        if page_token:
            body["pageToken"] = page_token

        resp = session.post(PLACES_SEARCH_URL, headers=headers, json=body,
                            timeout=30)
        if resp.status_code != 200:
            raise RuntimeError(
                f"Places API returned {resp.status_code}: {resp.text[:400]}"
            )

        data = resp.json()
        for p in data.get("places", []):
            results.append(Business(
                name=(p.get("displayName") or {}).get("text", ""),
                address=p.get("formattedAddress", ""),
                phone=p.get("nationalPhoneNumber", ""),
                website=p.get("websiteUri", ""),
                rating=str(p.get("rating", "")),
            ))
            if len(results) >= limit:
                break

        page_token = data.get("nextPageToken")
        if not page_token:
            break
        time.sleep(2)  # token needs a moment to become valid

    return results


# --------------------------------------------------------------------------
# Step 2 — pull emails from each business website
# --------------------------------------------------------------------------

def deobfuscate(text: str) -> str:
    text = htmllib.unescape(text)
    text = re.sub(r"\s*[\[\(\{]\s*at\s*[\]\)\}]\s*", "@", text, flags=re.I)
    text = re.sub(r"\s*[\[\(\{]\s*dot\s*[\]\)\}]\s*", ".", text, flags=re.I)
    return text


def is_real_email(addr: str) -> bool:
    addr = addr.strip().strip(".").lower()
    if addr.count("@") != 1 or len(addr) > 100:
        return False
    local, _, domain = addr.partition("@")
    if not local or not domain or ".." in addr:
        return False
    if local in BAD_LOCAL_PARTS or domain in BAD_DOMAINS:
        return False
    if addr.endswith(BAD_EXTS):
        return False
    if any(part in domain for part in BAD_DOMAIN_PARTS):
        return False
    if not TLD_RE.match(domain.rsplit(".", 1)[-1]):
        return False
    # Long hex blobs are usually tracking IDs, not people.
    if len(local) > 24 and re.fullmatch(r"[0-9a-f]+", local):
        return False
    return True


def extract_emails(page_html: str) -> List[str]:
    text = deobfuscate(page_html)
    found = {m.group(0).lower().strip(".") for m in EMAIL_RE.finditer(text)}
    return sorted(e for e in found if is_real_email(e))


def contact_links(page_html: str, base_url: str, limit: int) -> List[str]:
    """Same-domain links that look like contact/about pages, best first."""
    base_host = urllib.parse.urlsplit(base_url).netloc.lower()
    scored: Dict[str, int] = {}

    for href in HREF_RE.findall(page_html):
        href = htmllib.unescape(href).strip()
        if href.lower().startswith(("mailto:", "tel:", "javascript:", "#")):
            continue
        absolute = urllib.parse.urljoin(base_url, href)
        parts = urllib.parse.urlsplit(absolute)
        if parts.scheme not in ("http", "https"):
            continue
        if parts.netloc.lower() != base_host:
            continue
        if parts.path.lower().endswith(BAD_EXTS):
            continue

        clean = urllib.parse.urlunsplit(
            (parts.scheme, parts.netloc, parts.path, "", "")
        )
        if clean.rstrip("/") == base_url.rstrip("/"):
            continue

        low = clean.lower()
        score = sum(3 for hint in CONTACT_HINTS if hint in low)
        if score:
            score -= low.count("/")  # prefer shallow pages
            scored[clean] = max(scored.get(clean, -99), score)

    return [u for u, _ in sorted(scored.items(), key=lambda kv: -kv[1])][:limit]


def robots_allows(url: str, session: requests.Session,
                  cache: Dict[str, urllib.robotparser.RobotFileParser],
                  lock: threading.Lock) -> bool:
    parts = urllib.parse.urlsplit(url)
    root = f"{parts.scheme}://{parts.netloc}"

    with lock:
        parser = cache.get(root)

    if parser is None:
        parser = urllib.robotparser.RobotFileParser()
        try:
            r = session.get(root + "/robots.txt", timeout=10)
            if r.status_code == 200 and len(r.text) < 500_000:
                parser.parse(r.text.splitlines())
            else:
                parser.parse([])          # no robots file -> allowed
        except requests.RequestException:
            parser.parse([])
        with lock:
            cache[root] = parser

    try:
        return parser.can_fetch(USER_AGENT, url)
    except Exception:
        return True


def fetch(url: str, session: requests.Session) -> Optional[str]:
    try:
        r = session.get(url, timeout=15, allow_redirects=True)
    except requests.RequestException:
        return None
    if r.status_code != 200:
        return None
    if "text" not in r.headers.get("content-type", "").lower():
        return None
    return r.text[:1_500_000]


def scrape_business(biz: Business, session: requests.Session,
                    robots_cache: Dict, lock: threading.Lock,
                    max_pages: int, delay: float) -> Business:
    if not biz.website:
        biz.note = "no website listed on Google"
        return biz

    host = urllib.parse.urlsplit(biz.website).netloc.lower()
    if any(s in host for s in SKIP_HOSTS):
        biz.note = "listing points to a social/aggregator page"
        return biz

    if not robots_allows(biz.website, session, robots_cache, lock):
        biz.note = "blocked by robots.txt"
        return biz

    home = fetch(biz.website, session)
    if home is None:
        biz.note = "site unreachable"
        return biz

    for email in extract_emails(home):
        biz.emails.setdefault(email, biz.website)

    for link in contact_links(home, biz.website, max_pages - 1):
        if len(biz.emails) >= 5:
            break
        time.sleep(delay)
        if not robots_allows(link, session, robots_cache, lock):
            continue
        page = fetch(link, session)
        if not page:
            continue
        for email in extract_emails(page):
            biz.emails.setdefault(email, link)

    if not biz.emails:
        biz.note = "no email published on site"
    return biz


def rank_emails(biz: Business) -> List[str]:
    site_host = urllib.parse.urlsplit(biz.website).netloc.lower()
    site_host = site_host[4:] if site_host.startswith("www.") else site_host

    def key(email: str) -> Tuple[int, int, str]:
        local, _, domain = email.partition("@")
        same_domain = 0 if domain in site_host or site_host in domain else 1
        preferred = 0 if local.split("+")[0] in PREFERRED_PREFIXES else 1
        return (same_domain, preferred, email)

    return sorted(biz.emails, key=key)


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Find businesses on Google Maps and collect their public "
                    "contact emails."
    )
    ap.add_argument("--keyword", required=True, help='e.g. "hotel"')
    ap.add_argument("--area", required=True, help='e.g. "Colombo, Sri Lanka"')
    ap.add_argument("--limit", type=int, default=60,
                    help="max businesses (Places caps text search near 60)")
    ap.add_argument("--out", default="leads.csv", help="output CSV path")
    ap.add_argument("--api-key", default=os.environ.get("GOOGLE_MAPS_API_KEY"),
                    help="or set GOOGLE_MAPS_API_KEY")
    ap.add_argument("--workers", type=int, default=5,
                    help="parallel sites (keep this low and polite)")
    ap.add_argument("--pages-per-site", type=int, default=4,
                    help="homepage + this many contact pages")
    ap.add_argument("--delay", type=float, default=1.0,
                    help="seconds between requests to the same site")
    ap.add_argument("--only-with-email", action="store_true",
                    help="drop rows where no email was found")
    args = ap.parse_args()

    if not args.api_key:
        return _fail("No API key. Pass --api-key or set GOOGLE_MAPS_API_KEY.\n"
                     "Get one at console.cloud.google.com -> enable "
                     '"Places API (New)".')

    session = requests.Session()
    session.headers.update({"User-Agent": USER_AGENT,
                            "Accept-Language": "en-US,en;q=0.9"})

    print(f"Searching Places for '{args.keyword}' in '{args.area}' ...",
          file=sys.stderr)
    try:
        businesses = find_places(args.api_key, args.keyword, args.area,
                                 args.limit, session)
    except Exception as exc:
        return _fail(str(exc))

    if not businesses:
        return _fail("No businesses returned. Try a broader keyword or area.")

    print(f"Found {len(businesses)} businesses. Checking websites ...",
          file=sys.stderr)

    robots_cache: Dict[str, urllib.robotparser.RobotFileParser] = {}
    lock = threading.Lock()
    done = 0

    with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
        futures = {
            pool.submit(scrape_business, b, session, robots_cache, lock,
                        args.pages_per_site, args.delay): b
            for b in businesses
        }
        for fut in as_completed(futures):
            done += 1
            biz = futures[fut]
            try:
                fut.result()
            except Exception as exc:
                biz.note = f"error: {exc}"
            flag = f"{len(biz.emails)} email(s)" if biz.emails else biz.note
            print(f"  [{done}/{len(businesses)}] {biz.name[:45]:<45} {flag}",
                  file=sys.stderr)

    rows = []
    for biz in businesses:
        ranked = rank_emails(biz)
        if args.only_with_email and not ranked:
            continue
        rows.append({
            "business": biz.name,
            "email": ranked[0] if ranked else "",
            "all_emails": "; ".join(ranked),
            "phone": biz.phone,
            "website": biz.website,
            "address": biz.address,
            "rating": biz.rating,
            "source_page": biz.emails.get(ranked[0], "") if ranked else "",
            "note": biz.note,
        })

    with open(args.out, "w", newline="", encoding="utf-8-sig") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0].keys()) if rows
                                else ["business", "email"])
        writer.writeheader()
        writer.writerows(rows)

    with_email = sum(1 for r in rows if r["email"])
    print(f"\nDone. {with_email}/{len(businesses)} had a findable email.",
          file=sys.stderr)
    print(f"Written to {args.out}", file=sys.stderr)
    return 0


def _fail(msg: str) -> int:
    print(f"Error: {msg}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
