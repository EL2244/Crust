"""Draws the page's figure from the cost model: python3 figure.py > FILE.svg"""
from math import atan2, degrees, log10

import costs as c

LEFT, RIGHT, TOP, BOTTOM = 48, 428, 44, 432
BLACK, GRAY, GRID = "#222222", "#666f7a", "#e3e6ea"
BLUE, ORANGE, GREEN, PURPLE = "#0072B2", "#C85200", "#007F5F", "#A0408F"
RATES = [1, 3, 10, 30, 100, 300, 1000, 3000, 10000, 50000]
CEILING = 60000


def x(rate):
    return LEFT + (RIGHT - LEFT) * log10(rate) / log10(50000)


def y(mb):
    return BOTTOM - (BOTTOM - TOP) * log10(mb) / log10(CEILING)


def text(px, py, words, color=GRAY, anchor="start", size=None, bold=True, turn=0):
    style = f' font-size="{size}"' * bool(size) + ' font-weight="600"' * bold
    print(f'<text fill="{color}"{style} text-anchor="{anchor}" '
          f'transform="translate({px:.1f},{py:.1f}) rotate({turn:.1f})">{words}</text>')


def curve(f, color, dashed=False, last=50000):
    points = [(r, f(r)) for r in RATES if r <= last]
    points = [(x(r), y(v)) for r, v in points if v < CEILING]
    dash = ' stroke-dasharray="5 3"' * dashed
    path = " ".join(f"{a:.1f},{b:.1f}" for a, b in points)
    print(f'<polyline fill="none" points="{path}" stroke="{color}"{dash} stroke-width="2"/>')
    return points


def label(points, i, words, color, up=7, shift=0.5, anchor="middle"):
    """Writes along the segment from point i to the next, above it or below."""
    (a, b), (p, q) = points[i], points[i + 1]
    text(a + shift * (p - a), b + shift * (q - b) - up, words, color, anchor,
         turn=degrees(atan2(q - b, p - a)))


print('<svg font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="12.5" '
      'style="min-width:0;max-width:600px" viewBox="0 0 440 474" '
      'xmlns="http://www.w3.org/2000/svg"><rect fill="#fff" height="474" width="440"/>')
text(4, 16, "What a light wallet reads in a day", BLACK, size=14)
text(4, 34, "MB per day, logarithmic", bold=False)
for mb in (1, 10, 100, 1000, 10000):
    print(f'<line stroke="{GRID}" x1="{LEFT}" x2="{RIGHT}" y1="{y(mb):.1f}" y2="{y(mb):.1f}"/>')
    text(LEFT - 7, y(mb) + 4, f"{mb:,}", anchor="end", size=11, bold=False)
for rate in (1, 10, 100, 1000, 10000, 50000):
    print(f'<line stroke="{GRID}" x1="{x(rate):.1f}" x2="{x(rate):.1f}" y1="{TOP}" y2="{BOTTOM}"/>')
    end = rate == 50000
    text(x(rate) + 10 * end, BOTTOM + 15, f"{rate:,}", anchor="end" if end else "middle",
         size=11, bold=False)
text((LEFT + RIGHT) / 2, BOTTOM + 33, "payments per second on the network, logarithmic",
     anchor="middle", bold=False)
print(f'<line stroke="{BLACK}" stroke-dasharray="8 3" x1="{LEFT}" x2="{RIGHT}" '
      f'y1="{y(50):.1f}" y2="{y(50):.1f}"/>')
text(RIGHT - 4, y(50) - 6, "50 MB per day", BLACK, "end")

scan = curve(lambda r: c.scan(r, 264 + c.D87), BLACK)
ideal = curve(lambda r: c.scan(r, 300, c.DAY * c.HEADER), GRAY)
pir = curve(lambda r: c.baseline(r, c.lattice), GRAY, dashed=True)
base = curve(c.baseline, GRAY)
fixed = curve(lambda r: c.per_day(c.responder, r, syncs=c.SCHEDULE), BLUE, dashed=True, last=300)
tags = curve(lambda r: c.per_day(c.responder, r), BLUE)
committee = curve(lambda r: c.per_day(c.committee, r), PURPLE, last=1000)
channels = curve(lambda r: c.per_day(c.channels(0.2), r), ORANGE)
doors = curve(lambda r: c.per_day(c.doors(0.2), r), GREEN)

label(scan, 2, "Sealed-cell scan", BLACK, up=10)
label(ideal, 4, "Ideal scan", GRAY, up=10)
label(tags, 6, "Responder tags", BLUE, up=10)
label(fixed, 0, "48 syncs", BLUE, up=9, shift=0.1, anchor="start")
label(committee, 5, "Committee", PURPLE, up=10)
label(channels, 7, "Channels", ORANGE, up=-19)
label(pir, 7, "Baseline, lattice PIR", GRAY, up=9)
label(doors, 7, "Posted doors", GREEN)
label(base, 7, "Baseline, three servers", GRAY, up=-16)
print("</svg>")
