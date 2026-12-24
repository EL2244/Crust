"""Draws the figure of aggregation time against block size, from steps/bench.out, steps/large.out and the output of
the sealed-cell design's tower. Usage: python3 figure.py > ../../../notes/systems/figures/one-proof-design-2.svg"""
import re
from math import log10
from pathlib import Path

HERE = Path(__file__).parent
read = lambda p: (HERE / p).read_text()
ours = [(int(n), float(t), float(u)) for n, t, u in
        re.findall(r"block of (\d+) payments: ([\d.]+) ms a payment, ([\d.]+) ms with", read("steps/bench.out")) if int(n) > 1]
large = read("steps/large.out")
large = int(re.search(r"(\d+) of them in the block", large)[1]), float(re.search(r"([\d.]+) ms a payment", large)[1])
sealed = [(int(n), float(t)) for n, t in re.findall(r"arrival, (\d+) payments of one cell: .* in all ([\d.]+) ms",
                                                    read("../sealed-cell-design/tower/bench.out")) if int(n) > 100]

X = lambda n: 70 + (log10(n) - log10(40)) * 570 / (log10(1e6) - log10(40))
Y = lambda t: 320 - (log10(t) - log10(2)) * 276 / (log10(50) - log10(2))
short = lambda t: f"{t:.0f}" if t >= 10 else f"{t:.1f}"
BLUE, GREEN, ORANGE, BOLD = "#0072B2", "#009E73", "#E69F00", ' font-weight="700"'
out = ['<svg font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="12.5" viewBox="0 0 860 380" '
       'xmlns="http://www.w3.org/2000/svg"><rect fill="#fff" height="380" width="860"></rect>'
       '<text fill="#111" font-size="14" font-weight="700" x="8" y="18">'
       'Core time to aggregate one payment, from wallet proofs to block proof</text>']


def text(x, y, s, anchor="start", color="#111", weight=""):
    out.append(f'<text fill="{color}" font-size="12"{weight} text-anchor="{anchor}" x="{x:.1f}" y="{y:.1f}">{s}</text>')


def dot(x, y, color, filled=True):
    paint = f'fill="{color}"' if filled else f'fill="#fff" stroke="{color}" stroke-width="2"'
    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" {paint}></circle>')


for t in (2, 5, 10, 20, 50):
    out.append(f'<path d="M70 {Y(t):.1f}H640" stroke="#dde1e6"></path>')
    text(62, Y(t) + 4, t, "end")
for n in (100, 1000, 10_000, 100_000, 1_000_000):
    out.append(f'<path d="M{X(n):.1f} 44V320" stroke="#eef0f3"></path>')
    text(X(n), 338, f"{n:,}", "middle")
text(355, 360, "Payments in the block (75 is one per second; 7,500 is 100 per second)", "middle")
out.append('<text font-size="12" text-anchor="middle" transform="translate(18 182) rotate(-90)">core-milliseconds per payment</text>')

for n, t in sealed:
    dot(X(n), Y(t), ORANGE)
    text(X(n) + 10, Y(t) + 4, short(t), "start", "#8a5a00", BOLD)
for n, t, u in ours:
    out.append(f'<path d="M{X(n):.1f} {Y(t):.1f}V{Y(u):.1f}" stroke="{BLUE}" stroke-width="3"></path>')
    dot(X(n), Y(u), BLUE, False)
    dot(X(n), Y(t), BLUE)
    left = n in (512, 2048)
    text(X(n) + (-10 if left else 10), (Y(t) + Y(u)) / 2 + 4, f"{short(t)}–{short(u)}", "end" if left else "start", BLUE, BOLD)
dot(X(large[0]), Y(large[1]), GREEN)
text(X(large[0]), Y(large[1]) - 10, f"{large[1]:g}", "middle", "#00704f", BOLD)

for y, color, lines in ((56, ORANGE, ["Sealed-cell design"]),
                        (88, BLUE, ["One-proof prototype;", "open: with a second", "check on arrival"]),
                        (152, GREEN, ["The same, one large block,", "16 provers side by side"])):
    dot(668, y, color)
    for i, line in enumerate(lines):
        text(684, y + 4 + 16 * i, line)
print("".join(out) + "</svg>")
