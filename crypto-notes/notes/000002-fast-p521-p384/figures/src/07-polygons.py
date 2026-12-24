#!/usr/bin/env python3
# The invariant polygons of the half-delta rule: the certificate that Lean checks (proofs/NistP/Inversion/CountDataHalf.lean).
# K_c, for c = -D..D, is an intersection of strips |a x + b y| <= 2^30; the rate is L = A/B. Vertices are exact fractions.
import os, re
from fractions import Fraction as Q
from kit import *
text = open(os.path.dirname(os.path.abspath(__file__)) + "/../../proofs/NistP/Inversion/CountDataHalf.lean").read()
A, B, D = (int(re.search(k + r" := (\d+)", text)[1]) for k in "ABD"); C = int(re.search(r"⟨a, b, (\d+)⟩", text)[1])
STRIPS = {int(s.replace("m", "-").replace("p", "")): [(int(a), int(b)) for a, b in re.findall(r"s (\d+) \(?(-?\d+)", body)]
          for s, body in re.findall(r"def k0(\w\d+) : Poly :=\n(.*?)\]", text, re.S)}
inside = lambda c, x, y: all(abs(a * x + b * y) <= C for a, b in STRIPS[c])
def vertices(c):
    "anticlockwise: the edges in the order of their normals, neighbours intersected"
    n = sorted(STRIPS[c] + [(-a, -b) for a, b in STRIPS[c]], key=lambda v: math.atan2(v[1], v[0]))
    v = [(Q(C * (e - b), a * e - b * d), Q(C * (a - d), a * e - b * d)) for (a, b), (d, e) in zip(n, n[1:] + n[:1])]
    assert all(inside(c, *p) for p in v)                                      # so no strip is redundant
    return v
K = {c: vertices(c) for c in range(-D, D + 1)}
MAPS = {"halve": lambda x, y: (x, y / 2), "add": lambda x, y: (x, (y + x) / 2), "swap": lambda x, y: (y, (y - x) / 2)}
L = Q(A, B); images = 0
for c in range(-D, D + 1):                                                    # L times every image lies in the next polygon
    for m, c2 in (("halve", c + 1), ("swap", -c) if c >= 0 else ("add", c + 1)):
        if c2 <= D: assert all(inside(c2, *(L * t for t in MAPS[m](*v))) for v in K[c]); images += len(K[c])
assert inside(0, 1, 0) and inside(0, 1, 1)                                    # the start: f = 1, 0 <= g <= 1
print(f"{len(K)} polygons, {sum(map(len, STRIPS.values()))} strips, {sum(map(len, K.values()))} vertices, {images} images, rate {A / B}, {1 / math.log2(A / B):.4f} steps a bit")
COL = {"halve": P['green'], "add": P['blue'], "swap": P['orange']}
unit = lambda H: [(float(x), float(y)) for x, y in H]
image = lambda m, c: [tuple(float(L * t) for t in MAPS[m](*v)) for v in K[c]]
s = SVG(540, 760, "Five invariant polygons in the (f, g) plane with the divstep maps between them, and the three images contained in the polygon for counter zero.")
s.title(f"Invariant polygons of the half-delta\ndivstep, contraction rate {A / B:.3f}", "$K_c$ contains the pairs $(f, g)$ with counter $c$, up to scale.")
area = lambda H: abs(sum(ax * by - ay * bx for (ax, ay), (bx, by) in zip(H, H[1:] + H[:1]))) / 2
def hull(pts):
    out = []
    for run in (sorted(pts), sorted(pts)[::-1]):
        h = []
        for p in run:
            while len(h) > 1 and (h[-1][0] - h[-2][0]) * (p[1] - h[-2][1]) <= (h[-1][1] - h[-2][1]) * (p[0] - h[-2][0]): h.pop()
            h.append(p)
        out += h[:-1]
    return out
fill = area(hull(image("swap", 0) + image("add", -1) + image("halve", -1))) / area(unit(K[0])); assert fill > .999
print(f"the hull of the three images covers {fill:.5f} of K_0")
# band 1: the family near c = 0, one scale
u = 26; cy = 214; gap = 19; x = 24; CX = {}; HW = {}
for c in range(-2, 3):
    HW[c] = max(p[0] for p in unit(K[c])) * u; CX[c] = x + HW[c]; x += 2 * HW[c] + gap
assert x - gap <= 516
for c in range(-2, 3):
    s.poly([(CX[c] + a * u, cy - b * u) for a, b in unit(K[c])], color=P['ink'] if c == 0 else P['g2'], w=1.4 if c == 0 else 1.1, fill=P['g6'], closed=True)
s.line(CX[0] + u, cy, CX[0] + u, cy - u, color=P['ink'], w=3, cap="round")
s.text(CX[0] + u - 8, cy + 1, "start", size=15.5, anchor="end", bold=True)
yl = 136
for c in range(-2, 3): s.math(CX[c], yl, f"K_{{{c}}}".replace("-", "−"), size=20, anchor="middle", bold=(c == 0))
for c in range(-2, 2):                                                          # counter + 1: halve always, add for c < 0
    for m, dy in (("add", -11), ("halve", -2)) if c < 0 else (("halve", -6),):
        s.line(CX[c] + 19, yl + dy, CX[c + 1] - 17, yl + dy, color=COL[m], w=2.2 if c == -1 else 1.3, arrow=True)
for m, c in (("add", -1), ("halve", 0)): s.text((CX[c] + CX[c + 1]) / 2, yl - (18 if m == "add" else 13), m, size=15.5, color=COL[m], bold=True, anchor="middle")
yb = cy + 1.75 * u + 8
for c, d in ((1, 40), (2, 58)):                                                 # swap: c to -c
    s.path(f"M{CX[c]:.1f},{yb - 22:.1f} V{yb + d - 30:.1f} Q{CX[c]:.1f},{yb + d - 20:.1f} {CX[c] - 10:.1f},{yb + d - 20:.1f} H{CX[-c] + 10:.1f} Q{CX[-c]:.1f},{yb + d - 20:.1f} {CX[-c]:.1f},{yb + d - 30:.1f} V{yb - (12 if c == 1 else 0):.1f}", color=COL['swap'], w=1.3, arrow=True)
s.path(f"M{CX[0] + 12:.1f},{yb - 20:.1f} C{CX[0] + 26:.1f},{yb + 14:.1f} {CX[0] - 26:.1f},{yb + 14:.1f} {CX[0] - 12:.1f},{yb - 17:.1f}", color=COL['swap'], w=2.2, arrow=True)
s.text((CX[1] + CX[2]) / 2, yb + 30, "swap", size=15.5, color=COL['swap'], bold=True, anchor="middle")
# band 2: the three ways into K_0, times L
y2 = yb + 58; s.rule(y2)
U = 146; cx = 270; c2 = y2 + 64 + 1.097 * U
XY = lambda H: [(cx + a * U, c2 - b * U) for a, b in H]
s.line(cx - 1.62 * U, c2, cx + 1.62 * U, c2, color=P['line'], w=.7); s.line(cx, c2 - 1.22 * U, cx, c2 + 1.22 * U, color=P['line'], w=.7)
s.math(cx + 1.62 * U - 4, c2 + 20, "f", size=19, color=P['sub'], anchor="middle"); s.math(cx - 10, c2 - 1.15 * U, "g", size=19, color=P['sub'], anchor="middle")
for m, c in (("swap", 0), ("add", -1), ("halve", -1)):
    s.poly(XY(image(m, c)), color=COL[m], w=1.8, fill=COL[m], fillop=.13, closed=True)
s.poly(XY([(a * 1.012, b * 1.012) for a, b in unit(K[0])]), color=P['ink'], w=1.4, closed=True)      # drawn 1.2% out, so that the images stay visible
s.rich(24, y2 + 30, f"The three images in $K_0$, each scaled by {A / B:.3f}", size=15.5, color=P['sub'])
def label(m, word, form, tx, ty, anchor, px, py, lx, ly):
    s.text(tx, ty, word, color=COL[m], bold=True, anchor=anchor); s.math(tx, ty + 22, form, size=18, color=COL[m], bold=True, anchor=anchor)
    s.line(lx, ly, cx + px * U, c2 - py * U, color=COL[m], w=1)
far = lambda m, c, dx, dy: max(image(m, c), key=lambda p: p[0] * dx + p[1] * dy)
pa, ps, ph = far("add", -1, 1, 1.2), far("swap", 0, -1, .1), far("halve", -1, 1, -1.2)
label("add", "add", "(f, (g+f)/2)", 516, c2 - 1.13 * U, "end", *pa, 460, c2 - 1.13 * U + 31)
label("swap", "swap", "(g, (g−f)/2)", 24, c2 - .80 * U, "start", *ps, 32, c2 - .80 * U + 34)
label("halve", "halve", "(f, g/2)", 490, c2 + .80 * U, "end", *ph, 450, c2 + .80 * U - 17)
s.h = int(c2 + 1.22 * U + 20)
if os.environ.get("LOOK"): print(pa, ps, ph)
s.save("07-polygons")
