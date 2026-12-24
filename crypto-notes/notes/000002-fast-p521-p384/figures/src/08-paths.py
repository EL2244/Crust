from kit import *
from ablations import rows
import os
# fastp_decompress for A and R, then fastp_check_claim: stages on P-521 in ifma, and the slowest chosen claim in each backend, Ice Lake
def times(curve, backend, name="further"): return {r["form"]: float(r["ns"]) for r in rows(name, core="Ice Lake", curve=curve, backend=backend)}
roots = lambda t: 2 * t["root among 2"]
t = times("P-521", "ifma"); whole = roots(t) + t["claim"]
phases = [("square roots for A and R", 'y^2 = f(x)", else reject"', roots(t)),
          ("doublings, table over one denominator", '"differences are multiplied into "Z', t["claim to the table"]),
          ("lattice reduction", 'vc ≡ u", lengths"', t["claim to the short pair"] - t["claim to the table"]),
          ("sum with incomplete additions", "Z ≠ 0", t["claim"] - t["claim to the short pair"])]
slowest = lambda t, u: (roots(t) + max(x for k, x in u.items() if k.startswith("claim: "))) / (roots(t) + u["claim"])
worst = {c: [slowest(times(c, b), times(c, b, "chosen")) for b in "portable mulx avx2 ifma128 ifma".split()] for c in ("P-384", "P-521")}
if os.environ.get("LOOK"): print([round(p[2] / whole, 3) for p in phases], worst)
B, V, K, SUB = P['blue'], P['vermil'], P['ink'], P['sub']
s = SVG(540, 640, "The fast path of a verification as a bar with three checks; a square root that fails its check rejects, and any other failed check leads to the complete path.")
s.title("Fast path, checks and complete path\nof a verification with half-size scalars", "Relative time, Ice Lake; segments for P-521 in ifma.")
x0, u = 28, 205
X = lambda t: x0 + u * t
yf, h = 338, 22
ends = []; t = 0
for i, (name, chk, c) in enumerate(phases):
    s.rect(X(t) + (1 if i else 0), yf, u * c / whole - (1 if i else 0), h, fill=P['g3']); t += c / whole; ends.append(X(t))
for i, (name, chk, c) in enumerate(phases):
    y = 140 + i * 49
    col = SUB if i == 1 else B                              # the table has no check of its own
    s.line(ends[i], y - 12, ends[i], yf + (0 if i == 1 else h / 2), color=col, w=1.1)
    s.text(ends[i] + 9, y, name, size=16); s.math(ends[i] + 9, y + 21, chk, size=18, color=col, bold=i != 1)
ys = yf + 74
s.path(f"M{ends[2]:.1f},{yf+h/2} V{ys+h/2-8} q0,8 8,8", color=V, w=1.6)
s.line(ends[-1], yf + h / 2, ends[-1], ys, color=V, w=1.6)
s.line(ends[2] + 8, ys + h / 2, ends[-1], ys + h / 2, color=V, w=1.6)
for e in ends[:1] + ends[2:]: s.dot(e, yf + h / 2, color=B, r=4.6, ring=1.8)
s.line(ends[-1] + 8, yf + h / 2, ends[-1] + 40, yf + h / 2, color=K, w=1.6, arrow=True)
s.text(ends[-1] + 48, yf + h / 2 + 5.5, "accept or reject", size=16, bold=True)
s.text(ends[-1] + 9, ys - 14, "inconclusive", size=16, bold=True, color=V)
lo, hi = min(min(w) for w in worst.values()), max(max(w) for w in worst.values())
s.rect(X(1), ys, X(lo) - X(1), h, fill=V); s.rect(X(lo), ys + .6, X(hi) - X(lo), h - 1.2, fill=P['vermilWash'], stroke=V, sw=1.2)
s.text(X(1) + 9, ys + h / 2 + 5.5, "complete path", size=16, bold=True, color="white")
s.text(X(hi), ys - 14, "accept or reject", size=16, bold=True, anchor="end")
ya = ys + h + 142
s.text(x0, ys + h + 40, "slowest input tested,\none dot per backend", size=15.5, color=SUB)
for k, (curve, w) in enumerate(worst.items()):
    y = ys + h + 52 + k * 62; placed = []
    for v in sorted(w):
        lev = 0
        while any(l == lev and abs(X(v) - xx) < 10 for xx, l in placed): lev += 1
        placed.append((X(v), lev)); s.dot(X(v), y - 10.5 * lev, color=V, r=4.2, ring=1)
    s.text(min(x for x, _ in placed) - 14, y + 5.5, curve, size=15.5, color=SUB, anchor="end")
s.line(X(0), ya, X(hi), ya, color=P['outline'], w=1)
for k in range(int(hi) + 1):
    s.line(X(k), ya, X(k), ya + 4, color=P['outline'], w=1); s.text(X(k), ya + 21, str(k), size=15.5, color=SUB, anchor="middle")
s.line(X(1), ys + h + 70, X(1), ya, color=P['line'], w=.7)
s.h = int(ya + 40)
s.save("08-paths")
