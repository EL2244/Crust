#!/usr/bin/env python3
# Key generation against table size, in three states of the caches. Data: bench/ablations/results/ice-lake/layouts.csv, rows "size".
import re
from math import log2
from ablations import rows
from kit import SVG, P
D, used = {}, {}
for r in rows("layouts", comparison="size", core="Ice Lake"):
    D.setdefault((r["curve"], r["backend"]), {}).setdefault((int(re.search(r"(\d+) bytes", r["how"])[1]), r["form"]), {})[r["scenario"]] = float(r["ns"]) / 1000
    used[r["curve"], r["backend"]] = r["base"]
name = {"portable": "portable", "mulx": "mulx", "ifma-4": "ifma, 4 lanes"}
hue = {"portable": P['g1'], "mulx": P['blue'], "ifma-4": P['vermil']}
K = ("warm", "cold-l2", "cold-mem")
line = {}
for k, z in D.items():      # from 5 KiB on, the fastest warm layout of each half octave, unless both a smaller and a larger one are faster
    z = sorted((b, f, *(t[x] for x in K)) for (b, f), t in z.items() if b >= 5000)
    z = [p for p in z if p[1] == used[k] or not any(q[2] < p[2] and round(2 * log2(q[0])) == round(2 * log2(p[0])) for q in z)]
    line[k] = [p for p in z if p[1] == used[k] or not (any(q[2] < p[2] for q in z if q[0] < p[0]) and any(q[2] < p[2] for q in z if q[0] > p[0]))]
best = {(k, i): min(z, key=lambda p: p[2 + i]) for k, z in line.items() for i in range(3)}
s = SVG(540, 850)
s.title("Key generation against table size", "C implementation without routines, Ice Lake, microseconds.\nSolid: warm. Dashed: L1 and L2 evicted. Dotted: from memory.\nRings: minima. Squares: the layouts in use.")
xa, xb, H, lo, hi = 62, 410, 300, 6.3, 80
X = lambda b: xa + (xb - xa) * log2(b / 4600) / log2(262144 / 4600)
for p, curve in enumerate(("P-384", "P-521")):
    top = 150 + p * (H + 56); Y = lambda v: top + H * (1 - log2(v / lo) / log2(hi / lo))
    for v in (8, 16, 32, 64):
        s.line(xa, Y(v), xb, Y(v), color=P['rule'], w=1); s.text(xa - 8, Y(v) + 5, str(v), size=15.5, color=P['faint'], anchor="end")
    s.line(xa, top + H, xb, top + H, color=P['outline'], w=1)
    for kb in (8, 16, 32, 64, 128, 256):
        s.line(X(kb * 1024), top + H, X(kb * 1024), top + H + 4, color=P['outline'], w=1)
        s.text(X(kb * 1024), top + H + 20, str(kb), size=15.5, color=P['faint'], anchor="middle")
    s.text(xb + 22, top + H + 20, "KiB", size=15.5, color=P['faint'])
    s.text(516, top + 2, curve, size=17, bold=True, anchor="end")
    for b in name:
        z, c = line[curve, b], hue[b]
        for i, dash in enumerate((None, "5 3", "1.5 3")):
            s.poly([(X(q[0]), Y(q[2 + i])) for q in z], color=c, w=1.3 if i else 2, dash=dash)
        for q in z:
            s.circle(X(q[0]), Y(q[2]), 2.2, fill=c)
            if q[1] == used[curve, b]: s.rect(X(q[0]) - 7, Y(q[2]) - 7, 14, 14, stroke=c, sw=1.4)
        for i in range(3): s.circle(X(best[(curve, b), i][0]), Y(best[(curve, b), i][2 + i]), 4.2, fill="white", stroke=c, sw=1.6)
        short = z[-1][0] < 1e5      # a line that ends among others is named at its left
        s.text(X(z[short - 1][0]) + 10 - 6 * short, Y(z[short - 1][2]) + 5 + 22 * short, name[b], size=15.5, color=c, bold=True, halo=True)
at = lambda k, i: f"{best[k, i][2 + i]:.1f} at {best[k, i][0] / 1024:.0f}"
one = lambda k: f"{k[0]} {name[k[1]]} from {line[k][0][2]:.1f} at {line[k][0][0] / 1024:.0f} KiB to {at(k, 0)}, evicted minimum {at(k, 1)}, from memory {at(k, 2)}"
s.aria = "Microseconds of one key generation against table size, both axes logarithmic, for three backends on both curves, warm, with L1 and L2 evicted and from memory. " + "; ".join(one(k) for k in line if k[1] in name) + "."
s.save("05-size"); print(s.aria)
