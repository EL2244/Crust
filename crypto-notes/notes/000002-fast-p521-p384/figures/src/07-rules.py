#!/usr/bin/env python3
# Step rules: steps a bit (worst case, at 521 bits) against instructions a step.
from kit import *
from fractions import Fraction
import os, re
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../writeup/arguments/divstep-rules/out/")
read = lambda f: open(OUT + f).read()
L = {n: (float(Fraction(i)), int(c)) for n, i, c in re.findall(r"^([^;\n]+); ([\d/]+); (\d+)$", read("listings.txt"), re.M)}   # instructions, cycles
hull = lambda n: int(re.search(n + r".*? (\d+) steps", read("named.txt").split("named 521")[1])[1]) / 521
mean = lambda n: float(re.search(n + r", 521 bits.*mean ([\d.]+)", read("facts.txt"))[1]) / 521
rate = lambda n: float(re.search(n + r", P-521.*random inputs ([\d.]+)", read("facts.txt"))[1])
sizes = int(re.search(r"521 bits: bound (\d+)", read("sizes.txt"))[1]) / 521
# name, worst-case steps a bit, instructions a step, cycles in the dependency loop, bound certified in whole numbers, random inputs (mean), label dx, dy, anchor
# The certified counts are those of proofs/NistP/Inversion/Count*.lean.
R = [("two steps merged", 600 / 521, *L["two steps merged"], True, None, 17, -9, "start"),
     ("radix 4", hull("radix 4"), *L["radix 4"], False, rate("radix 4"), 17, -4, "start"),
     ("half-delta", 1199 / 521, *L["half-delta"], True, mean("half-delta"), -58, -24, "end"),
     ("δ = 1", 1474 / 521, *L["delta = 1"], True, None, 17, 6, "start"),
     ("period three", 1377 / 521, *L["period three"], True, mean("period three"), 0, 32, "middle"),
     ("always\nsubtract", 1668 / 521, *L["always subtract"], True, None, 17, -17, "start")]
NOCOUNTER = (rate("no counter"), *L["no counter"])
O, B = P['orange'], P['blue']
s = SVG(540, 640, "Scatter plot of divstep rules by worst-case steps per bit and instructions per step, with the curve of 23 instructions per bit.")
s.title("Divstep rules: steps per bit and\ninstructions per step", "521-bit inputs, by operation count.\nDigit: cycles in the dependency loop. Filled: certified bound.\nTick: mean over random inputs.")
x0, x1, y0, y1 = 70, 510, 604, 164
X = lambda v: x0 + (v - .9) / (3.75 - .9) * (x1 - x0); Y = lambda v: y0 - (v - 2) / 20.5 * (y0 - y1)
s.line(x0, y0, x1, y0, color=P['outline']); s.line(x0, y0, x0, y1, color=P['outline'])
for t in (1, 1.5, 2, 2.5, 3, 3.5): s.line(X(t), y0, X(t), y0 + 3, color=P['outline']); s.text(X(t), y0 + 20, f"{t:g}", size=15.5, color=P['faint'], anchor="middle")
for t in (5, 10, 15, 20): s.line(x0 - 3, Y(t), x0, Y(t), color=P['outline']); s.text(x0 - 8, Y(t) + 5, str(t), size=15.5, color=P['faint'], anchor="end")
s.text((x0 + x1) / 2, y0 + 44, "steps per bit, worst case", size=15.5, color=P['sub'], anchor="middle")
s.text(34, (y0 + y1) / 2, "instructions per step", size=15.5, color=P['sub'], anchor="middle", rotate=-90)
tot = 10 * 1199 / 521                                                        # 23 instructions a bit
xs = [tot / 22.5 + i * (3.75 - tot / 22.5) / 200 for i in range(201)]
s.poly([(X(v), Y(tot / v)) for v in xs] + [(x1, y1), (X(xs[0]), y1)], color="none", w=0, fill=P['g6'], closed=True)
s.poly([(X(v), Y(tot / v)) for v in xs], color=P['g2'], w=1.3)
s.text(X(2.28), Y(17.6), "more than 23\ninstructions per bit", size=15.5, color=P['g2'])
def mark(x, y, d, col, filled):
    s.circle(X(x), Y(y), 13, fill="white"); s.circle(X(x), Y(y), 11.5, fill=col if filled else "white", stroke=col, sw=1.6)
    s.text(X(x), Y(y) + 5.5, str(d), size=15.5, color=(P['ink'] if col == O else "white") if filled else col, bold=True, anchor="middle", halo=False)
for name, x, y, d, cert, typ, dx, dy, an in R:
    col = O if name == "period three" else B if name == "half-delta" else P['g1']
    if typ: s.line(X(typ), Y(y), X(x), Y(y), color=col, w=1.3); s.line(X(typ), Y(y) - 6, X(typ), Y(y) + 6, color=col, w=2.4)
    mark(x, y, d, col, cert)
    s.text(X(x) + dx, Y(y) + dy + (17 if name == "half-delta" else 0), name, size=16, color=col, bold=col != P['g1'], anchor=an)
y, d = L["size comparison"]                                                  # a small mark: it lies beside the tick of period three
s.circle(X(sizes), Y(y), 4, fill="white", stroke=P['g1'], sw=1.6)
s.text(X(sizes) - 12, Y(y) - 12, f"size comparison\n({d} cycles, long\nhand-overs)", size=16, color=P['g1'], anchor="end")
x, y, d = NOCOUNTER
s.line(X(x), Y(y), x1 - 2, Y(y), color=P['g1'], w=1.3, dash="4 3", arrow=True); s.line(X(x), Y(y) - 6, X(x), Y(y) + 6, color=P['g1'], w=2.4)
s.text(X(x) - 10, Y(y) + 6, f"no counter ({d} cycles)", size=16, color=P['g1'], anchor="end"); s.text(x1, Y(y) + 24, "no useful bound", size=15.5, color=P['g1'], anchor="end")
s.h = y0 + 62
s.save("07-rules")
