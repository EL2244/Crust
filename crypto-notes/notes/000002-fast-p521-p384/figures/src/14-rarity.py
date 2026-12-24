"""Figure 14-rarity: how often a fault shows on random inputs, against the reach of random tests."""
import json, math, os
from kit import *
O, B, K = P['orange'], P['blue'], P['g1']
s = SVG(540, 700, aria="Probabilities of rare cases on random inputs, compared with the reach of a billion random tests")
y = s.title("Probability of rare cases on random inputs,\ncompared with the reach of random tests",
            "Orange: rare carries. Blue: inputs that need a check or a lemma.\nShaded: reached by a billion random inputs.")
x0, x1, lo, hi = 34, 506, 10, 560
X = lambda b: x0 + (math.log(b) - math.log(lo)) / (math.log(hi) - math.log(lo)) * (x1 - x0)
reach = math.log2(1e9)
n384 = 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d
p384 = 2**384 - 2**128 - 2**96 + 2**32 - 1
assert pow(2, n384 - 1, n384) == 1 and pow(2, p384 - 1, p384) == 1
s_range = 384 - math.log2(2**384 - n384); f_range = 384 - math.log2(2**384 - p384)
assert round(s_range) == 194 and round(f_range) == 256
rate = json.load(open(os.path.dirname(os.path.abspath(__file__)) + "/../../writeup/arguments/rare-carries/out/rates.json"))
rows = [("carry left out of a squaring, P-384", "dots", (rate["P-384"],), O),
        ("carry left out of a squaring, P-521", "dots", (rate["P-521"],), O),
        ("carry through a full word", "dots", (64,), O), ("signature $s ≥ n$, P-384", "dots", (s_range,), B),
        ("element $≥ p$, P-384", "dots", (f_range,), B), ("one exceptional scalar, P-384 and P-521", "dots", (384, 521), B)]
yt = y + 24; pitch = 58; yb = yt + 14 + pitch * len(rows)
s.rect(x0 - 10, yt, X(reach) - x0 + 10, yb - yt, fill=P['wash'])
s.text(x0 - 2, yb - 52, "a billion\ninputs", size=15.5, color=P['sub'], bold=True)
for b in (16, 32, 64, 128, 256, 512):
    s.line(X(b), yb, X(b), yb + 4, color=P['line']); s.math(X(b) - (6 if b == 512 else 0), yb + 26, "2^{−%d}" % b, size=17, color=P['sub'], anchor="middle")
s.line(x0 - 10, yb, 516, yb, color=P['line'])
y = yt + 26
for name, kind, v, c in rows:
    yy = y + 18
    for b in v: s.circle(X(b), yy, 6, fill=c, stroke="white", sw=1)
    col = c
    if v[0] > 100: s.rich(min(X(v[-1]) + 8, 516), y, name, size=15.5, color=col, bold=True, anchor="end")
    else: s.rich(X(v[0]) - 6, y, name, size=15.5, color=col, bold=True)
    y += pitch
s.text(516, yb + 52, "probability on random inputs", size=15.5, color=P['sub'], anchor="end")
s.h = int(yb + 70)
s.save("14-rarity")
