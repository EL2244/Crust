from kit import *
import math
from ablations import rows
# time a signature over a single verification in the same backend: P-521, Ice Lake, m valid signatures under m keys
M = [2, 3, 4, 6, 8, 16, 32, 64, 128]
Q = {b: [float(rows("schnorr", core="Ice Lake", curve="P-521", comparison="batch", backend=b, form=f"one of {m}")[0]["ratio"]) for m in M]
     for b in ("portable", "mulx", "avx2", "ifma128", "ifma")}
print(Q)
K, SUB = P['ink'], P['sub']
s = SVG(540, 420, "Time per signature in batch verification, relative to a single verification, against batch size.")
s.title("Cost per signature of batch verification\nagainst batch size", "Time per signature relative to a single verification\nin the same backend. P-521, Ice Lake.")
y0 = 104
x0, x1, yt, yb = 67, 420, y0 + 30, y0 + 300
X = lambda m: x0 + (x1 - x0) * math.log2(m / 2) / 6; Y = lambda q: yb - (yb - yt) * math.log(q / .25) / math.log(1.5 / .25)
for q in (.25, .5, 1):
    s.line(x0, Y(q), x1, Y(q), color=P['outline'] if q in (.25, 1) else P['rule'], w=1); s.text(x0 - 10, Y(q) + 5.5, f"{q:g}", size=15.5, color=SUB, anchor="end")
hi = [max(v[i] for v in Q.values()) for i in range(len(M))]; lo = [min(v[i] for v in Q.values()) for i in range(len(M))]
s.poly([(X(m), Y(q)) for m, q in zip(M, hi)] + [(X(m), Y(q)) for m, q in reversed(list(zip(M, lo)))], color="none", w=0, fill=P['g5'], closed=True)
for name, dash in (("mulx", None), ("ifma", "6 3")):
    s.poly([(X(m), Y(q)) for m, q in zip(M, Q[name])], color=K, w=1.8, dash=dash); s.text(x1 + 8, Y(Q[name][-1]) + 5.5, name, size=16, bold=True)
s.text(X(9), Y(.62), "range over five backends", size=15.5, color=SUB)
for m in M:
    s.line(X(m), yb, X(m), yb + 4, color=P['outline'], w=1); s.text(X(m), yb + 21, str(m), size=15.5, color=SUB, anchor="middle")
s.text(x1 + 22, yb + 21, "batch size", size=15.5, color=SUB)
s.h = int(yb + 40)
s.save("08-batch")
