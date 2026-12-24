"""Figures and one exact count for the strong form of blocks (proofs/block-sessions-lifts.md).

Run: python3 block_lift_strong.py
The first row returns the figures of proofs/moulin-strong.md as a control. Logarithms are to base 2.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log2

ok = True
def chk(name, cond, val=""):
    global ok
    ok &= bool(cond)
    print(("pass " if cond else "FAIL ") + name + (": " + val if val else ""))
def seen(name, failed, val=""):
    global ok
    ok &= bool(failed)
    print(("seen " if failed else "MISSED ") + name + (": " + val if val else ""))

# 1. The bound at the caps: 2^22 + 1 conversions, 2^60 attempts, order 2^14
QC, QS, ALPHA = 2**22 + 1, 2**60, 2**14
def figures(C, order, add, pmax):
    outer = exp(QC * 2**-88.5) * exp(QC * (ALPHA - 1) * 2**-43.5)
    inner = exp(QS * 2**-87.4)
    a, b = 1 - 1 / order, 1 - 1 / ALPHA
    factor = outer * (inner * C) ** b * (1 / (1 - pmax)) ** (a * b)
    return factor, a * b, log2(factor) - 128 * a * b, log2(outer) + b * log2(inner * 2.0**add + 2.0**-200)
f = figures(1.0022, 512, -139, 0.607)
chk("control, batches on the small set", round(f[0], 3) == 2.559 and round(f[2], 2) == -126.39 and round(f[3], 2) == -138.98, "factor %.3f, power %.5f, 2^%.2f, added 2^%.2f" % f)
seen("control with the rate of the large set", round(figures(1.0022, 512, -139, 0.546)[0], 3) != 2.559)
for name, row, cap in (("low digit 4", (1.040, 1680, -130, 0.674), (3.21, -126.2, -129.9)), ("low digit 5", (1.040, 1680, -130, 0.608), (2.67, -126.4, -129.9)),
                       ("low digit 6", (1.071, 1424, -128, 0.547), (2.38, -126.6, -127.9))):
    f = figures(*row)
    chk(name, f[0] <= cap[0] and f[2] <= cap[1] and f[3] <= cap[2], "factor %.3f, power %.5f, 2^-128 becomes 2^%.2f, added 2^%.2f" % f)

# 2. Terms on points under quantum queries, for at most 2^300 calls
q = 8380417
point = 13 + 640 * log2(2 * 1024**2 * (512 / q) ** 2)
plain = 13 + 768 * log2(2 * 1024**2 * (512 / q) ** 2)
chk("control, the plain pick", -5361 < plain < -5360 and 300 + 60 - 5360 < -4990, "2^%.1f" % plain)
mass = 300 + 60 - 4465
chk("the centred pick", point < -4465 and mass + 22 < -4075 and 4 + 120 - 4465 < 120 - 377 - 1, "2^%.1f; calls times mass 2^%d; two uses stay under 2^-4000" % (point, mass))

# 3. One write, where the points of an Open may repeat. The commitment w picks a list of points, and the table has a value at each point.
def shown(lists, a, passing, refuse, write):
    law, n = {}, max(max(l) for l in lists) + 1
    for w, pts in enumerate(lists):
        streams = list(product(range(a), repeat=len(pts))) if write == "each rank" else [()]
        for table in product(range(a), repeat=n):
            for star, fresh in product(passing, streams):
                t = list(table)
                repeat = len(set(pts)) < len(pts)
                j = None if refuse and repeat else next((k for k, x in enumerate(pts) if t[x] in passing), None)
                if write == "first" and j is not None: t[pts[j]] = star
                if write == "each rank":
                    for k, x in enumerate(pts): t[x] = fresh[k]
                    j = None if refuse and repeat else next((k for k in range(len(pts)) if fresh[k] in passing), None)
                    if refuse and repeat: t = list(table)
                key = (w, tuple(t), None if j is None else (j, t[pts[j]] in passing))
                law[key] = law.get(key, 0) + F(1, len(lists) * a**n * len(passing) * len(streams))
    return law
def gap(x, y): return max(abs(x.get(k, 0) - y.get(k, 0)) for k in x.keys() | y.keys())
lists = [(0, 1, 2), (2, 0, 1), (1, 1, 0), (2, 0, 2)]
for a, P in ((3, (0,)), (4, (1, 2))):
    real = shown(lists, a, P, True, None)
    chk("with the refusal, one write keeps the view (%d values)" % a, gap(real, shown(lists, a, P, True, "first")) == 0)
    chk("with the refusal, a stream for each rank keeps the view (%d values)" % a, gap(real, shown(lists, a, P, True, "each rank")) == 0)
    chk("with no refusal, one write keeps the view too (%d values)" % a, gap(shown(lists, a, P, False, None), shown(lists, a, P, False, "first")) == 0)
    g = gap(shown(lists, a, P, False, None), shown(lists, a, P, False, "each rank"))
    seen("with no refusal, a stream for each rank moves it (%d values)" % a, g > 0, "gap %s" % g)
print("all pass" if ok else "some fail")
raise SystemExit(0 if ok else 1)
