"""Numbers and toy checks of proofs/moulin-strong.md.

Run: python3 strong-moulin.py
Each toy is counted exactly, beside a control that must fail. Logarithms are to base 2.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, exp, log2, prod
import random

ok = True
def chk(name, cond, val=""):
    global ok
    ok &= bool(cond)
    print(("pass " if cond else "FAIL ") + name + (": " + val if val else ""))
def seen(name, failed, val=""):
    global ok
    ok &= bool(failed)
    print(("seen " if failed else "MISSED ") + name + (": " + val if val else ""))

# 1. The challenge filter
mean = F(comb(49, 2)) * (1 - F(128, comb(256, 2)))
phi = mean / 1251
chk("mean of the filter's sum", mean == F(1176 * 254, 255), f"{float(mean):.2f}, so it fails with chance at most {float(phi):.4f}")
L = 4096
loop = L * log2(0.937 + L * 2.0**-384)
chk("4,096 candidates all fail", phi + F(1, 2**256) < F(937, 1000) and loop < -384, f"2^{loop:.1f}")
def filter_sum(rng):
    pos = rng.sample(range(256), 49); sg = [rng.choice((-1, 1)) for _ in pos]; a = [0] * 128
    for i in range(49):
        for j in range(i):
            d = abs(pos[i] - pos[j]); s = sg[i] * sg[j]
            if d < 128: a[d] += s
            elif d > 128: a[256 - d] -= s
    return sum(x * x for x in a)
rng = random.Random(1); n = 20000
v = [filter_sum(rng) for _ in range(n)]
fail = sum(x > 1250 for x in v) / n
chk("sampled challenges", abs(sum(v) / n - float(mean)) < 5 and fail < float(phi), f"mean {sum(v)/n:.0f}, share that fails {fail:.2f}, calls per search {1/(1-fail):.1f}")

# 2. One write keeps the distribution of the values at the ranked points
def visible(m, a, passing, rule):
    law = {}
    for o in product(range(a), repeat=m):
        for star, p in rule["draw"](a, passing):
            j = rule["place"](o, passing); u = list(o)
            if j is not None: u[j] = star
            law[tuple(u)] = law.get(tuple(u), 0) + p * F(1, a**m)
    return law
first = lambda o, P: next((j for j, x in enumerate(o) if x in P), None)
among = lambda a, P: [(x, F(1, len(P))) for x in P]
rules = {"first that passes": dict(draw=among, place=first),
         "always at the first point": dict(draw=among, place=lambda o, P: 0),
         "a value that may fail": dict(draw=lambda a, P: [(x, F(1, a)) for x in range(a)], place=first)}
for name, rule in rules.items():
    gap = max(max(abs(visible(m, a, P, rule).get(u, 0) - F(1, a**m)) for u in product(range(a), repeat=m))
              for m, a, P in ((2, 3, {0}), (3, 4, {1, 2}), (4, 3, {0, 2})))
    if name == "first that passes": chk("write over the " + name, gap == 0, f"largest gap {gap}")
    else: seen("write " + name, gap > 0, f"largest gap {gap}")

# 3. A verdict that stays hidden, and one that shows
def unwritten(ps, shows):
    """Over all stopping rules, the least share of wins in which the named attempt is unwritten (b = 0). At attempt j a rule names it
    and wins, or releases it and goes on. It has seen the bits before j, and b[j] too if the verdict shows."""
    n = len(ps); least = F(1)
    views = [v for j in range(n) for v in product((0, 1), repeat=j + shows)]
    for rule in product((0, 1), repeat=len(views)):
        stop = dict(zip(views, rule)); win = free = F(0)
        for b in product((0, 1), repeat=n):
            j = next((j for j in range(n) if stop[b[:j + shows]]), None)
            if j is not None:
                w = prod(p if x else 1 - p for p, x in zip(ps, b))
                win += w; free += w * (b[j] == 0)
        if win: least = min(least, free / win)
    return least
ps = (F(546, 1000), F(607, 1000), F(3, 10))   # each attempt has its own chance of b = 1
x = unwritten(ps, 0); chk("hidden verdict", x == 1 - max(ps), f"unwritten in at least {float(x):.3f} of the wins")
x = unwritten(ps, 1); seen("shown verdict", x < 1 - max(ps), f"unwritten in {float(x):.3f} of the wins for the best rule")

# 4. Six rounds: one honest share beside f corrupt ones
def posterior(q, f, honest):
    """Number of secrets that fit the shares at f corrupt points and at some honest ones, worst and best over views."""
    pts = list(range(1, f + 1 + honest)); views = {}
    for c in product(range(q), repeat=f + 1):
        view = tuple(sum(ci * x**i for i, ci in enumerate(c)) % q for x in pts)
        views.setdefault(view, set()).add(c[0])
    k = [len(s) for s in views.values()]
    return min(k), max(k)
chk("f shares hide the value", posterior(11, 2, 0) == (11, 11), "all 11 values fit each view")
seen("the first honest share shows it", posterior(11, 2, 1) == (1, 1), "one value fits each view")

# 5. The bound
q, g1, beta = 8380417, 2**19, 196
g2 = (q - 1) // 32
chk("norm of MSIS", max(2 * (g1 - beta), 4 * g2 + 2) == 1048184, f"{2*(g1-beta)}, {4*g2+2}")
Qs, Qh, Qc, a = 2.0**60, 2.0**180, 2.0**22 + 1, 2**14
chk("small terms fit 2^-254", 2.0**-325 + 2.0**-295 + Qs * 2.0**-384 < 2.0**-254, f"search 2^{log2(Qs)-384:.0f}")
marks = Qs * Qs * 2.0**-377
chk("equal marks", marks == (16 * Qs)**2 * 2.0**-385, f"Q_s^2 2^-377 = 2^{log2(marks):.0f} at 2^{log2(Qs):.0f}")
Fc = exp(Qc * (a - 1) * 2**-43.5 + Qc * 2**-88.5); k = exp(Qs * 2**-87.4) * 1.0022
power = (511 / 512) * (1 - 1 / a)
for name, pm in (("small set", 0.607), ("large set", 0.546)):
    fac = Fc * k ** (1 - 1 / a) * (1 / (1 - pm)) ** power
    pi3 = 2.0**-254 / (1 - pm) + Qh * Qh * 2.0**-513 + marks
    floor = Fc * (2.0**-200 + exp(Qs * 2**-87.4) * (1.0022 * pi3 ** (511 / 512) + 2.0**-139)) ** (1 - 1 / a)
    chk(name, fac < 2.56 and floor < 2.0**-138.9, f"factor {fac:.3f}, power {power:.5f}, 2^-128 becomes 2^{log2(fac)-128*power:.2f}, additive term 2^{log2(floor):.2f}")
print(f"      in Lean's constants 2^-128 becomes 2^{log2(1.07) + (log2(2.55) - 128) * 511/512:.2f}; for MSIS 2^{log2(1.03) - 128 * 4095/4096:.2f}")
print("all pass" if ok else "FAILED")
