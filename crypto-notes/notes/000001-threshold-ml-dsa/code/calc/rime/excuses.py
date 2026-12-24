"""The rule for excuses in the open form, beside the bound on any such rule.

p = 1/M is the chance to respond, phi the chance that no excuse exists, and delta = 2^-4 / K the chance to abstain.
The bound: phi Q(kappa sqrt(1 + lam) - b) <= p Q(kappa) + delta + 2 eps for all kappa >= nu0 + 1/2, with eps = 2^-64.
Run: python3 excuses.py
"""
import math
from _table import LEVEL, control, lines

Q = lambda x: math.erfc(x / math.sqrt(2)) / 2


def bound(b2, lam, p, delta):
    b, first = math.sqrt((b2 - lam * (1 + lam)) / (1 + lam)), math.sqrt(b2) + 0.5
    return min((Q(k) + (delta + 2**-63) / p) / Q(k * math.sqrt(1 + lam) - b) for k in (first + i / 200 for i in range(2500)))


def places(x, level=65):
    t, n, K, par = x[0], x[1], x[4], LEVEL[level]
    v1, v2 = (x[2] / 256, x[3] / 256) if x[2] else (par["eta"] * (par["eta"] + 1) / 3,) * 2
    for r in range(4):
        V, lnMZ, nom, nb, qb, phi = x[8 + 6 * r:14 + 6 * r]
        if V:
            pieces, M = math.comb(n - 1 - r, t - 1 - r) if n > t else 1, math.exp(lnMZ / (64 * V))
            b2 = par["tau"] * pieces * 256 * (par["l"] * v1 / 32 + par["k"] * v2) / V
            yield M, phi / 2**16, b2, par["tau"]**2 * pieces * max(v1 / 32, v2) / V, 2**-4 / K


print("T of N, place | M | level phi | phi / p of the rule | bound | gap")
gaps = []
for x in lines("OPEN_65"):
    for r, (M, phi, b2, lam, delta) in enumerate(places(x)):
        top = bound(b2, lam, 1 / M, delta)
        assert phi * M <= top
        gap = f"{100 * (1 - phi * M / top):.1f}%" if top < 1 else "no bound below 1"
        gaps += [1 - phi * M / top] * (top < 1)
        print(f"{x[0]} of {x[1]}, {r + 1} | {M:.3f} | {phi:.3f} | {phi * M:.3f} | {min(top, 1):.3f} | {gap}")
print(f"gap from {100 * min(gaps):.1f}% to {100 * max(gaps):.1f}% on {len(gaps)} places")
M, phi, b2, lam, delta = next(places(next(x for x in lines("OPEN_65") if x[:2] == [3, 5])))
print("with rarer abstention at 3 of 5, place 1:", ", ".join(f"{bound(b2, lam, 1 / M, delta * 2**(4 - e)):.2f} at 2^-{e} a session" for e in (4, 10, 70)))
control("a rule with phi / p = 0.999 lies above the bound", 0.999 > bound(b2, lam, 1 / M, delta))
