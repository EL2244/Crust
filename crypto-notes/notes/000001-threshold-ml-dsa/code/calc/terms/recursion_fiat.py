"""Figures that are short steps from a stated bound: security/recursion-tree.md and four pages of proofs/lower-bounds.

Run: python3 recursion_fiat.py

Each line gives the computed values, then the figures of the page, and is checked. The part on steering runs the definitions
of bounds/reject-sets.py without its checks, on a wider grid of second widths, and so needs NumPy and SciPy.
"""
import ast
import contextlib
import io
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy
import scipy

seen = []


def check(name, values, printed, up=False, room=1.07):
    """The page rounds down, or up: each printed figure lies on that side of the value, within the factor room."""
    holds = all(1 <= (p / v if up else v / p) < room for v, p in zip(values, printed))
    seen.append(holds)
    print(("ok   " if holds else "FAIL ") + name + ": " + ", ".join(f"{v:.4g}" for v in values) + " | page: " + ", ".join(f"{p:,}" for p in printed))


def claim(name, holds):
    seen.append(holds)
    print(("ok   " if holds else "FAIL ") + name)


print("security/recursion-tree.md, Lemma T1 on a permutation, in exact fractions, from the terms of Theorem G1 in recursion-inner-game.md")
two = lambda e: Fraction(2) ** e
claim("the terms in Q^2: 2^-447 + 2^-507 < 161 2^-449", two(-447) + two(-507) < 161 * two(-449))
ratio = 2 * two(150) * two(17) * two(-507) / two(-218)
claim("starting states over rounds, 2^150 salts and 2^17 states: 2^-121", ratio == two(-121))
claim("with the factor in front: (1 + 2^-1000)(1 + 2^-121) < 1 + 2^-120", (1 + two(-1000)) * (1 + ratio) < 1 + two(-120))

# The theorem of reject-gauss.md at the widths 124,000 and 24,500, the hard pair (1.41, 6.3) and the weights 11/28, 17/28.
B0 = math.sqrt(49 * (1280 * 6.3 ** 2 / 124000 ** 2 + 1536 * 1.41 ** 2 / 24500 ** 2))
GAMMA = (1 - 98 * 11 / 28 / 1280) ** (11 / 28) * (1 - 98 * 17 / 28 / 1536) ** (17 / 28)
CUTS = [k / 200 for k in range(1000, 2800)]
V = lambda k: (k + 1 / k) * math.sqrt(2 * math.pi) * math.exp(k * k / 2)
kappa = lambda k, t: min(2, (k + k / (k * k + 2)) * math.sqrt(GAMMA * t) * B0)
Q = 2.0 ** 64


def attempts(t, eps, gamma=0.0):
    """The least attempts on free inputs at the error eps, with key parts of chance gamma set aside."""
    best = 0.0
    for k in CUTS:
        omega = math.sqrt(V(k) * gamma)
        x = math.sqrt(eps) * (1 + math.sqrt(V(k)) / (1 - omega)) if omega < 1 else 1
        if x < 1:
            best = max(best, -t * math.log((math.exp(-kappa(k, t)) / ((1 - omega) ** 2 * (1 - x)) + gamma) / (1 - x)))
    return math.exp(best)


slope = lambda n: math.log(n) / (17 ** 1.5 * B0)
print(f"b0 = {B0:.5f}, root of Gamma = {math.sqrt(GAMMA):.3f}")
check("reject-gauss.md, error 2^-64, T = 9, 13, 17 (its table)", [attempts(t, 1 / Q) for t in (9, 13, 17)], (66, 1500, 60000))
check("reject-gauss.md, error 2^-127, T = 9, 13, 17", [attempts(t, 2.0 ** -127) for t in (9, 13, 17)], (660, 81000, 22000000))

print("reject-gap.md, section 2, a statistical term beside a budget of 192 ln 2 nats, T = 17")
D = 192 * math.log(2)
both = (math.sqrt(2) + math.sqrt(D)) ** 2
check("error after Minkowski's inequality, times 2^64", [both], (168,), up=True, room=1.01)
check("count at that error", [attempts(17, both / Q)], (24700,), room=1.01)
aside = [attempts(17, D / Q, 2.0 ** -64), attempts(17, both / Q, 2.0 ** -64), attempts(17, D / Q, 2.0 ** -50), attempts(17, D / Q, 2.0 ** -40)]
check("key parts set aside: 2^-64, 2^-64 with both terms, 2^-50, 2^-40", aside, (25000, 24100, 10000, 2300), room=1.03)
check("slopes: 2^-64 with both terms, 2^-40", [slope(aside[1]), slope(aside[3])], (7.09, 5.46), room=1.002)

print("reject-kept.md, after Theorem 1: the D at which the bounds end, at omega = 0 and error 2^-64, T = 9, 13, 17")


def root(t, power, factor):
    """The T-th root of the largest (1 - T x)^power / (factor B) over the cut-offs, with B at D = 1."""
    xs = ((k, math.sqrt(1 / Q) * (1 + math.sqrt(V(k)))) for k in CUTS)
    return math.exp(max(kappa(k, t) + math.log1p(-x) + (power * math.log1p(-t * x) - math.log(factor)) / t for k, x in xs if t * x < 1))


check("mean length under one attempt", [root(t, 2, 2) for t in (9, 13, 17)], (1.47, 1.66, 1.82), up=True, room=1.007)
check("theorem vacuous", [root(t, 1, 1) for t in (9, 13, 17)], (1.60, 1.76, 1.92), up=True, room=1.007)
ends = [1 / (1 - n ** (-1 / 17)) for n in (60900, 132000)]      # rows (a) and (c) of reject-gap.md
claim("D for a piece refused once, at equal pass rates of the bound and of the plain cut: " + ", ".join(f"{d:.1f}" for d in ends) + " | page: close to 2",
      all(abs(d - 2) < 0.1 for d in ends))

print("reject-sets.md, section 3, one of k offsets: 2^44 attempts, D = 1, both widths free")
bounds = Path(__file__).resolve().parent.parent / "bounds"
sys.path.insert(0, str(bounds))
body = ast.parse((bounds / "reject-sets.py").read_text()).body
body = body[:1 + next(i for i, n in enumerate(body) if getattr(n, "name", "") == "anyset")]
s = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(ast.Module([n for n in body if not isinstance(n, (ast.Expr, ast.For))], []), "reject-sets.py", "exec"), s)
s["LINES"] += [s["tangent"](m, c) for m, c in ((98, 39000), (100, 40000), (103, 41000), (105, 42000), (108, 43000), (110, 44000), (113, 45000), (115, 46000))]
hinted = {w: s["refused_hints"](w) for w in range(24000, 50000, 50)}
front = s["front_of"]([((a, b), s["refused_z"](a) * h) for a in range(130000, 200000, 250) for b, h in hinted.items()])
least = lambda bound, k: s["least"](lambda w: s["at_line"](lambda q, d: bound(w, q, d), 1), [(r / k, w) for r, w in front])
sets = {k: least(lambda w, q, d: s["anyset"](w, d / q), k) for k in (1, 2, 3, 8, 4096)}
check("Table 2, second row, k = 1, 8, 4,096", [sets[k] for k in (1, 8, 4096)], (1900, 1500, 800))
check("MB at 1.92 kB an attempt, for 1,500 and 800", [1500 * 1.92e-3, 800 * 1.92e-3], (2.8, 1.5))
claim("MB at k = 2 and 3: " + ", ".join(f"{sets[k] * 1.92e-3:.1f}" for k in (2, 3)) + ", over and under the 3.4 of moulin-unaided.md", sets[2] * 1.92e-3 > 3.4 > sets[3] * 1.92e-3)
for name, honest in (("free inputs", False), ("messages alone", True)):
    check(f"Table 1, {name}, k = 1, 8, 4,096", [least(lambda w, q, d: s["fixed"](w, q, d, 0, honest), k) for k in (1, 8, 4096)], (340, 250, 140))

print(f"\n{sum(seen)} of {len(seen)} checks hold")
sys.exit(0 if all(seen) else 1)
