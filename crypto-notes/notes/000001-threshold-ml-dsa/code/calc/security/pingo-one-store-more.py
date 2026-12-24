"""Pingo on a ramp with turns, beside f + 1 stores: releases after which the rests give the key (proofs/pingo.md, limit 1).

Run: python3 pingo-one-store-more.py   (about a minute)
The model is that of randomness-pingo-rests.py at 9 of 13 with seven active: one coefficient of the second part, whole matrices. Five stores open each pool
of a set that holds them. A release reads the rest of each honest active signer, whose direction is known, and the estimated part at the rate of no test.
A count is the least number of releases at which the Gaussian posterior of the hidden sum has a deviation of 0.12, so that rounding gives the key.
Part 2 reads the same rate on the other rows of Table 5 whose key outlasts f + 1 stores, at the longest rest. With T' = f + 1 these stores hold all seeds.
Part 3 does the same on Gaussian teams, where a rest is a piece of variance 1 / (T' - f), for the stores of f + 1 active signers. A recording shows their cells,
and their stores open their responses, so only the honest nonces are noise. Parts 2 and 3 use neither the public key nor known pieces, so they are upper bounds.
Control: with all nine signers active the rests leave the hidden sum open, and the count is that of no test.
"""
from itertools import combinations
from math import log2, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

space = {}
exec((Path(__file__).absolute().parent / "randomness-pingo-rests.py").read_text().split("show = ")[0], space)
Model, ROWS, GOAL = space["Model"], space["ROWS"], space["GOAL"]


def counts(row, C):
    """Releases on one signer set with equal turns (the best set), on all open sets alike, and at the best split among their active sets."""
    m = Model(row[:2] + (len(C),) + row[3:], C)
    signers = [sorted(m.C | set(x)) for x in combinations(set(range(m.N)) - m.C, m.T - len(C))]
    turns = [[frozenset((S + S)[b:b + m.a]) for b in range(m.T)] for S in signers]
    info = {}
    for A in {A for x in turns for A in x}:
        noise = m.d2 * sqrt(len(A - m.C) / m.a)
        rows = [(m.share(i, A) - m.part(i, A)) * 16 / (noise * m.kappa) for i in A - m.C] + [sum(m.part(i, A) for i in A - m.C) * 7 / noise]
        info[A] = np.array(rows).T @ np.array(rows)
    root = 1.475 * np.sqrt(m.prior)

    def count(mean):
        value, basis = np.linalg.eigh(mean * np.outer(root, root))
        value, g = np.maximum(value, 0), basis.T @ (m.goal * root)
        left = lambda x: (g * g / (1 + 2**x * value)).sum() - GOAL**2
        x = brentq(left, 0, 60) if left(60) < 0 else np.inf
        return x, root * (basis @ (g / (1 + 2**min(x, 60) * value)))

    sets, each = sorted(info, key=sorted), [sum(info[A] for A in x) / m.T for x in turns]
    stack, t = np.array([info[A] for A in sets]), np.full(len(sets), 1 / len(sets))
    for _ in range(150):  # the multiplicative rule for the shares of an optimal design
        best, u = count(np.tensordot(t, stack, 1))
        t = t * np.sqrt(stack @ u @ u)
        t /= t.sum()
    return min(count(x)[0] for x in each), count(sum(each) / len(each))[0], best


show = lambda x: f"2^{min(x):.1f} to 2^{max(x):.1f}"
turn = lambda C: min(tuple(sorted((s * (c - o)) % 13 for c in C)) for o in C for s in (1, -1))
found = [counts(ROWS[6], C) for C in sorted({turn(C) for C in combinations(range(13), 5)})]
one, alike, best = zip(*found)
print(f"9 of 13, seven active, {len(found)} placings of five stores | one set {show(one)} | all open sets alike {show(alike)} | best split {show(best)}")
print(f"   in millions of releases: all open sets alike {2**min(alike) / 1e6:.2f} to {2**max(alike) / 1e6:.2f}; best split {min(2**x for x in best) / 1e6:.2f}")
nine = counts(ROWS[7], range(5))
print(f"control, 9 of 13 with nine active | one set 2^{nine[0]:.1f} | all open sets alike 2^{nine[1]:.1f} | best split 2^{nine[2]:.1f}")
assert max(alike) < 21 and min(nine) > 27


def unit(stock, a, var, d1, d2, bits=10):
    """The square of noise times kappa / 16, for one honest signer among a active ones."""
    (r1, r2), v1, v2 = (20 / 3, 20 / 3) if stock else (7.2**2, 1.475**2), d1**2 // a, d2**2 // a - 5592406 / 4**(bits - 10)
    return d2**2 / a * var * (5 * r1 / v1 + 6 * r2 / v2) / (1 - max(32 * 1183**2 / v1, 1200**2 / v2))


both = lambda h, u: f"{h}: {h * u / 0.1**2:,.0f}; {h * h * u / GOAL**2:,.0f}"
print("2. row | honest active signers | releases for one rest within 0.1; for the sum of the honest rests within 0.12, which is the key on a covering")
for name, a, honest, var, d1, d2 in (("ramp 5 of 7", 5, (2,), 0.365, 115000, 20250), ("ramp 7 of 10", 7, (3,), 0.290, 115000, 20250), ("ramp 9 of 13, seven active", 7, (2, 4), 0.537, 117500, 20750),
                                     ("ramp 9 of 13", 9, (4,), 0.238, 117500, 20500), ("ramp 13 of 19", 13, (6,), 0.175, 117500, 21250), ("ramp 17 of 25", 17, (8,), 0.139, 117500, 21750),
                                     ("covering 7 of 10", 7, (3,), 0.570, 107500, 22250), ("covering 9 of 13", 9, (4,), 0.665, 112500, 23250),
                                     ("control: stock pieces, one copied signer, measured 6,000", 3, (1,), 2.111, 107500, 21750)):
    print(f"   {name} | " + " | ".join(both(h, unit(not name.startswith("ramp"), a, var, d1, d2)) for h in honest))
print("3. row on Gaussian teams | T' - f - 1 honest active signers | the same two counts; the sum is the key")
for table, rows in (("proofs/glaze-helpers-whole.md, Table 3", (("6 teams", 6, 4, 1 / 2, 115000, 20350, 10), ("9 teams", 9, 6, 1 / 3, 115000, 20750, 10), ("12 teams", 12, 8, 1 / 4, 117500, 21000, 10),
                                                                ("dealt, 25 of one", 25, 12, 1 / 13, 115000, 22250, 10), ("dealt, 25 of one, 11 bits", 25, 12, 1 / 13, 120000, 21250, 11))),
                    ("proofs/pingo-wider-check.md", (("9 of one", 9, 4, 1 / 5, 115000, 20500, 10), ("13 of one", 13, 6, 1 / 7, 115000, 21000, 10), ("17 of one", 17, 8, 1 / 9, 117500, 20750, 11),
                                                              ("6 teams", 6, 4, 1 / 2, 115000, 20500, 10), ("9 teams", 9, 6, 1 / 3, 115000, 20750, 10), ("12 teams", 12, 8, 1 / 4, 117500, 21000, 10),
                                                              ("dealt, 21 of one", 21, 10, 1 / 11, 117500, 21500, 11), ("dealt, 25 of one", 25, 12, 1 / 13, 120000, 21750, 11), ("dealt, 33 of one", 33, 16, 1 / 17, 120000, 21750, 11),
                                                              ("dealt, 20 pairs", 20, 12, 1 / 8, 117500, 21500, 11), ("dealt, 25 pairs", 25, 16, 1 / 9, 122500, 21500, 11)))):
    print("   " + table)
    for name, a, f, var, d1, d2, bits in rows:
        print(f"   {name} | " + both(a - f - 1, unit(False, a, var, d1, d2, bits)))
