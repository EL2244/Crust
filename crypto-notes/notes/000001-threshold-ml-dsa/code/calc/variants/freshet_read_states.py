"""Freshet: the level of the key after f + 1 holdings are read, over all sets of points, for N up to 13, and on one set at 25.

Run: python3 freshet_read_states.py

A polynomial of degree f + nu - 1 holds nu short values in its slots, so f + 1 points give one linear relation modulo q on them.
The relation is a hint in the sense of Dachman-Soled, Ducas, Gong and Rossi (ePrint 2020/292, section 4): the values lie in a
known coset of a lattice of determinant q. Directions of its reduced basis drop out, longest first, while all roundings together
are right with chance 1/2 or more. The others stay as unknowns of smaller width, and the price is core-SVP. Other attacks can
only lower it.
"""
import importlib
import os
import sys
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import erf, log2, prod, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
coresvp = importlib.import_module("_coresvp")
Q, NEW, NONCE = 8380417, (90.5, 40.5), (8000, 2142)  # widths of one key lot and of one nonce lot
USED = tuple((1 / s ** 2 + 49 * 1024 / y ** 2) ** -0.5 for s, y in zip(NEW, NONCE))  # what 1,024 responses leave in the mean
KEPT = (26, 7.5)  # what Table 1 of the proof leaves after the budget
dot = lambda a, b: sum(x * y for x, y in zip(a, b))


def orthogonal(basis):
    out = []
    for b in basis:
        v = list(map(Fraction, b))
        for u in out:
            m = dot(b, u) / dot(u, u)
            v = [x - m * y for x, y in zip(v, u)]
        out.append(v)
    return out


def lll(basis):
    k = 1
    while k < len(basis):
        star = orthogonal(basis)
        for j in reversed(range(k)):
            m = round(dot(basis[k], star[j]) / dot(star[j], star[j]))
            basis[k] = [x - m * y for x, y in zip(basis[k], basis[j])]
        mu = dot(basis[k], star[k - 1]) / dot(star[k - 1], star[k - 1])
        if dot(star[k], star[k]) >= (Fraction(99, 100) - mu * mu) * dot(star[k - 1], star[k - 1]):
            k += 1
        else:
            basis[k - 1], basis[k], k = basis[k], basis[k - 1], max(1, k - 1)
    return [sqrt(dot(v, v)) for v in orthogonal(basis)]


@cache
def steps(points, nu):
    """For each group of ring elements on one polynomial, the Gram-Schmidt lengths of the lattice of the relation."""
    slots = range(-1, -nu - 1, -1)
    a = [pow(prod(s - p for p in (*slots, *points) if p != s), -1, Q) for s in slots]
    out = []
    for first in range(0, 5, nu):
        k = min(nu, 5 - first)  # slots past the fifth element hold zero
        out.append(lll([[Q] + [0] * (k - 1)] + [[-a[i] * pow(a[0], -1, Q) % Q] + [int(j == i) for j in range(1, k)] for i in range(1, k)]))
    return out


def instance(groups, w1, w2):
    groups, chance = list(map(list, groups)), 1.0
    while any(groups):
        longest = max(filter(None, groups), key=lambda g: g[-1])
        chance *= erf(longest[-1] / (2 * sqrt(2) * w1)) ** 256
        if chance < 0.5:
            break
        longest.pop()
    unknown = [(w1 / x, 256) for g in groups for x in g]
    return 256 * len(unknown), log2(Q), unknown + [(w2, 1536)]


primal = cache(lambda n, lq, widths: coresvp.primal(n, lq, widths)[0])
block = lambda i: primal(i[0], i[1], tuple(i[2])) if i[0] else 0
bits = lambda i: min(x["bits"] for x in coresvp.lwe(*i, "classical").values()) if i[0] else 0.0

print("control, no relation, widths of a stock key: %.1f" % bits(instance([[1.0] * 5], sqrt(20 / 3), sqrt(20 / 3))))
print("control, points 1 and 3 at two slots leave the step (8, 15):", round(steps((1, 3), 2)[0][0], 6))
print("bits of core-SVP over all sets of f + 1 points: least (its set), median, most, and the sets under 50 bits; %.1f is the least that the model prints, and 0 means that rounding gives the key" % (0.292 * coresvp.MIN_BLOCK))
for name, lots in (("f cheaters who dealt and one read", lambda f: 1), ("f + 1 reads", lambda f: f + 1)):
    for when, (w1, w2) in (("after the budget", KEPT), ("after 1,024 views in the mean", USED), ("new key", NEW)):
        print("%s, %s, widths of a lot %.1f and %.1f" % (name, when, w1, w2))
        for n in range(4, 14):
            f = (n - 1) // 3
            nu, wide = 3 if f == 3 else min(5, f + 1), sqrt(lots(f))
            found = sorted((block(i), p, i) for p in combinations(range(1, n + 1), f + 1) for i in [instance(steps(p, nu), w1 * wide, w2 * wide)])
            print("   N = %d, %d sets: %.0f %s, %.0f, %.0f, %d" % (n, len(found), bits(found[0][2]), found[0][1], bits(found[len(found) // 2][2]), bits(found[-1][2]), sum(0.292 * b < 50 for b, _, _ in found)))
        print("   N = 25, the points 1 to 9: %.0f" % bits(instance(steps(tuple(range(1, 10)), 5), w1 * sqrt(lots(8)), w2 * sqrt(lots(8)))))
