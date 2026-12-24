"""Theorem 10: a table of scores for the views of a slot, found by linear programming and checked in integers.

    g++ -O2 -std=c++17 -o slot_types slot_types.cpp && ./slot_types 5 > types.txt
    python3 four_parties.py types.txt            # checks scores.txt
    python3 four_parties.py types.txt search     # writes scores.txt first
"""
import os
import random
import sys
from itertools import product
from math import gcd
import numpy as np

if len(sys.argv) < 2:
    sys.exit(__doc__)
SCORES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "scores.txt")
D = 10000  # a score of 1
lines = open(sys.argv[1]).read().split("\n")
K, relations, vectors, longest, hyperplanes, count, _ = map(int, lines[0].split())
names = lines[1:1 + count]
slots = np.array([x.split() for x in lines[1 + count:] if x], dtype=np.int64)
views, zero_sum = slots[:, :4], slots[:, 4] == 1
ZERO, LONE = names.index("z 0 0 0"), names.index("d -1 0 0")

if len(sys.argv) > 2:
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, vstack
    A = coo_matrix((np.ones(views.size), (np.repeat(np.arange(len(views)), 4), views.ravel()))).tocsr()
    cost = np.zeros(count)
    cost[LONE], cost[ZERO] = 3, 1
    margin = 2 / D  # rounding moves a sum of four scores by at most this
    x = linprog(cost, A_ub=vstack([A, -A[zero_sum]]),
                b_ub=np.r_[np.full(len(views), 1 - margin), np.full(zero_sum.sum(), -margin)],
                bounds=(-3, 3), method="highs-ipm").x
    with open(SCORES, "w") as f:
        f.writelines(f"{n} {round(v * D)}\n" for n, v in zip(names, x))

table = dict(x.rsplit(" ", 1) for x in open(SCORES).read().split("\n") if x)
score = np.array([int(table[n]) for n in names], dtype=np.int64)
total = score[views].sum(axis=1)
lone = 3 * score[LONE] + score[ZERO]
print(f"interval {K}: {relations} relations, {vectors} vectors, squared length at most {longest}, minors at most {longest ** 2}")
print(f"{hyperplanes} hyperplanes up to symmetry, {count} types of view, {len(slots)} types of slot")
print(f"scores in units of 1/{D}: views from {score.min()} to {score.max()}; slots at most {total.max()};",
      f"slots with sum zero at least {total[zero_sum].min()}; lone slots {lone}")
assert total.max() <= D and total[zero_sum].min() >= 0 and 4 * lone + 19 * D < 0
print(f"L >= {4 * (D - lone) / D} (1 - rho) - {4 * (score.max() - score.min()) / D} L epsilon")

# A second reading, from the definitions: random slots with coefficients in Z^r, scored directly.
R = [v for v in product(range(-K, K + 1), repeat=3) if gcd(*v) == 1 and max(*v, 0) - min(*v, 0) <= K and v > (0, 0, 0)]
placed = list({v[:h] + (0,) + v[h:] for v in R for h in range(4)} | {(1, 1, 1, 1)})
Rm = np.array(R)


def name(kind, v):
    return kind + " %d %d %d" % min(tuple(sorted(v)), tuple(sorted(-x for x in v)))


def view_type(c):
    """c is a 3 by r integer matrix: the coefficients of three parties."""
    held = [tuple(v) for v in Rm[~(Rm @ c).any(axis=1)]]
    if len(held) < 2:
        return name("r", held[0]) if held else "0 0 0 0"
    if len(held) == len(R):
        return "z 0 0 0"
    d = np.cross(held[0], held[1])
    return name("d", tuple(int(x) for x in d // gcd(*d)))


def kernel(rows):
    from sympy import Matrix, ilcm
    basis = Matrix(rows).nullspace()
    return np.array([[int(x) for x in b * ilcm(*[y.q for y in b], 1)] for b in basis], dtype=np.int64).T


random.seed(1)
listed = {tuple(s) for s in slots.tolist()}
index = {n: i for i, n in enumerate(names)}
for trial in range(20000):
    rows = random.sample(placed, random.choice((1, 2, 3, 3))) if trial % 2 else random.sample(placed, 2) + [(1, 1, 1, 1)]
    c = kernel(rows)
    t = sorted(index[view_type(np.delete(c, h, axis=0))] for h in range(4))
    assert (*t, int(not c.sum(axis=0).any())) in listed
print("20000 random slots, typed from the definitions, are all on the list")
