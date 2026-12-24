"""Search for strong tests on A_5, A_6 and A_7, and compare them with Theorem 1.

The product is the plain one, s_B ... s_1. The distance is the largest value of
E[h (F_B - P)] over distinguishers h with values in {0, 1}. This is linear in h
and in each test, so we improve one of them at a time until nothing changes.
Each figure is reached by explicit tests, and so is a lower bound on the best.
"""

from itertools import combinations, permutations

import numpy as np


class Alternating:
    def __init__(self, n):
        even = [p for p in permutations(range(n)) if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
        self.n, self.size, self.perms = n, len(even), np.array(even)
        weights = n ** np.arange(n)
        index = np.zeros(n**n, dtype=np.intp)
        index[self.perms @ weights] = np.arange(self.size)
        inverses = np.argsort(self.perms, axis=1)
        self.inv = index[inverses @ weights]
        # quotient[x, y] is the index of x y^-1
        self.quotient = np.array([index[x[inverses] @ weights] for x in self.perms])

    def conv(self, f, g):
        rows = range(0, self.size, 60)
        return np.concatenate([f[self.quotient[i : i + 60]] @ g for i in rows]) / self.size


def distance(G, tests):
    """The distance for these tests, and the centered density F_B - P."""
    F = tests[0]
    for f in tests[1:]:
        F = G.conv(f, F)
    F = F - F.mean()
    return np.abs(F).mean() / 2, F


def improve(G, tests):
    best = 0.0
    while True:
        delta, F = distance(G, tests)
        if delta <= best * (1 + 1e-9):
            return best
        best = delta
        prefix = [tests[0]]
        for f in tests[1:-1]:
            prefix.append(G.conv(f, prefix[-1]))
        h = (F > 1e-14) * 1.0
        h -= h.mean()
        for t in range(len(tests) - 1, 0, -1):
            tests[t] = (G.conv(h, prefix[t - 1][G.inv]) > 1e-14) * 1.0
            h = G.conv(tests[t][G.inv], h)
        tests[0] = (h > 1e-14) * 1.0


def start(G, rng, structured):
    """A random half of the group, or the better half under random scores for the pairs (i, s(i))."""
    if structured:
        score = rng.normal(size=(G.n, G.n))[np.arange(G.n), G.perms].sum(axis=1)
    else:
        score = rng.normal(size=G.size)
    return (score > np.median(score)) * 1.0


print("group  B  starts  distance  over the bound  over the formula with n-1 for D")
for n, D, starts in [(5, 3, 400), (6, 5, 400), (7, 6, 24)]:
    G = Alternating(n)
    for B in (2, 3, 4):
        rng = np.random.default_rng(10 * n + B)
        delta = max(improve(G, [start(G, rng, k % 2 == 0) for _ in range(B)]) for k in range(starts))
        ratio = lambda d: delta * 2 ** (B + 1) * d ** ((B - 1) / 2)
        print(f"A_{n}    {B}  {starts:6}  {delta:.6f}  {ratio(D):14.3f}  {ratio(n - 1):8.3f}", flush=True)
