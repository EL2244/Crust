"""The search that gives _ramp_groups.json, the variances and weights of the keys.

Run: python3 ramp_groups_search.py   (about a minute on four cores)

Two steps take turns 400 times, in 60 digits, from equal shares of the budget. Given the variances, a linear system gives the
weights with the shortest rest under the identity. Given the weights, each size of set takes a share in proportion to the root of
its count of inner copies times its sum of squared weights, and at least 2e-4. Then the variances are raised by 0.05% and rounded
up to four digits, and the weights for j >= 2 are rounded to 2^-40. The search reads T, N, f and h of a row and nothing else of the file.
Controls: with no turn the search misses the file and its rest is longer, and one weight moved by 2^-40 is seen.
"""
from multiprocessing import Pool

from mpmath import mp

from _ramp_groups import *
from _shared_keys import RHO, rest_variance

mp.dps = 60


class Shape(Key):
    """The counts of a key, with no variance and no weight."""

    def __init__(self, T, N, f, h):
        self.T, self.N, self.f, self.h, self.X, self.k = T, N, f, h, N - f, N - T
        self.levels, self.us = range(1, self.k + 2), range(self.k + 1)
        self.places = [(z, j) for z in self.levels for j in (range(1, z + 1) if z <= h else (1,)) if self.uses(z, j)]
        self.parts = {x: [self.part(*x, u) for u in self.us] for x in self.places}

    def weights(self, alpha):
        """The weights that meet the identity with the least variance of a rest, by Lagrange's multipliers."""
        M = mp.zeros(len(self.us))
        for (z, j), p in self.parts.items():
            for a in self.us:
                for b in self.us:
                    M[a, b] += mp.mpf(p[a] * p[b]) / (alpha[z] * self.uses(z, j))
        m = mp.lu_solve(M, mp.matrix([mp.mpf(1) / (self.X - u) for u in self.us]))
        return {(z, j): mp.fdot(m, p) / (alpha[z] * self.uses(z, j)) for (z, j), p in self.parts.items()}


def search(job):
    """(variances, weights for j >= 2 in units of 2^-40, variance of a rest before the weights are rounded)."""
    *row, turns = job
    K = Shape(*row)
    share = {z: mp.mpf(1) / len(K.levels) for z in K.levels}
    for _ in range(turns):
        w = K.weights({z: K.inner(z) / share[z] for z in K.levels})
        root = {z: mp.sqrt(K.inner(z) * sum(y * y * K.uses(*x) for x, y in w.items() if x[0] == z)) for z in K.levels}
        share = {z: max(root[z] / sum(root.values()), 2e-4) for z in root}
        share = {z: share[z] / sum(share.values()) for z in share}
    up = lambda x, step: int(mp.ceil(x * step.denominator / step.numerator)) * step
    alpha = [up(x, Fr(10)**(int(mp.floor(mp.log10(x))) - 3)) for x in (1.0005 * K.inner(z) / share[z] for z in K.levels)]
    real = {z: mp.mpf(a.numerator) / a.denominator for z, a in zip(K.levels, alpha)}
    w = K.weights(real)
    return alpha, {f"{z} {j}": int(mp.nint(y * 2**40)) for (z, j), y in w.items() if j > 1}, float(sum(y * y * real[z] * K.uses(z, j) for (z, j), y in w.items()))


if __name__ == "__main__":
    rows = [tuple(map(int, x.split())) for x in TABLE]
    with Pool(4) as pool:
        *found, idle = pool.map(search, [(*x, 400) for x in rows] + [(17, 25, 8, 5, 0)], 1)
    same = lambda got, row: got[0] == list(map(Fr, row["alpha"])) and got[1] == row["gamma"]
    print("1. T of N, f, h | variances and weights for j >= 2 found; equal to those of the file | variance of a rest: found; on the file's row in exact fractions")
    for x, got, row in zip(rows, found, TABLE.values()):
        print(f"   {x[0]} of {x[1]}, {x[2]}, {x[3]} | {len(got[0])} and {len(got[1])}; {'all' if same(got, row) else 'not all'} | {got[2]:.5f}; {float(Key(*x).variance()):.5f}")
    top = [(x, got[2], float(rest_variance(x[1], x[0])[0] / RHO[0])) for x, got in zip(rows, found) if x[3] == x[1] - x[0] + 1]
    print("2. At h = N - T + 1, beside the rest of the base's key (proofs/pingo-keys.md, by _shared_keys.py): " + "; ".join(f"{x[0]} of {x[1]}: {v:.5f}, {b:.5f}, {100 * (v / b - 1):+.2f}%" for x, v, b in top))
    row = TABLE["17 25 8 5"]
    moved = same(found[rows.index((17, 25, 8, 5))], {**row, "gamma": {**row["gamma"], "5 5": row["gamma"]["5 5"] + 1}})
    print(f"controls at 17 of 25, h = 5: with no turn the file is met: {same(idle, row)}, and the rest has {idle[2]:.4f}; with one weight moved it is met: {moved}")
    fine = all(map(same, found, TABLE.values())) and len(top) == 2 and all(abs(v / b - 1) < 1e-3 for _, v, b in top)
    print("all checks and controls hold" if fine and not same(idle, row) and idle[2] > 1.1 * float(Key(17, 25, 8, 5).variance()) and not moved else "FAILED")
