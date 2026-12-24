"""Nunatak on oblivious transfer beside a false share: from bounds near the ends of a window to a polynomial of s2 (proofs/nunatak-ot.md, the coin for chi).

Run: python3 attacks-transfers-edge-bounds.py   (about a minute on four cores)

Each bound from a release says that v + 16 (c s2)_i lies in [0, q), for a known v within 480 of an end.
Here such bounds are drawn for one polynomial, with a uniform hidden value and true challenges, and solved by a linear program and a local search.
Beside a true share no passing value lies so near an end.
"""
import multiprocessing
import sys

import numpy as np
from scipy.optimize import linprog


def solve(count, seed):
    r = np.random.default_rng(seed); s = r.integers(-4, 5, 256); n = 12 * count
    c = np.zeros((n, 256)); np.put_along_axis(c, r.random((n, 256)).argsort(1)[:, :49], r.choice([-1., 1.], (n, 49)), 1)
    side, inside = r.choice([-1, 1], n), r.integers(0, 3680, n)      # the end, and how far inside the window the hidden value lies
    seen = inside - 16 * side * (c @ s); keep = np.nonzero(np.abs(seen) <= 480)[0][:count]; A, b = -side[keep, None] * c[keep], seen[keep] // 16
    x = np.rint(linprog(np.r_[np.zeros(256), -1], A_ub=np.c_[A, np.ones(count)], b_ub=b + 0.5, bounds=[(-4, 4)] * 256 + [(None, None)], method="highs-ipm").x[:256])
    while (now := np.maximum(A @ x - b, 0).sum()) > 0:
        tries = np.array([np.where(np.abs(x + d) > 4, np.inf, np.maximum((A @ x - b)[:, None] + d * A, 0).sum(0)) for d in (-1, 1)]); d, j = np.unravel_index(tries.argmin(), tries.shape)
        if tries[d, j] >= now: break
        x[j] += 2 * d - 1
    return int((x == s).sum())


if __name__ == "__main__":
    with multiprocessing.Pool(4) as pool:
        got = pool.starmap(solve, [(k, seed) for k in (4000, 5500, 7000) for seed in range(6)])
    for i, k in enumerate((4000, 5500, 7000)):
        print(f"{k:,} bounds a polynomial, six polynomials: coefficients right of 256: {got[6 * i:6 * i + 6]}")
    sys.exit(not (got[6:] == [256] * 12 and max(got[:6]) < 256))
