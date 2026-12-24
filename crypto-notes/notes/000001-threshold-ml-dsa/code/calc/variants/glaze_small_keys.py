#!/usr/bin/env python3
"""How often a key fails the key check on the rows of Table 3e of proofs/glaze.md.
Run: python3 glaze_small_keys.py   (from code/calc/variants; needs numpy, scipy and numba; about four minutes on four cores)

1. The union bound of glaze_key_check.py, by importance sampling and by splitting, with normal coefficients.
2. At N = T a rest is one piece, whose coefficients of deviation 1.0 and 0.663 are far from normal. So rests are drawn from
   the discrete Gaussians themselves and checked at the row's B. Control: the same draws at a lower B fail more often.
3. Whole keys at 5 of 7 on integers, with every rest of each size checked at its row. Control: a lower B.
"""
import os
from math import comb, log2, sqrt
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"  # four workers, each on one core
import numpy as np
from scipy import fft

import _glaze_key_check as kc
import _glaze_rows as rows
from glaze_key_check import GOAL, call, line, near, rests

TABLE, LOWER = rows.TABLE_3E, 0.97


def pieces(job):
    """The counts of pieces that fail at the row's B and at a lower one, and the mean squares of the two parts."""
    row, seed, count = job
    rng, hits, squares = np.random.default_rng(seed), np.zeros(2, int), np.zeros(2)
    for _ in range(count // 2000):
        gamma = np.zeros((2000, 128))
        for j in range(row.fmt.l + row.fmt.k):
            part = int(j >= row.fmt.l)
            x = kc.gaussian(rng, (row.widths[part] / 1000) ** 2, 2000).astype(float)
            squares[part] += (x * x).sum() / (count * row.sizes[part])
            gamma += np.abs(fft.ifft((x[:, :128] + 1j * x[:, 128:]) * kc.TWIST, norm="forward")) ** 2 / float(row.draw_variances[part])
        need = kc.both(kc.check(gamma, row))
        hits += [(need > row.big_b ** 2).sum(), (need > (LOWER * row.big_b) ** 2).sum()]
    return hits, squares


def keys(job):
    """For each seed, whether a key at 5 of 7 fails at the B of one size, and at a lower one."""
    row, count = job
    key, out = kc.Key(row, False), []
    for seed in range(count):
        need = kc.both(kc.check(key.gammas(seed)[0], row)).max()
        out.append((need > row.big_b ** 2, need > (LOWER * row.big_b) ** 2))
    return np.array(out)


def main():
    alone, groups, count, drawn = [r for r in TABLE if r.n == r.t], [r for r in TABLE if r.n > r.t], 100000, 2000
    jobs = [(line, r) for r in TABLE] + [(pieces, (r, s, count)) for r in alone for s in (1, 2)] + [(keys, (r, drawn)) for r in groups]
    with Pool(4) as pool:
        done = pool.map(call, jobs, 1)
    lines, seen, whole = done[:len(TABLE)], done[len(TABLE):len(TABLE) + 2 * len(alone)], done[len(TABLE) + 2 * len(alone):]
    ok, union = True, {}
    print("1. format and key, T of N, signers | rests of a party; of all | variance of a rest | B | union bound on a failed key, by importance"
          " sampling; by splitting | log2 R | least B for 2%")
    for row, (var, split, spread, _, least, (bound, error)) in zip(TABLE, lines):
        union[row] = max(bound, 1e-6)
        shown = "; ".join("%.2g +- %.1g" % x if x[0] >= 1e-6 else "under 1e-06" for x in ((bound, error), (split, spread)))
        ok = ok and (near(bound, error, (split, spread)) or max(bound, split) < 1e-6) and bound + 3 * error <= GOAL
        print("  %s | %d; %d | %.4f | %.4f | %s | %.4f | %.4f" % (row.name, comb(row.n - 1, row.signers - 1), rests(row), var, row.b / 1e4, shown,
                                                              -log2(1 - union[row]), least / 1e4))
    for fmt in (rows.F87, rows.F65):
        total = sum(union[r] for r in groups if r.fmt == fmt)
        print("  %s, 5 of 7, all three sizes under one key | union bound %.2g | log2 R %.4f" % (fmt.name, total, -log2(1 - total)))
        ok = ok and total <= 0.04
    print("2. Pieces from the discrete Gaussians | draws | mean squares | T times the share that fails | model | control, at %.2f B" % LOWER)
    for k, row in enumerate(alone):
        hits, squares = seen[2 * k][0] + seen[2 * k + 1][0], (seen[2 * k][1] + seen[2 * k + 1][1]) / 2
        share, error = row.t * hits[0] / (2 * count), row.t * sqrt(hits[0] + 1) / (2 * count)
        ok = ok and share + 3 * error <= GOAL < row.t * hits[1] / (2 * count)
        print("  %s | %d | %.4f, %.4f | %.4f +- %.4f | %.4f | %.2f" % (row.name, 2 * count, *squares, share, error, union[row], row.t * hits[1] / (2 * count)))
    print("3. Whole keys | keys | keys that fail | union bound times the keys | control, keys that fail at %.2f B" % LOWER)
    for row, x in zip(groups, whole):
        ok = ok and x[:, 0].sum() <= drawn * union[row] + 3 * sqrt(drawn * union[row]) + 1 and x[:, 1].mean() > GOAL
        print("  %s | %d | %d | %.1f | %d" % (row.name, drawn, x[:, 0].sum(), drawn * union[row], x[:, 1].sum()))
    print("all checks and controls hold" if ok else "FAILED")


if __name__ == "__main__":
    main()
