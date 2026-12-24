#!/usr/bin/env python3
"""The key check of proofs/glaze.md over every party of every signer set: how many rests, how often a key fails, and the work.
Run: python3 glaze_key_check.py   (from code/calc/variants; needs numpy, scipy and numba; about nine minutes on four cores)

1. A rest is a fixed combination of independent discrete Gaussians, rounded on the scale of the share, and it is read
   here as normal, with the variance of the rounding added. At the 128 pairs of conjugate roots its Gamma takes
   independent values, and KeyCheck reads nothing else: kappa is rounded, cut to three digits and lifted as in
   code/glaze/core/src/check.rs. The chance that one rest fails comes from importance sampling with exact weights, and
   again from multilevel splitting, with levels from a pilot run and independent runs that give the standard error.
   The two must agree. A union bound over all rests bounds the chance that a key fails, and a dealer who deals until
   a key passes costs the theorem log2 R. The last row is the one that 17 signers of 17 of 25 would need on ML-DSA-65.
2. The cut of kappa: how many rests of a key would leave the three digits, and how many of these then fail.
3. Controls: plain sampling of rests in the ring, and whole keys with integer pieces, noises, weights and rounding, agree
   with the model and not with the model at 1% more variance. (K3) on the values equals (K3) on the integers.
4. All rests of a party by sums over subsets, against the direct sum, and the count of the work.
5. Key generation: bytes, and the growth of the deviations when each party adds a noise.
With the arguments "whole 24" it only draws 24 whole keys at 13 of 19 in each format, a minute of one core each.
"""
import os
import sys
from math import comb, log2, sqrt
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"  # four workers, each on one core
import numpy as np
from scipy import fft

import _glaze_key_check as kc
import _glaze_key_rows as keys
import _glaze_rows as rows

COUNT, MOVES, RUNS, GOAL = 2000, 12, 5, 0.02
TABLE = rows.table_3() + rows.TABLE_3B + [rows.Row(rows.F65, rows.WIDE, 17, 25, 17, 135000, 25500, 1700, 6500, 24, 11)]
rests = lambda row: row.signers * comb(row.n, row.signers)
level = lambda row, b: row._replace(b=b).big_b ** 2


def curve(row, var, score, grid, floor, runs=RUNS):
    """The mean over runs of the chance at each point of the grid, its standard error, and the chance for (K4) alone."""
    model = kc.Model(row, var, score)
    ladder = model.ladder(1, COUNT, MOVES, grid.max(), floor)
    out = [model.run(10 + s, COUNT, MOVES, ladder, grid) for s in range(runs)]
    chance = np.array([x[0] for x in out])
    return chance.mean(0), chance.std(0, ddof=1) / sqrt(runs), np.mean([x[1] for x in out], 0)


def line(row):
    """The union bound at the row's B, and the least B at which it is 2%. The scale of kappa moves with m0."""
    var, n, m0 = kc.variance(row), rests(row), row.derived[0]
    same = lambda m: [b for b in range(row.b - 150, row.b + 31) if row._replace(b=b).derived[0] == m]
    bs = [b for b in same(m0) if b <= row.b + 30]
    model_top = np.array([level(row, b) for b in bs])
    at = bs.index(row.b)
    mean, error, second = curve(row, var, kc.both, model_top[:at + 1], 1e-7 / n)
    if n * mean[at] > GOAL:
        mean, error, second = curve(row, var, kc.both, model_top, 1e-7 / n)
    least = next(b for b, p in zip(bs, mean) if n * p <= GOAL)
    near = bs.index(least)
    share = second[near] / mean[near]
    if least == bs[0]:
        lower = same(m0 - 1)
        other = curve(row._replace(b=lower[-1]), var, kc.both, np.array([level(row, b) for b in lower]), 1e-4 / n, 3)
        fits = [k for k, p in enumerate(other[0]) if n * p <= GOAL]
        if fits:
            least, share = lower[fits[0]], other[2][fits[0]] / other[0][fits[0]]
    return var, n * mean[at], n * error[at], share, least, [n * x for x in kc.weighed(row, var)]


def with_cut(parts):
    """Below 1 while kappa fits its digits with no cut, and above 1 by the square of B that the rest needs after the cut."""
    return np.where(parts[2] > kc.CUT + 0.5, 1 + kc.both(parts), parts[2] / (kc.CUT + 0.5))


def cut(row):
    mean, error, _ = curve(row, kc.variance(row), with_cut, np.array([1.0, 1 + row.big_b ** 2]), 1e-6 / rests(row), 3)
    return rests(row) * mean, rests(row) * error


def plain(job):
    """The share of rests, drawn coefficient by coefficient, that fail at a lower B, beside the model."""
    row, b, count = job
    var, at, rng, hits = kc.variance(row), level(row, b), np.random.default_rng(2), 0
    for _ in range(count // 2000):
        gamma = np.zeros((2000, 128))
        for j in range(row.fmt.l + row.fmt.k):
            part = int(j >= row.fmt.l)
            x = rng.normal(0, kc.deviations(row, var)[part], (2000, 256))
            gamma += np.abs(fft.ifft((x[:, :128] + 1j * x[:, 128:]) * kc.TWIST, norm="forward")) ** 2 / float(row.draw_variances[part])
        hits += (kc.both(kc.check(gamma, row._replace(b=b))) > at).sum()
    model = [curve(row._replace(b=b), v, kc.both, np.array([at]), 1e-9) for v in (var, 1.01 * var)]
    return hits / count, sqrt(hits) / count, [(x[0][0], x[1][0]) for x in model]


def whole(job):
    """For each whole key: the rests that fail at the row's B, those that leave three digits, and the mean square."""
    row, with_u0, seeds = job
    key, out = kc.Key(row, with_u0), []
    for seed in seeds:
        gamma, square = key.gammas(seed)
        parts = np.hstack([kc.check(gamma[k:k + 20000], row) for k in range(0, len(gamma), 20000)])
        out.append(((kc.both(parts) > row.big_b ** 2).sum(), (parts[2] > kc.CUT + 0.5).sum(), square))
    return out


def expected(job):
    row, with_u0 = job
    var = kc.variance(row, with_u0)
    square = sum(n * (1000 * d / w) ** 2 for n, d, w in zip(row.sizes, kc.deviations(row, var), row.widths)) / sum(row.sizes)
    return square, [[rests(row) * x[0] for x in curve(row, v, kc.both, np.array([row.big_b ** 2]), 1e-9)[:2]] for v in (var, 1.01 * var)]


def integers(row):
    """The largest relative gap between (K3) on the values at the roots and on the integers of kappa, over 20 rests."""
    model = kc.Model(row, kc.variance(row), kc.both)
    gamma = (model.weight * model.draw(np.random.default_rng(3), 20)).sum(0)
    scale, worst = row.derived[1] / 2 ** 64, 0.0
    for g, need in zip(gamma, kc.check(gamma, row)[0]):
        target = scale * np.sqrt(g / (1 - float(row.omega2)))
        half = [round(x) for x in target @ kc.COS / 128]
        half = half[:1] + [max(-kc.CUT, min(kc.CUT, x)) for x in half[1:]]
        half[0] += int(np.ceil(max(0, (target * (1 + 1e-9) - kc.BACK @ half).max()))) + 1
        kappa = np.array(half + [0] + [-x for x in half[:0:-1]], object)
        full = np.convolve(kappa, kappa)
        square = [full[t] - (full[t + 256] if t < 255 else 0) for t in range(256)]
        m2 = sum(x * x for x in kappa)
        exact = row.fmt.tau * m2 + row.fmt.spread * sqrt(sum(x * x for x in square) - m2 * m2)
        worst = max(worst, abs(exact / scale ** 2 / need - 1))
    return worst


def transform(row, with_u0):
    """Whether the sums over subsets give the crate's rest for every party and set, and whether a weight moved by one
    unit of 2^-20 still does."""
    key, out = kc.Key(row, with_u0), []
    values, u0 = key.polynomial(np.random.default_rng(4), row.widths[0])
    outside = key.masks[key.start[row.n - row.signers]:key.start[row.n - row.signers + 1]].tolist()
    direct = [[key.direct(i, (1 << row.n) - 1 ^ (x & (1 << i) - 1 | x >> i << i + 1), values, u0) for x in outside] for i in range(row.n)]
    for moved in (0, 2 ** 10):
        key.diff[1, 0] += np.uint64(moved * row.scale)
        out.append(all((key.rests(i, values, u0) == np.array(direct[i], np.int64)).all() for i in range(row.n)))
    return out


def near(seen, error, model):
    return abs(seen - model[0]) < 3 * sqrt(error ** 2 + model[1] ** 2)


def call(job):
    return job[0](job[1])


def main():
    ok = True
    big = [r for r in TABLE[:-1] if rests(r) > 10 ** 5]
    five, nine, thirteen = TABLE[0], TABLE[4], TABLE[6]
    narrow = dict(fmt=rows.F87, widths=rows.NARROW, bits=11)
    keyed = [(five._replace(b=895), False, 1500), (five._replace(dev1=105000, dev2=19250, b=461, **narrow), False, 1500),
             (nine._replace(b=1230), True, 160), (nine._replace(dev1=110000, dev2=20250, b=642, **narrow), True, 160)]
    sampled = [(thirteen, 1460, 200000), (rows.TABLE_3B[2], 850, 200000)]
    jobs = [(whole, (thirteen, True, [s])) for s in (1, 2)] + [(line, r) for r in TABLE] + [(cut, r) for r in big]
    jobs += [(plain, x) for x in sampled] + [(expected, x[:2]) for x in keyed]
    jobs += [(whole, (r, u, range(k, count, 2))) for r, u, count in keyed for k in range(2)]
    with Pool(4) as pool:
        done = pool.map(call, jobs, 1)
    take = lambda k: [done.pop(0) for _ in range(k)]
    large, lines, cuts, plains, expects, wholes = take(2), take(len(TABLE)), take(len(big)), take(2), take(4), take(8)

    print("1. format and key, T of N, signers | rests of a party; of all | variance of a rest | B | union bound on a failed key, by importance"
          " sampling; by splitting | log2 R | test that binds, share of (K4) | least B for 2%")
    union = {}
    for row, (var, split, spread, share, least, (bound, error)) in zip(TABLE, lines):
        union[row] = max(bound, 1e-6)
        shown = "; ".join("%.2g +- %.1g" % x if x[0] >= 1e-6 else "under 1e-06" for x in ((bound, error), (split, spread)))
        ok = ok and (near(bound, error, (split, spread)) or max(bound, split) < 1e-6)
        print("  %s | %s; %s | %.4f | %.4f | %s | %.4f | %s, %.2f | %.4f" % (row.name, f"{comb(row.n - 1, row.signers - 1):,}", f"{rests(row):,}",
              var, row.b / 1e4, shown, -log2(1 - union[row]), "K4" if share > 0.5 else "K3", min(share, 1), least / 1e4))
        ok = ok and bound + 3 * error <= GOAL
    print("  keys with several sizes | rests of a party; of all | union bound | log2 R")
    for key in sorted({(r.fmt.name, r.widths, r.t, r.n) for r in rows.TABLE_3B}):
        mine = [r for r in rows.TABLE_3B if (r.fmt.name, r.widths, r.t, r.n) == key]
        if len(mine) > 1:
            total = sum(union[r] for r in mine)
            print("  %s and %d | %s; %s | %.2g | %.4f" % (mine[0].name, mine[1].signers, f"{sum(comb(r.n - 1, r.signers - 1) for r in mine):,}",
                  f"{sum(rests(r) for r in mine):,}", total, -log2(1 - total)))

    print("2. The cut | rests of a key that leave three digits, on average | of these, rests that fail after the cut | control: the union bound with no cut")
    for row, (mean, error) in zip(big, cuts):
        late = "%.1g" % mean[1] if mean[1] >= 1e-5 else "under 1e-05"
        print("  %s | %.2g +- %.1g | %s | %s" % (row.name, mean[0], error[0], late, "over 2%" if mean[0] > GOAL else "within 2%"))
    ok = ok and all(mean[0] > GOAL for mean, _ in cuts)

    print("3. Plain sampling in the ring | B | seen | model | agree | model at 1% more variance | agree")
    for (row, b, count), (seen, error, model) in zip(sampled, plains):
        good, bad = near(seen, error, model[0]), near(seen, error, model[1])
        print("  %s | %.4f | %.5f +- %.5f | %.5f +- %.5f | %s | %.5f | %s" % (row.name, b / 1e4, seen, error, *model[0], good, model[1][0], bad))
        ok = ok and good and not bad
    print("   Whole keys | u_0 | B | keys | mean square of a rest; model | failed rests per key | union bound | agree | at 1% more variance | agree"
          " | share of keys that fail")
    for k, ((row, with_u0, count), (var, model)) in enumerate(zip(keyed, expects)):
        seen = np.array(wholes[2 * k] + wholes[2 * k + 1])
        mean, error, share = seen[:, 0].mean(), seen[:, 0].std(ddof=1) / sqrt(count), (seen[:, 0] > 0).mean()
        good, bad = near(mean, error, model[0]), near(mean, error, model[1])
        print("  %s | %s | %.4f | %d | %.4f; %.4f | %.2f +- %.2f | %.2f +- %.2f | %s | %.2f | %s | %.2f" %
              (row.name, "read" if with_u0 else "none", row.b / 1e4, count, seen[:, 2].mean(), var, mean, error, *model[0], good, model[1][0], bad, share))
        ok = ok and good and not bad and share <= model[0][0]
    seen = [x[0] for x in large]
    print("  %s, two whole keys at the row's B: failed rests %d, %d; rests that leave three digits %d, %d; mean square %.4f, %.4f"
          % (thirteen.name, seen[0][0], seen[1][0], seen[0][1], seen[1][1], seen[0][2], seen[1][2]))
    gap = max(integers(r) for r in (thirteen, rows.TABLE_3B[2]))
    print("  (K3) on the values against (K3) on the integers, 40 rests: within 1e-12 %s" % (gap < 1e-12))
    ok = ok and gap < 1e-12 and seen[0][1] + seen[1][1] > 0

    print("4. Sums over subsets equal the direct sum on all rests | control, one weight moved by 2^-20")
    for row, with_u0 in ((five, True), (TABLE[1], False), (TABLE[1]._replace(signers=7), True)):
        same, moved = transform(row, with_u0)
        print("  %s | %s | %s" % (row.name, same, moved))
        ok = ok and same and not moved
    print("   T of N, signers | pieces; noises of a party | vector additions; products by a weight | by direct sums | MB: two tables"
          " of 64 coefficients; Gamma of all rests; one polynomial of all rests; these and one polynomial of the inputs; all pieces"
          " and noises at 2 bytes, on 65 and on 87")
    for t, n, s in ((13, 19, 13), (17, 25, 17), (17, 25, 18)):
        m, out = n - t + 1, n - s
        pieces, noises = comb(n - 1, m - 1), sum(comb(n - 1, j) for j in range(m - 1))
        inside = lambda top: (n - 1) * sum(comb(n - 2, j) for j in range(top))
        upto = lambda top: sum(comb(n - 1, j) for j in range(top + 1))
        print("  %d of %d, %d | %s; %s | %.3g; %.3g | %.3g | %.0f; %.0f; %.0f; %.0f; %.0f, %.0f" %
              (t, n, s, f"{pieces:,}", f"{noises:,}", sum(inside(j) for j in range(m)) + inside(out), sum(upto(min(j, out)) for j in range(m)),
               comb(n - 1, out) * (pieces + noises), (upto(m - 1) + upto(out)) * 512 / 1e6, comb(n - 1, out) * 1024 / 1e6,
               comb(n - 1, out) * 2048 / 1e6, ((upto(m - 1) + upto(out) + pieces + noises) * 512 + comb(n - 1, out) * 3072) / 1e6,
               (pieces + noises) * 2816 * 2 / 1e6, (pieces + noises) * 3840 * 2 / 1e6))

    print("5. Key generation: format, T of N | MB sent, the mean; party 1 | MB received | opening in bytes")
    for fmt in (rows.F65, rows.F87):
        for t, n in ((13, 19), (17, 25)):
            m = n - t + 1
            opening = 23 * 256 * (fmt.l + 2 * fmt.k) // 8 + 32
            sent = [64 + 1568 * (n - 1) + 32 * (m - 1) * comb(n - j, m - 1) + 64 * comb(n - 1, m - 1) + 32 + 64 + opening + 8 * 4627
                    for j in range(1, n + 1)]
            print("  %s, %d of %d | %.2f; %.2f | %.0f | %s" % (fmt.name, t, n, sum(sent) / n / 1e6, sent[0] / 1e6, sum(sent) / 1e6, f"{opening:,}"))
    print("   row | variance of the key over rho^2, N alpha_0 / m | relative growth of the two deviations")
    for row in TABLE[:-1]:
        if keys.recentred(row.t, row.n):
            wide = float(keys.ALPHA_0) * row.n / row.m
            grow = [sqrt(1 + row.fmt.tau * (w / 1000) ** 2 * (wide - float(keys.ALPHA_0)) / d ** 2) - 1 for w, d in zip(row.widths, (row.dev1, row.dev2))]
            print("  %s | %.0f | %.1e, %.1e" % (row.name, wide, *grow))
    print("all checks and controls hold" if ok else "FAILED")


def more_keys(count):
    with Pool(6) as pool:
        for row in (TABLE[6], rows.TABLE_3B[1]):
            seen = [x[0] for x in pool.map(whole, [(row, True, [100 + s]) for s in range(count)], 1)]
            print("%s: %d of %d keys pass; rests that leave three digits, on average %.1f"
                  % (row.name, sum(x[0] == 0 for x in seen), count, np.mean([x[1] for x in seen])))


if __name__ == "__main__":
    more_keys(int(sys.argv[2])) if sys.argv[1:2] == ["whole"] else main()
