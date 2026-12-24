#!/usr/bin/env python3
"""Run: python3 glaze_centred_float_split.py   (needs cc, numpy and mpmath; about ten core-minutes)

How often two builds of the key check in double precision give two values of kappa or two verdicts, for the item on
floating point in section 5 of proofs/glaze-centred.md. The check is that of specs/glaze.md, section 5, at the three widths of row 20, on dealt rests.
Part 1 runs the two programs of glaze_centred_check_errors.py, a Fourier transform and sums of cosines, in their fixed
order. A third program is the second one with cosines of angles that are not reduced modulo 2 pi. Two values round apart
with the chance of their mean distance, if the place between two integers is uniform. The check of this rule runs the
first two programs in single precision, where the splits can be counted. Its control is the rest tie of the vectors, which
was built to lie at a tie, so the rule fails on it. Step 2 absorbs the rounding of kappa_0, but it
rounds up a value of its own. Part 2 takes the rests that pass (K4) and lie within 0.2% of the bound of (K3). For each t
it moves the target so that kappa_t lies at a tie, and compares the verdicts on both sides. Part 3 gives two forms. A load
that compares kappa with the dealer's, as in section 3 of specs/glaze-centred.md, stops at each split. A party that reads
its own verdict alone stops if the verdict turns and the dealer holds the passing side, which is half of these cases. This
form multiplies the two parts as if they were independent, so it is an estimate.
"""
from math import log2, pi, sqrt
from multiprocessing import Pool

import mpmath as mp
import numpy as np

from _glaze_centred_rests import C, rests
from glaze_centred_check_errors import COS, divisors, fourier, total

COS1, SIN1 = [float(c) for c in COS], [float(COS[(i - 128) % 512]) for i in range(512)]
REDUCED = [[COS1[t * (2 * z + 1) % 512] for z in range(128)] for t in range(128)]
PARTS, PART, FEW, WINDOW = 400, 5000, 2000, 0.002


class Row:
    def __init__(self, no, scale=1):
        row = C.ROW[no]
        self.tau, self.spread, self.scale = C.FM[row[0]][2], C.FM[row[0]][6] / 100, scale
        self.v, self.scaled = [n / d for n, d in divisors(row)], [scale * scale * n / d for n, d in divisors(row)]
        self.s, self.b = float(C.scale(row)), C.record(C.TABLES[no])[1][1]
        (n1, d1), (n2, d2) = divisors(row)[0], divisors(row)[-1]
        self.reserve = float(max(mp.mpf(1200**2) * d2 / n2, mp.mpf(32 * C.FM[row[0]][7] ** 2) * d1 / n1))

    def cover(self, g):
        return self.s * np.sqrt(g / (1 - self.reserve))

    def upper(self, mean, square):
        """The left side of (K4) over the right side."""
        return (self.tau * mean + self.spread * np.sqrt(square)) / ((self.b / self.s) ** 2 - 0.016**2)


def by_fourier(r, x):
    """Target, kappa_0..127 before rounding, the program for values at the roots, and (K4). The last axis counts rests."""
    back = [(c, -s) for c, s in zip(COS1, SIN1)][0::2]
    at = lambda p, by: fourier([(a / by * c, a / by * s) for a, c, s in zip(p, COS1, SIN1)], list(zip(COS1, SIN1))[0::2])
    values = [at(p, r.scale) for p in x]
    gamma = [total((p[z][0] * p[z][0] + p[z][1] * p[z][1]) / v for p, v in zip(values, r.v)) for z in range(256)]
    target, mean = [r.cover(g) for g in gamma], total(gamma) / 256
    kappa = [(re * c + im * s) / 256 for (re, im), c, s in zip(fourier([(t, 0 * t) for t in target], back)[:128], COS1, SIN1)]
    roots = lambda k: [re for re, _ in at([*k, 0 * k[0], *(-a for a in k[:0:-1])], 1)[:128]]
    return target[:128], kappa, roots, r.upper(mean, total((g - mean) ** 2 for g in gamma) / 256)


def by_sums(r, x, cos=REDUCED):
    whole = x.astype(np.int64)
    sums = [[(p[t:] * p[:256 - t]).sum(0) - (p[:t] * p[256 - t:]).sum(0) for t in range(128)] for p in whole]
    g = [total(a[t].astype(x.dtype) / v for a, v in zip(sums, r.scaled)) for t in range(128)]
    roots = lambda k: [2 * total(k[t] * cos[t][z] for t in range(128)) - k[0] for z in range(128)]
    target = [r.cover(a) for a in roots(g)]
    kappa = [total(a * cos[t][z] for z, a in enumerate(target)) / 128 for t in range(128)]
    return target, kappa, roots, r.upper(g[0], 2 * total(a * a for a in g[1:]))


def distances(one, two):
    """For each rest: the distances summed over t = 1..127, the splits there, and the distances in step 2 and at (K4)."""
    ka, kb = np.array(one[1]), np.array(two[1])
    assert abs(ka[1:]).max() < 364
    lift = [(np.array(t) * (1 + 1e-9) - np.array(at(list(np.rint(ka))))).max(0) for t, _, at, _ in (one, two)]
    return abs(ka - kb)[1:].sum(0), (np.rint(ka) != np.rint(kb))[1:].sum(0), abs(lift[0] - lift[1]), abs(one[3] - two[3])


def pad(r, target, values):
    """The left side of (K3) over the right side, after step 2."""
    square = (values + (np.ceil((target * (1 + 1e-9) - values).max(-1)) + 1)[..., None]) ** 2
    return (r.tau * square.mean(-1) + r.spread * square.std(-1)) / r.b**2


def part(seed):
    """Rests near (K3). Verdicts turned at ties of kappa_t, their squares by rest, and the moves. Verdicts turned in step 2,
    and the moves. Rests near (K4)."""
    r, x, cos = Row(20), rests(np.random.default_rng(seed), 20, PART), np.array(REDUCED)
    gamma = (abs(np.fft.ifft(x * np.exp(1j * pi * np.arange(256) / 256)) * 256)[..., :128] ** 2 / np.array(r.v)[:, None]).sum(1)
    upper, target = r.upper(gamma.mean(1), gamma.var(1)), r.cover(gamma)
    real = target @ cos.T / 128
    values = 2 * np.rint(real) @ cos - np.rint(real)[:, :1]
    near = (upper <= 1) & (abs(pad(r, target, values) - 1) < WINDOW)
    target, real, values = target[near, None], real[near, 1:, None], values[near, None]
    down, step = np.floor(real), 2 * cos[1:]
    tied, low = target + (down + 0.5 - real) * step, values + (down - np.rint(real)) * step
    a, b = pad(r, tied, low), pad(r, tied, low + step)
    c, d = pad(r, target, values), pad(r, target + 1, values)
    turned = ((a <= 1) != (b <= 1)).mean(1)
    return (near.sum(), turned.sum(), (turned**2).sum(), abs(a - b).mean(1).sum(), ((c <= 1) != (d <= 1)).sum(), abs(c - d).sum(),
            (abs(upper - 1) < WINDOW).sum())


if __name__ == "__main__":
    tie = C.test_rest(65, (47000, 9500))
    for j, i, less in ((0, 37, 1), (1, 205, 3), (6, 234, 1500)):
        tie[j][i] -= less
    tie = [f(Row(12, 2520), np.array(tie, float)[..., None]) for f in (by_fourier, by_sums)]
    print("the rest tie of the vectors, kappa_5: %.14f and %.14f" % (tie[0][1][5][0], tie[1][1][5][0]))
    r, x = Row(20), rests(np.random.default_rng(10**6), 20, FEW).transpose(1, 2, 0).astype(float)
    long = [[float(mp.cos(pi * (t * (2 * z + 1)) / 256)) for z in range(128)] for t in range(128)]
    first, pairs = by_fourier(r, x), {}
    print(f"1. {FEW:,} rests | mean distance of a coefficient | one split in so many rests | distance in step 2 | at (K4), over the bound")
    for name, cos in (("transform and sums", REDUCED), ("transform and sums on long angles", long)):
        apart, _, lift, upper = pairs[name] = [a.mean() for a in distances(first, by_sums(r, x, cos))]
        print(f"{name} | {apart / 127:.1e} | {1 / apart:.1e} | {lift:.1e} | {upper:.1e}")
    single = distances(by_fourier(r, x.astype(np.float32)), by_sums(r, x.astype(np.float32)))
    expected, counted = single[0].sum(), single[1].sum()
    print(f"check in single precision: {expected:.0f} splits by the distances, {counted} counted: {'holds' if abs(expected - counted) < 3 * sqrt(expected) else 'WRONG'}")
    print("control, the rest tie: %.0e splits by the distances, %d counted" % tuple(a[0] for a in distances(*tie)[:2]))
    with Pool() as pool:
        near, turned, squares, move, lifted, move_lift, near_upper = np.sum(pool.map(part, range(PARTS)), 0)
    n = PARTS * PART
    per = n * 2 * WINDOW
    print(f"2. {n:,} rests, {near:.0f} near the bound of (K3), so a density of {near / per:.3f} +- {sqrt(near) / per:.3f}; {near_upper / per:.3f} at (K4)")
    print(f"a tie of kappa_t: mean move {move / near:.1e}, times the density {move / per:.2e}; counted {turned / n:.2e} +- {sqrt(squares) / n:.1e}")
    print(f"a tie in step 2: mean move {move_lift / near:.1e}, times the density {move_lift / per:.2e}; counted {lifted / n:.1e} +- {sqrt(lifted) / n:.1e}")
    print("3. log2 of chances | two verdicts on a rest by kappa_t, step 2, (K4) | on a key of 17 rests: two values of kappa, two verdicts,"
          " a failed verdict after the dealer's pass")
    for name, (apart, _, lift, upper) in pairs.items():
        terms = [apart * move / per, lift * move_lift / per, upper * near_upper / per]
        print(f"{name} | {', '.join(f'{log2(v):.1f}' for v in terms)} | {log2(17 * (apart + lift)):.1f}, {log2(17 * sum(terms)):.1f}, {log2(17 * sum(terms) / 2):.1f}")
