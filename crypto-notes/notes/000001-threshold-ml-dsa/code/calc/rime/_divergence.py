"""The divergence of one coefficient of Sample, as in sampler.py, with a faster convolution."""
from math import comb, exp, log1p, log2, sqrt
from multiprocessing import Pool

import numpy as np
from mpmath import mp, mpf

from sampler import ladder, weights

ORDER, BOUND, ONE = 2**14, -92.43, 2**360


def divergence(job):
    top, den, spoil = job
    m, n = ladder(top, den), weights(top, den)
    n[1], n[2] = n[1] + spoil, n[2] - spoil
    bits = np.array([1], dtype=object)  # the sum of the fair bits, as counts
    for l, k in enumerate(m):
        new = np.zeros(len(bits) + k * 2**l, dtype=object)
        for t in range(k + 1):
            new[t * 2**l:t * 2**l + len(bits)] += comb(k, t) * bits
        bits = new
    half, size, step = (len(bits) - 1) // 2, max(y for y in range(256) if n[y]), 2 ** len(m)
    masses = np.zeros(size * step + half + 1, dtype=object)  # of the values x >= 0, over 2^shift; the distribution is symmetric
    for y in range(-size, size + 1):
        at = y * step - half
        if at + len(bits) > 0:
            masses[max(at, 0):at + len(bits)] += (n[abs(y)] * (2 if y == 0 else 1)) * bits[max(-at, 0):]
    shift = 105 + sum(m)
    assert masses[0] + 2 * masses[1:].sum() == 2**shift
    mp.prec = 500
    v = mpf(top) / den
    norm = mp.sqrt(2 * mp.pi * v) * (1 + 2 * sum(mp.exp(-2 * mp.pi**2 * v * k * k) for k in range(1, 40)))
    g, ratio, square = int(ONE / norm), int(ONE * mp.exp(-1 / (2 * v))), int(ONE * mp.exp(-1 / v))
    excess, seen = 0.0, 0
    for x, p in enumerate(masses):
        delta = ((p << 360 - shift) - g) / g
        if abs(delta) * ORDER < 2**-10:
            term = ORDER * (ORDER - 1) / 2 * delta * delta * (1 + 2**-9)
        else:
            term = exp(ORDER * log1p(max(delta, -0.5))) - 1 - ORDER * delta
        excess, seen = excess + (2 if x else 1) * (g / ONE) * term, seen + (2 if x else 1) * g
        g, ratio = g * ratio >> 360, ratio * square >> 360
    excess += (ORDER - 1) * (ONE - seen) / ONE  # values that Sample never gives
    return log2(excess * (1 + 1e-6) / (ORDER - 1)), (len(masses) - 1) / sqrt(top / den)


def report(variances):
    """Prints each variance with its divergence and range, and gives the exit status."""
    jobs = [(top, den, 0) for top, den in sorted(variances, key=lambda x: -x[0] / x[1])]
    with Pool() as pool:
        found = pool.map(divergence, jobs, 1)
    for (top, den, _), (bits, wide) in zip(jobs, found):
        print(f"variance {top}{'' if den == 1 else '/%d' % den}: divergence 2^{bits:.2f}, range {wide:.1f} deviations")
    worst, wide, control = max(x[0] for x in found), max(x[1] for x in found), divergence((55500, 1, 2**70))[0]
    print(f"{len(jobs)} variances: worst 2^{worst:.2f}, bound 2^{BOUND}; widest range {wide:.2f} deviations, bound 12.7")
    print(f"control, 2^-34 of mass moved between two sizes: 2^{control:.2f}")
    return not (worst <= BOUND < control and wide <= 12.7)
