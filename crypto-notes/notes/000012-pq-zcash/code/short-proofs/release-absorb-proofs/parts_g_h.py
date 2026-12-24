#!/usr/bin/env python3
"""Evaluates the numerical bounds of Parts G and H."""
from math import comb, e, exp, log2, pi, sqrt

import numpy as np


def part_g():
    print('Part G')
    hit = 1 - exp(-2)
    m, worst_m, worst_pairs = 2, 0, 0
    for Q in range(14, 10 ** 5):
        while comb(m, 2) < 2 * Q:
            m += 1
        worst_m, worst_pairs = max(worst_m, m / sqrt(Q)), max(worst_pairs, comb(m, 2) / Q)
    print('  14 <= Q < 10^5: m / sqrt(Q) <= %.2f, C(m, 2) / Q <= %.2f' % (worst_m, worst_pairs))
    print('  constants of Theorem X(c): %.3f and %.3f' % (2 / hit, 2.59 / hit))
    W, sigma = 2.0 ** 186, 256
    bounds = (lambda t: sqrt(t * (2 * t / W + 2.0 ** -sigma)),
              lambda t: 2.4 * sqrt(3 * t ** 2.5 / W) + 3 * t ** 2 / 2.0 ** sigma)
    even = [next(x / 100 for x in range(1, 20000) if bound(2 ** (x / 100)) >= 1 / 2) for bound in bounds]
    print('  Q = t, W = 2^186, sigma = 256: (b) reaches 1/2 at t = 2^%.2f, (c) at 2^%.2f' % tuple(even))


def filtered(d, w, cap, samples):
    """The share of ternary challenges of weight w whose operator norm in Z[X]/(X^d + 1) is at most cap."""
    rng = np.random.default_rng(1)
    twist = np.exp(1j * pi * np.arange(d) / d)
    c = np.zeros((samples, d))
    c[:, :w] = rng.choice([-1.0, 1.0], (samples, w))
    c = rng.permuted(c, axis=1)
    return (np.abs(np.fft.fft(c * twist)).max(axis=1) <= cap).mean()


def part_h():
    print('Part H')
    d, w, N = 256, 27, 2 ** 16
    lB = 130 + d / 8 * log2(e)

    def radius(x):
        """log2 of the radius over the norm cap, at scale b^2 = 4 x beta^2."""
        return 2.5 + log2(sqrt(27 / 16) * 2 * sqrt(2 * w)) + 4 * lB / d + log2(4 * x) / 2

    rise = [radius(2.5) - log2(8 * op) for op in (11, 17)]
    print('  released proof: log2 rho*/beta %.2f, rise %.1f or %.1f bits, wide parent %.1f more'
          % (radius(2.5), *rise, radius(11.1) - radius(2.5)))
    print('  commitments grow by %.2f to %.2f' % ((1 + rise[1] / 29) ** 2, (1 + rise[0] / 21) ** 2))
    print('  x = 95: %.1f more bits, log2 failure %.1f' % (radius(95) - radius(2.5), log2(95) - 94 * log2(e)))
    tau, beta = 16.2 * sqrt(d / (2 * pi)), 68 * sqrt(N)
    print('  masking at 16 by 16, s = 16.2: log2 deviation in v_Y %.2f, log2 bound on |c v| %.2f'
          % (log2(13.3 * 11.5 * beta * tau * sqrt(16)), log2(11.5 * sqrt(95) * tau * beta)))
    share, constant = filtered(d, w, 11.5, 50000), exp(13.4 / 13.3 + 1 / (2 * 13.3 ** 2))
    print('  an attempt: the filter passes %.2f of 50,000 samples, rejection constant %.2f, success %.2f'
          % (share, constant, share / constant))
    for x, size in (1.5, 68), (2.5, 68), (1.5, 1):
        sigma = 13.3 * 11.5 * size * sqrt(N)
        lr = radius(x) + log2(1.01 * sigma * sqrt(N))
        print('  masking, beta = %d sqrt(N), x = %.1f: log2 radius %.2f' % (size, x, lr), end='')
        bits = next(b for b in range(1, 99) if 8 * d * b >= 60.8 * lr ** 2)
        print('; at rank 8, a %d-bit modulus and %d bytes' % (bits, d * bits) if size > 1 else '')
    q = 2 ** 48 - 527
    print('  q = 2^48 - 527: passes Fermat tests %s, q mod 32 = %d' % (all(pow(a, q - 1, q) == 1 for a in (2, 3, 5, 7, 11, 13)), q % 32))
    sigma, commitment = 13.3 * 11.5 * 68 * sqrt(N), d * 48
    digits = 5 * [sqrt(14)] + [sigma / 13 ** 5]
    print('  refresh: mean squared norm / beta^2 %.2f' % (w * sum(s * s for s in digits) / 68 ** 2))

    def vector(deviation):
        """Entropy in bytes of M psi, for a 16 by 16 matrix M and psi of width 16.2."""
        return 16 * d * log2(deviation * 16.2 * sqrt(16 * d * e)) / 8

    print('  estimated history: masking %.0f bytes, refresh %.0f bytes'
          % (commitment + vector(68) + vector(sigma), 5 * commitment + sum(map(vector, digits))))
    print('  a record of 36,000 bytes with two commitments of 5,120 becomes %d' % (36000 + 2 * (commitment - 5120)))


for part in part_g, part_h:
    part()
