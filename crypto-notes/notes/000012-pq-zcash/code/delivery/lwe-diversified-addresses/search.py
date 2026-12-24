#!/usr/bin/env python3
"""Which Gaussian sets have shorter ciphertexts? The targets are those of Appendix J: a width above 2 sqrt(n), block sizes
of at least 623 on both sides, and a failure bound below 2^-192 (2^-256 for L34).

Dropping the last sum from Lemma 9, which is never negative, gives a quick figure that is at most the true bound.
A set that misses the target by that figure is out. The others are printed as arguments for failure_gaussian."""
import os
import sys
from functools import lru_cache
from math import comb, log, log2, sinh, sqrt
from multiprocessing import Pool

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

BLOCK = 623


def binomial(eta):
    return np.arange(-eta, eta + 1), np.array([comb(2 * eta, i) / 4 ** eta for i in range(2 * eta + 1)])


@lru_cache(None)
def with_rounding(q, bits, eta):
    """The distribution of a coefficient of e_1 + eps_u."""
    x = np.arange(-(q // 2), q // 2 + 1) / 2 ** bits
    low = np.floor(x).astype(int)
    mass = np.bincount(low - low[0], 1 - (x - low), low[-1] - low[0] + 2) + np.bincount(low - low[0] + 1, x - low)
    mass = np.convolve(mass / q, binomial(eta)[1])
    return (np.arange(len(mass)) + low[0] - eta)[mass > 0], mass[mass > 0]


def quick(q, ks, kr, sigma, bb, bu, bv, eta):
    v = sigma ** 2 + 1 / 12
    parts = ((kr, v + ((q / 2 ** bb) ** 2 / 12 + .25) * (q > 2 ** bb), *binomial(eta)), (ks, v, *with_rounding(q, bu, eta)))

    def gamma(lam):
        y = lam * q / 2 ** (bv + 1)
        g = -lam * (q - 4) + eta * lam ** 2 + 4 * (log(sinh(y) / y) if y < 30 else y - log(2 * y))
        for k, vx, x, mass in parts:
            t = 2 * lam ** 2 * vx * x ** 2
            g += 256 * k * (t.max() + log(mass @ np.exp(t - t.max())))
        return g
    lo, hi = 1e-9, 1.0  # gamma is convex in lambda
    for _ in range(60):
        a, b = lo ** .6 * hi ** .4, lo ** .4 * hi ** .6
        lo, hi = (lo, b) if gamma(a) < gamma(b) else (a, hi)
    return gamma(lo) / log(2) + log2(16 * comb(256, 4))


def least(ok, lo):
    hi = lo
    while not ok(hi):
        lo, hi = hi + 1, 2 * hi
    while lo < hi:
        lo, hi = (lo, (lo + hi) // 2) if ok((lo + hi) // 2) else ((lo + hi) // 2 + 1, hi)
    return lo


def widths(q, ks, below):
    """The pairs (B_u, B_v) with the most bits among ciphertexts shorter than the given length."""
    return [(bu, bv) for bu in range(6, q.bit_length()) for bv in range(1, 9)
            if 32 * (ks * bu + bv) + 16 < below and (bv == 8 or 32 * (ks * bu + bv + 1) + 16 >= below)]


def prime(q):
    return all(q % p for p in range(3, int(sqrt(q)) + 1, 2))


print('# Rank 2, ciphertexts below 976 bytes, b unrounded, every prime q = 1 mod 512 below 2^17 and a sample up to 2^22')
moduli = [q for q in range(513, 2 ** 22, 512) if prime(q)]
moduli = [q for q in moduli if q < 2 ** 17] + [next(q for q in moduli if q > 2 ** (i / 4)) for i in range(68, 88)]


def at_modulus(q):
    sigma = least(lambda s: lwe_block(512, 1536, q, s) >= BLOCK, 19)
    return q, sigma, sorted(
        (quick(q, 2, kr, sigma, q.bit_length(), bu, bv, eta), kr, eta, bu, bv)
        for eta in (1, 2, 3, 4)
        for kr in [least(lambda k: (lwe_block(256 * k, 768, q, sqrt(eta / 2)) or 10 ** 4) >= BLOCK, 2)]
        for bu, bv in widths(q, 2, 976))


for q, sigma, found in Pool().map(at_modulus, moduli, 1):
    print(f'# q {q}: sigma {sigma}, best quick figure %.1f at k\' %d, eta %d, B_u %d, B_v %d' % found[0])
    for figure, kr, eta, bu, bv in found:
        if figure < -192:
            print('shorter', q, 2, kr, f'{sqrt(sigma ** 2 + 1 / 12):.5f}', q.bit_length(), bu, bv, eta)

print('# Rank 3 at sigma 23, with the sender given rank 2 and eta 1 whatever its block size: best quick figure %.1f, at q %d'
      % min((quick(q, 3, 2, 23, q.bit_length(), bu, bv, 1), q) for q in moduli for bu, bv in widths(q, 3, 976)))

print('# The five sets: shorter ciphertexts with b unrounded, then one bit less in b (figures below 0)')
for name, q, ks, kr, sigma, bb, bu, bv, eta, target in (
        ('L34', 65537, 3, 4, 23, 11, 14, 4, 2, -256), ('L35', 65537, 3, 5, 23, 11, 14, 4, 3, -192), ('L24', 65537, 2, 4, 29, 10, 14, 4, 2, -192),
        ('L25', 65537, 2, 5, 29, 10, 14, 3, 1, -192), ('L24a', 32257, 2, 4, 19, 11, 13, 4, 1, -192)):
    size = 32 * (ks * bu + bv) + 16
    others = [(q.bit_length(), u, v) for u, v in widths(q, ks, size)]
    others += [(bb - 1, u, v) for u, v in widths(q, ks, size + 1) if 32 * (ks * u + v) + 16 == size]
    for b, u, v in others:
        figure = quick(q, ks, kr, sigma, b, u, v, eta)
        if figure < 0:
            print(f'# {name} with widths {b}, {u}, {v}: quick figure {figure:.1f}')
        if figure < target:
            print(name + '-variant', q, ks, kr, f'{sqrt(sigma ** 2 + 1 / 12):.5f}', b, u, v, eta)
