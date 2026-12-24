#!/usr/bin/env python3
"""Error terms of Lemma (weights), Theorem (batch argument) and Assumption (noise), and the numbers of queries
at which the delivery bounds reach 1. Needs numpy."""
from math import comb, exp, expm1, hypot, isqrt, log, log2, pi, sin, sqrt

import numpy as np

q, d = 15 * 2 ** 27 + 1, 2048


def zero_probability(C):
    """Pr[f(root) = 0] for a short f with C coefficients: the mean over x in Z_q of prod_j cos^2(pi x root^j / q).
    The product is constant on each coset of the 2C-th roots of unity. 31 generates the units modulo q."""
    cosets, block = (q - 1) // (2 * C), 2 ** 14
    root = pow(31, cosets, q)
    powers = np.array([pow(31, t, q) for t in range(block)], dtype=np.int64)
    total = 0.0
    for start in range(0, cosets, block):
        x, product = powers * pow(31, start, q), np.ones(block, dtype=np.float32)
        for _ in range(C):
            x -= x // q * q
            product *= np.cos(x.astype(np.float32) * np.float32(pi / q))
            x *= root
        total += float(np.square(product, dtype=np.float64).sum())
    return (1 + 2 * C * total) / q


print('Lemma (weights), for 2^128 weights')
for C, p0, finishes in (32, zero_probability(32), 11), (2, 1 / 4, 14):
    errors = ['2^%.1f at %d' % (log2(C) + 128 * k + (d // C + 1 - k) * log2(p0), k) for k in (finishes, finishes + 1)]
    print('  C = %d: p0 = 2^%.3f; error %s' % (C, log2(p0), ', '.join(errors)))

print('Theorem (batch argument), log2 of the error of each kind of round, for up to 2^15 slots')
assert all(pow(22, (q - 1) // e, q) != 1 for e in (2, 3))    # so x^6 - 22 is irreducible
field = 6 * log2(q)
levels = (19, 21, 130), (15, 18, 83), (11, 16, 49), (7, 14, 33)    # log2 of dimension and length, queries
agree = [isqrt(121 * 2 ** (k + n) // 100) + 1 for k, n, _ in levels]    # at least 1.1 sqrt(dimension * length)
lists = [2 ** n * (A - 2 ** k + 1) // (A * A - 2 ** n * (2 ** k - 1)) for (k, n, _), A in zip(levels, agree)]
print('  field of %.1f bits; agreements %s; lists %s' % (field, agree, lists))
print('  pin %.1f; algebraic %.1f' % (log2(comb(lists[0], 2) * 19) - field, log2(lists[0] * (2 ** 26 + 2 ** 12)) - field))
for (k, n, queries), A, here, next_list in zip(levels, agree, lists, lists[1:] + [1]):
    fold = log2(8 / 3 * 5.5 ** 3 * 4 ** n / (2 ** k - 1) + 2 * here) - field
    query = log2(next_list * (((A - 1) / 2 ** n) ** queries + queries * 2 ** -field)) - 20
    print('  rate 1/%d: fold %.1f; queries %.3f' % (2 ** (n - k), fold, query))

# A coefficient of a key plus the matching coefficient of a sender's randomness is a sum of four values +-1/2.
MAGNITUDES = (0, 6 / 16), (1, 8 / 16), (2, 2 / 16)
STEP = (q - 1) // 1024

# The weight adds |s'e1 - er - e2|^2 / 2 to the variance proxy. That vector is M x, for a short x and the matrix M
# of multiplication by (s', e, 1). We take the clue's larger e, whose coefficients have mean 1/2 and proxy under 6.
# Its spectral norm is within the bound below for all but 2^-151 of keys, and we take the worst case for s'.
ones = 1 / sin(pi / (2 * d))
spectral = hypot(2 * ones, ones / 2 + sqrt(2 * 6 * d * (151 + log2(2 * d)) * log(2)), 1)
frobenius = d * hypot(2, 5, 1)
# Except with probability 2^-280, by the tail bound of Hsu, Kakade and Zhang for quadratic forms:
WEIGHT_PROXY = (frobenius + sqrt(2 * 280 * log(2)) * spectral) ** 2 / 4


def misread(elements, roundings, threshold, coefficients):
    """log2 of a Chernoff bound on misreading one of so many coefficients, for keys and randomness outside eps_key.

    Each element is a key-plus-randomness element of R, given as (w, m): a coefficient x of it adds w x^2 to
    the variance proxy and at most m |x| to the mean.
    """
    def bound(t, alpha):
        # Markov's inequality on the alpha-th moment, at 2^-152 for a key and all 2^128 of its randomness queries.
        moment = sum(d * log(sum(p * exp(alpha * (t * t * w * x * x / 2 + t * m * x)) for x, p in MAGNITUDES))
                     for w, m in elements)
        rounding = t * STEP / 2 + log(-expm1(-t * STEP) / (t * STEP))
        return (moment + 280 * log(2)) / alpha + t * t * WEIGHT_PROXY / 2 + roundings * rounding - t * (threshold - 2)

    best = min(bound(t * 1e-6, alpha / 2) for t in range(30, 100) for alpha in range(2, 40))
    return best / log(2) + log2(2 * coefficients)


def terms(N, remainder, radices, levels, mean):
    """The elements for N slots and so many levels of colors. The digits of Pack have the given total mean."""
    packing = [((N - 1) * beta ** 2 / 12, mean) for beta in radices]
    colors = [(beta ** 2 / 12, 1 / 2) for beta in (1536, 1280)] * 2 * levels
    # The shifted secret of each level meets the remainder of the next, and the top one meets the rounding of U.
    secrets = [(1024 ** 2 / 12, 1 / 2)] * levels + [(8192 ** 2 / 12, 1 / 2)]
    secrets[0] = (secrets[0][0] + (N - 1) * remainder ** 2 / 12, 1 / 2 + mean)
    return packing + colors + secrets


def report(name, elements, *args):
    deviation = sqrt(d * sum(w for w, _ in elements))
    print('  %s: typical deviation %.2e; misread 2^%.1f' % (name, deviation, misread(elements, *args)))


print('Assumption (noise), for a salt with 2^15 slots')
margin = 4 * STEP - (3 * d + 1)    # the second term pays for [c] = 1
report('finish-then-sign, slot 0 of each record', terms(64, 1024, (1536, 1280), 0, 63 / 2), 2, margin, 32 * 2 ** 9)
report('finish-then-sign, other slots', terms(64, 1024, (1536, 1280), 0, 1 / 2), 2, margin, 32 * 2 ** 15)
for level in 0, 1, 2:
    report('clue, colors %d' % 2 ** level, terms(1024, 256, (256, 192, 160), level, 1 / 2), 1, 4.5e6, 2 * 2 ** 15)


def crossing(bound):
    """log2 of the Q_H at which an increasing bound reaches 1."""
    lo, hi = 0.0, 128.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2 ** mid) < 1 else (lo, mid)
    return hi


def argument_and_keys(Q, keys=2 ** 30):
    return Q * 2 ** -128.5 + 3 * Q * Q * 2 ** -256 + keys * 2 ** -150 + Q * 2 ** -280


def finish_then_sign(Q, n, keys=2 ** 30):
    return argument_and_keys(Q) + Q * n * 2 ** -236 + Q * Q * n * 2 ** -296 + Q * keys * 2 ** -250


def clue(Q, n):
    return argument_and_keys(Q) + 2 * Q * 2 ** -128 + 3 * Q * Q * n * 2 ** -256 + Q * n * 2 ** -185


def holders(Q, n, keys=2 ** 30):
    packing, noise = Q * 2 ** -128.5 + 3 * Q * Q * 2 ** -256, Q * (2 ** -179 + keys * 2 ** -290)
    return packing + noise + Q * n * 2 ** -150 + 3 * Q * Q * n * 2 ** -256


print('log2 of the queries at which a bound reaches 1 (and twice the bound), for 2^30 keys')
for name, bound in ('finish-then-sign, eps_1', finish_then_sign), ('clue, eps_0', clue), ('holders, eps_1', holders):
    for n in 2 ** 12, 2 ** 15:
        once, twice = crossing(lambda Q: bound(Q, n)), crossing(lambda Q: 2 * bound(Q, n))
        print('  %s, %d slots: %.1f (%.1f)' % (name, n, once, twice))
