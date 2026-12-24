#!/usr/bin/env python3
"""The figures in the theorems on sign-then-finish: noise, sampler, classical and quantum bounds. Needs numpy."""
from math import e, exp, hypot, log, log2, pi, sinh, sqrt

import numpy as np

q, d, N = 15 * 2 ** 27 + 1, 2048, 64
step = (q - 1) // 1024          # G'

# The sampler, by Theorem 2.1 of Micciancio and Walter (ePrint 2017/259), with exact base draws.
s, error = 34, 0
for z in (4, 3), (22, 21), (72, 65):
    eta = s / (sqrt(2) * max(z))
    s, error = s * hypot(*z), 2 * error + 4 * exp(-pi * eta ** 2)
sigma = s / sqrt(2 * pi)
print('Sampler: deviation %.0f, distance 2^%.1f per finish' % (sigma, log2(32 * error)))

# Decoding. Given the key and the sender's randomness, a coefficient of the error is a sum of independent
# uniform digits, Gaussian noise and two roundings. Its variance proxy is sigma^2, plus W[0], W[1], W[2] times
# the squared norms of the two parts of e_K + e' and of s', plus a multiple of |x|^2 for x = s'e_1 - er - e_2.
W = [(N - 1) * 1536 ** 2 / 12, (N - 1) * 1280 ** 2 / 12, ((N - 1) * 1024 ** 2 + 8192 ** 2) / 12]
GRID = [i / 500 for i in range(1, 500)]


def norms(weights, t):
    """Chernoff bound, failing with probability e^-t, on a weighted sum of squared norms of (short + short)."""
    mgf = lambda a: d * log((6 + 8 * exp(a) + 2 * exp(4 * a)) / 16)
    top = max(weights)
    return min((t + sum(mgf(m * w / top) for w in weights)) * top / m for m in GRID)


def product(t):
    """The same for |x|^2, failing with probability 2e^-t. As a map of (e_1, r, e_2), x has squared spectral norm
    at most top and squared Frobenius norm at most trace. We take a union over ways to share t between top and x."""
    trace, worst, pieces = d * (norms([1], t) + d + 1), 0, 100
    t += log(pieces + 1)
    for i in range(pieces):
        t1, t2 = t * (i + 1) / pieces + log(d / 2), t * (pieces - i) / pieces
        top = 1 + min((t1 - log(1 - m) - log(1 - m / 2)) * d / m for m in GRID)
        worst = max(worst, min((t2 * top - trace / 2 * log(1 - m)) / m for m in GRID))
    return worst


def misread(bits, slots=2 ** 15):
    """log2 of the probability that a salt misdecodes some slot, for all but a share 2^-bits of keys and randomness."""
    t = (bits + 2) * log(2)     # four ways for a key and randomness to be bad
    x = product(t)
    proxy = sigma ** 2 + norms(W, t) + 96 ** 2 / 12 * x
    mean = N / 2 * sqrt(2 * 3 * d * (t + log(2 * d))) + sqrt((60 * 32 / 4 + 1) * x) + 1    # digits have mean -1/2
    exponent = min(m * m * proxy / 2 + 2 * log(sinh(m * step / 2) / (m * step / 2)) - m * (4 * step - mean)
                   for m in (g * 4 * step / proxy for g in GRID))
    return log2(2 * 32 * slots) + exponent / log(2)


typical = sqrt(sigma ** 2 + d * sum(W) + 12 * 32 * (3 * 64 ** 2 + 80 ** 2 + 96 ** 2) / 12 * (3 * d / 4))
print('Decoding: typical deviation %.0f, margin after the two roundings %d = %.1f deviations' % (typical, 3 * step, 3 * step / typical))
for bits, assumed in (290, -135), (183, -151.9):
    print('  off a share 2^-%d of keys and randomness: 2^%.1f per salt (assumed: 2^%s)' % (bits, misread(bits), assumed))


def reaches_one(bound):
    low, high = 0, 256
    for _ in range(40):
        mid = (low + high) / 2
        low, high = (mid, high) if bound(2 ** mid) < 1 else (low, mid)
    return low


def acceptance(Q, n=4096):
    argument = Q * 2 ** -128.5 + 3 * Q * Q * 2 ** -256
    return (argument + Q * (2 ** -135 + n / q ** 5 + 7 * 2 ** -128 + 2 ** (30 - 290))
            + Q * Q * (2 * 2 ** (-13 - 250) + 5 * 2 ** -256))


def beta(T, n=2 ** 15, tag=128, eps=2 ** -128.5):
    return T * T * (42 * 2 ** -tag + 6 * max(eps, 88 * n / q ** 5, 2 ** -151.9) + 6 * n * T * 2 ** -256 + 2 ** -148)


print('log2 of the queries at which a bound reaches 1')
for name, bound in [
        ('classical acceptance, without CR', acceptance),
        ('classical privacy, the terms in Q_H', lambda Q: 2 * acceptance(Q) + 5 * Q * Q * 2 ** -256),
        ('quantum acceptance', beta),
        ('  with a 17-byte tag and round error 2^-132', lambda T: beta(T, 2 ** 13, 136, 2 ** -132)),
        ('  counted twice, as in privacy', lambda T: 2 * beta(T))]:
    print('  %s: %.2f' % (name, reaches_one(bound)))

# Counted finishes. By Fourier inversion, mu <= (1 + sum over x != 0 of prod_a f(x w^a)) / q, for a root w of order 64,
# where f(y) = min(1, q / (128 |y|)) bounds the transform of a digit of radix 64 or more. The product is constant on
# cosets of <w>, and dropping factors only increases it. The generator of the multiplicative group is 31.
cosets, chunk = (q - 1) // 64, 2 ** 15
w, total = pow(31, cosets, q), 0
powers = np.array([pow(31, i, q) for i in range(chunk)], dtype=np.int64)
for start in range(0, cosets, chunk):
    x, term = powers * pow(31, start, q) % q, np.ones(chunk)
    for a in range(32):
        term *= q / np.maximum(128 * np.minimum(x, q - x), q)
        if a == 11:
            total += term[term <= 1e-15].sum()
            x, term = x[term > 1e-15], term[term > 1e-15]
        x *= w
        x -= x // q * q
    total += term.sum()
print('Counted finishes: mu <= 2^%.4f, against 1/q = 2^%.4f' % (log2((1 + 64 * total) / q), -log2(q)))
print('  distance at 18 finishes and 2^65 queries: 2^%.1f' % (log2(192 * 18) + 19 * 65 - 44 * 30.906))

# Planted sums at T = 2^64, v = 12, r = 2^98. Term j of p_0 is at most 2^(j base(j)), and base increases with j.
base = lambda j: log2(e * 2 ** 256 / j) + 6 * log2(e * j / 2 ** 99)
print('Planted sums: p_0 < 2^%.0f' % (2 + max(2 * base(2 ** 8), 2 ** 8 * base(2 ** 65))))
