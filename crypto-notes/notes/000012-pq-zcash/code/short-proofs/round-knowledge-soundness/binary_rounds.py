#!/usr/bin/env python3
"""The rounds of the binary stack and the bits of their errors, for the page's example, plain and masked.

Bits are -log2 of the error before grinding, cut to one decimal. Bad folds are counted by Part 2 of the theorem
on the page on mutual correlated agreement, and lists by the page's list lemma.
"""

from fractions import Fraction as Fr
from math import comb, floor, isqrt, log2

F, E, TARGET = 2**128, 2**256, 128


def bits(error):
    error = Fr(error)
    return floor(10 * (log2(error.denominator) - log2(error.numerator))) / 10


def code(log_n, log_k, mu):
    """Length, threshold, list bound and bad folds at agreement (1 + 1/(2 mu)) sqrt(n k)."""
    n, k = 1 << log_n, 1 << log_k
    A = -(-(isqrt(n * k * (2 * mu + 1) ** 2) + 1) // (2 * mu))
    a, rho = Fr(A, n), Fr(k, n)
    bad = Fr(8, 3) * n * n / (k - 1) * Fr(2 * mu + 1, 2) ** 3
    return dict(n=n, k=k, A=A, a=a, L=(a - rho) // (a * a - rho), B=bad)


def front(m, m1, N, D, T, n, c, d, theta, k, e, L):
    """(message, error, grinding bits) for each round up to the one that hands the claims to WHIR."""
    r = [
        ('f', Fr(2**m * comb(L, 2), E), 0),
        ('y', Fr(2 * N, F), 20),
        ('root', Fr(1, F), 4),
        ('two children', Fr(2, F), 4),
    ]
    for depth in range(1, D, 2):
        r += [('quintic', Fr(5, F), 4)] * depth + [('four children', Fr(3 if depth + 2 < D else 2, F), 4)]
    r += [('nonce', Fr(c + T - 2 + n, F), 9)] + [('main sumcheck', Fr(d + 1, F), 4)] * n
    r += [('claimed values', Fr(k, F), 4), ('tensors', Fr(6 + theta, F), 4)] + [('quadratic', Fr(2, F), 4)] * m1
    return r + [('last value', Fr((e + 1) * L, E), 0)]


def whir(m, phases, grind):
    """phases: (bits folded, log2 of the length, mu, positions read). Later oracles take one sample, so J = 1."""
    r, prev = [], None
    for K, log_n, mu, t in phases:
        c = code(log_n, m - K, mu)
        if prev:
            r += [
                ('oracle', Fr(2**m * comb(c['L'], 2), E), 0),
                ('answer, %d positions' % prev[1], prev[0]['a'] ** prev[1] + Fr(c['L'] * (prev[1] + 1), E), grind),
            ]
        r += [('fold', (c['B'] + 2 * c['L']) / E, 0)] * K
        print('  phase: %d variables, %d folded, length 2^%d, agreement %.5f, list %d' % (m, K, log_n, c['a'], c['L']))
        prev, m = (c, t), m - K
    return (
        r
        + [('last message, %d positions' % prev[1], prev[0]['a'] ** prev[1], grind)]
        + [('final sumcheck', Fr(2, E), 0)] * m
    )


def decoder(c, entries):
    """Least Guruswami-Sudan multiplicity at the code's threshold, and the cost of interpolating for every entry."""
    n, k, A, mult = c['n'], c['k'], c['A'], 1
    while True:
        degree, conditions = (mult * A - 1) // (k - 1), n * mult * (mult + 1) // 2
        if (degree + 1) * mult * A - (k - 1) * degree * (degree + 1) // 2 > conditions:
            break
        mult += 1
    work = entries * conditions * (degree + 1) ** 2
    print('extractor: multiplicity %d, degree %d, 2^%.1f conditions per entry' % (mult, degree, log2(conditions)))
    print('  %d entries at (degree + 1)^2 operations a condition: 2^%.1f' % (entries, log2(work)))


PHASES, GRIND = [(5, 19, 1120, 76), (4, 18, 64, 39), (4, 17, 16, 26)], 16
PLAIN = dict(m=21, m1=20, N=300000, D=19, T=7, n=18, c=348, d=4, theta=3, k=7, e=4)
MASKED = dict(PLAIN, T=8, c=351, theta=4, e=5)
for name, p in (('plain', PLAIN), ('masked', MASKED)):
    print(name, p)
    rounds = front(L=code(19, 16, 1120)['L'], **p) + whir(p['m'], PHASES, GRIND)
    start = 0
    for i, r in enumerate(rounds):
        if i + 1 == len(rounds) or rounds[i + 1] != r:
            print('  %3d-%3d %-28s %6.1f + %d' % (start, i, r[0], bits(r[1]), r[2]))
            start = i + 1
    weakest = min(bits(err / 2**g) for _, err, g in rounds)
    print('  weakest round after grinding', weakest)
    assert weakest >= TARGET
decoder(code(19, 16, 1120), 2**5)
