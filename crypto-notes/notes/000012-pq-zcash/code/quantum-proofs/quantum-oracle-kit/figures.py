#!/usr/bin/env python3
"""The page's bounds, evaluated at its default counts. Every figure is a logarithm to base 2."""

from math import exp, log2, sqrt

KEYS, DEPTH = 40, 62  # secrets that share a public input; the depth of PD
CALLS, ROUNDS = 52, 40  # calls and rounds of honest verifiers


def reaches(bound, level=1.0):
    """log2 of the T at which an increasing bound(T) reaches the level."""
    lo, hi = 0.0, 400.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < level else (lo, mid)
    return hi


def k3a(T, D, bits):
    return 2 * sqrt(min(D, T) * T * 2.0 ** (KEYS - bits))


def k3b(T, bits):
    return 2 * sqrt(T * 2.0 ** (KEYS - bits))


def k5(T, bits):
    return 4 * T * T * 2.0 ** (KEYS - bits)


def overlap(bits):
    return 2.0 ** (2 * KEYS - bits - 1)


ANY, PD = float('inf'), 2.0**DEPTH
print('K1: 2 D sqrt(P) reaches 1 at depth 2^62 for P = %.1f' % (-2 * (DEPTH + 1)))
print(
    'K3a, 2^40 keys of 256 bits, reaches 1: any depth %.1f, depth 2^62 %.1f, classical %d'
    % (reaches(lambda T: k3a(T, ANY, 256)), reaches(lambda T: k3a(T, PD, 256)), 256 - KEYS)
)
print(
    'K3a: least key bits for 2^128 queries at any depth %d' % next(k for k in range(999) if k3a(2.0**128, ANY, k) <= 1)
)
for bits in 256, 128:
    print(
        'K3b, 2^40 strings of %d bits: overlap %.1f, first term reaches 1 at %.1f'
        % (bits, log2(overlap(bits)), reaches(lambda T: k3b(T, bits)))
    )
derived = lambda D: reaches(lambda T: k3b(T, 256) + overlap(256) + 2 * k3a(T, D, 256) + 2 * overlap(256))
print('K3b with strings derived from keys reaches 1: any depth %.1f, depth 2^62 %.1f' % (derived(ANY), derived(PD)))
print('K4d: the constant 40 exp(2) of Chung, Fehr, Huang and Liao is %.1f (not a logarithm)' % (40 * exp(2)))
print(
    'K5 at 2^64 sequential queries %.1f, K3a %.1f; K5 reaches 1 at %.1f; it passes K3a at depth 2^62 at %.1f'
    % (
        log2(k5(2.0**64, 256) + overlap(256)),
        log2(k3a(2.0**64, ANY, 256)),
        reaches(lambda T: k5(T, 256)),
        reaches(lambda T: k5(T, 256) / k3a(T, PD, 256)),
    )
)
print('K6: 4 q^2 at q = 2^64, 2^128: %d, %d' % (2 + 2 * 64, 2 + 2 * 128))
for name, cost in ('ML-DSA-65', 165), ('ML-DSA-87', 229):  # quantum core-SVP costs of conventions.md
    print('K6: 4 q^2 reaches the cost 2^%d of %s at q = %.1f' % (cost, name, reaches(lambda q: 4 * q * q, 2.0**cost)))
term = (CALLS + ROUNDS) / 2 + (log2(6) - 128) / 2
print(
    'S4: sqrt(D_C l) = %d; at a = 6 * 2^-128 the term is %.1f, its square %.1f; classical count %d'
    % ((CALLS + ROUNDS) / 2, term, 2 * term, CALLS - 128)
)
