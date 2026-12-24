#!/usr/bin/env python3
"""The fast history prover's search for a basis (Lemma B): the bound, and measured rates of random trials."""

import random
from fractions import Fraction
from math import log2

N = 192
POLY = 1 << N | 1 << 7 | 1 << 2 | 1 << 1 | 1  # GF(2^192) = GF(2)[x] / POLY


def mul(a, b):
    r = 0
    while b:
        low = b & -b
        r ^= a * low
        b ^= low
    while r >> N:
        high = r >> N
        r = (r & (1 << N) - 1) ^ high ^ high << 1 ^ high << 2 ^ high << 7
    return r


def power(a, e):
    r = 1
    while e:
        if e & 1:
            r = mul(r, a)
        a, e = mul(a, a), e >> 1
    return r


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            top = v.bit_length()
            if top not in pivots:
                pivots[top] = v
                break
            v ^= pivots[top]
    return len(pivots)


def products(vectors, challenges):
    for y in challenges:
        vectors = vectors + [mul(v, y) for v in vectors]
    return vectors


def subfield_element(bits, rng):
    """A random element of the subfield GF(2^bits)."""
    return power(rng.getrandbits(N), (2**N - 1) // (2**bits - 1))


def challenges(bits, rng):
    """Three challenges with independent monomials, the first k in GF(2^(2^k)) for bits = 2^k, or powers of one element."""
    while True:
        if bits == 'powers':
            y = rng.getrandbits(N)
            ys = [y, power(y, 2), power(y, 4)]
        else:
            inside = {1: 0, 2: 1, 4: 2, 8: 3}[bits]
            ys = [subfield_element(bits, rng) if i < inside else rng.getrandbits(N) for i in range(3)]
        if rank(products([1], ys)) == 8:
            return ys


def bound():
    """1/3 - E[(k-1)(k-2)(k-4)]/21, with the terms in the proof of Lemma B."""
    Q = Fraction(2) ** N
    rank_one = sum(Fraction(2**24, 2**d - 1) * 2 ** (24 * d) / Q for d in range(1, 8))
    close = lambda d: Fraction(255 * 254, 2**d - 1)
    rank_two = sum(close(16 - s) ** 2 * Q / 2 ** (24 * s) for s in (9, 10)) + 2**48 * Q / 2 ** (24 * 11)
    return Fraction(1, 3) * (1 - 3 / Q) - (1 + rank_one + rank_two) / 21


if __name__ == '__main__':
    # POLY is irreducible: x^(2^192) = x, and x^(2^96) - x and x^(2^64) - x are invertible
    assert power(2, 2**N) == 2 and all(power(power(2, 2**d) ^ 2, 2**N - 1) == 1 for d in (96, 64))
    b = bound()
    print(f'a random trial passes with probability at least {float(b):.4f}')
    fail = log2(1 - 0.284)
    print(
        f'2,000 trials at 0.284: all fail 2^{2000 * fail:.1f}, for some triple of challenges 2^{3 * N + 2000 * fail:.1f}'
    )
    rng, runs = random.Random(1), 10000
    names = {
        1: 'uniform challenges',
        'powers': 'y, y^2, y^4',
        2: 'span closed under GF(4)',
        4: 'span closed under GF(16)',
        8: 'span equal to GF(256)',
    }
    for bits, name in names.items():
        passed = 0
        for run in range(runs):
            if run % 100 == 0:
                ys = challenges(bits, rng)
            passed += rank(products([rng.getrandbits(N) for _ in range(24)], ys)) == N
        print(f'{name}: {passed} of {runs} trials pass, {passed / runs:.3f}')
