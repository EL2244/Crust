"""Helpers for the checks in this directory."""

import sys

from transcription import GF, PL


def ok(name, passed):
    """Report one check, and stop with an error if it failed."""
    if not passed:
        sys.exit("FAIL " + name)
    print("PASS " + name, flush=True)


def bits(data):
    """Bytes as a list of bits, least significant first."""
    return [(byte >> i) & 1 for byte in data for i in range(8)]


def to_bytes(v):
    """The inverse of bits."""
    return bytes(sum(v[8 * i + j] << j for j in range(8)) for i in range(len(v) // 8))


def gcd(a, b):
    """The greatest common divisor of two polynomials over F_2."""
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def irreducible(n):
    """Rabin's test for the field polynomial of degree n, whose prime factors are 2 and 3."""
    F, powers = GF(n, a8=2), [2]
    for _ in range(n):
        powers.append(F.mul(powers[-1], powers[-1]))
    return powers[n] == 2 and all(gcd(PL[n], powers[n // q] ^ 2) == 1 for q in (2, 3) if n % q == 0)
