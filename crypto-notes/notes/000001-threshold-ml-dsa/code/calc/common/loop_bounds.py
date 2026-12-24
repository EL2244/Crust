"""The chance that a sampler of FIPS 204 passes the bound of code/common/mldsa, on a uniform stream.

Run: python3 loop_bounds.py
"""
from fractions import Fraction
from math import comb, log2


def bits(x):
    return log2(x.numerator) - log2(x.denominator)


def ball(tau, size):
    """SampleInBall has not placed tau values after size bytes, of which 8 hold the signs."""
    placed = [Fraction(1)] + [Fraction(0)] * tau
    for _ in range(size - 8):
        for n in range(tau - 1, -1, -1):
            moved = placed[n] * Fraction(257 - tau + n, 256)
            placed[n] -= moved
            placed[n + 1] += moved
    return 1 - placed[tau]


def short(tries, refused):
    """Fewer than 256 of the tries are kept."""
    return sum(comb(tries, j) * refused**j * (1 - refused) ** (tries - j) for j in range(tries - 255, tries + 1))


entry = short(336, Fraction(2**23 - 8380417, 2**23))
print(f"an entry of ExpandA, 336 candidates: 2^{bits(entry):.1f}")
for name, tau, k, l, eta in (("44", 39, 4, 4, 2), ("65", 49, 6, 5, 4), ("87", 60, 8, 7, 2)):
    bounded = short(2 * 481, Fraction(1 if eta == 2 else 7, 16))
    print(f"ML-DSA-{name}: SampleInBall at 256 bytes 2^{bits(ball(tau, 256)):.1f} (at 221 bytes 2^{bits(ball(tau, 221)):.1f}),",
          f"a matrix 2^{bits(k * l * entry):.1f}, the short vectors of a key 2^{bits((k + l) * bounded):.1f}")
