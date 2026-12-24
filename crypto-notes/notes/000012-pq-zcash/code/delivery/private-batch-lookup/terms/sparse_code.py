#!/usr/bin/env python3
"""Lemma 1(b), evaluated exactly: log2 of the probability that some set of at most g among g' fixed rows is unsolvable,
in G slots over R rows.  Then the sums over the families of Proposition 2 (Appendix A)."""

from fractions import Fraction
from functools import lru_cache
from math import comb, log2


@lru_cache(None)
def band(g, G, R):
    """pi_j for j <= g: a combination of j rows vanishes in all slots of one band."""
    c = G // 8
    one = [Fraction(comb(R // c, i) * ((256**i + (-1) ** i * 256) // 257), 256**i) for i in range(g + 1)]
    p = one
    while c > 1:
        p = [sum(p[i] * p[j - i] for i in range(j + 1)) for j in range(g + 1)]
        c //= 2
    return [p[j] / comb(R, j) for j in range(g + 1)]


def eps(gp, g, G, R):
    return 16 * sum(comb(gp, j) * 256 ** (j - 1) * band(g, G, R)[j] ** 8 for j in range(1, g + 1))


lg = lambda t: log2(t.numerator) - log2(t.denominator)

if __name__ == '__main__':
    print("g of g' rows, slots, R: log2 eps")
    for gp, g, G, R in (
        (56, 56, 64, 2**10), (56, 56, 64, 2**13), (56, 56, 64, 2**18), (120, 120, 128, 2**10), (120, 120, 128, 2**15),
        (120, 120, 128, 2**17), (120, 120, 128, 2**18), (4096, 40, 128, 2**17), (8192, 40, 128, 2**17),
        (2**13, 4, 64, 2**13), (2**15, 4, 128, 2**15), (2**17, 16, 128, 2**17), (2**18, 16, 128, 2**18),
        (2**17, 24, 128, 2**17),
    ):
        print('%d of %d, %d, 2^%d: %.1f' % (g, gp, G, log2(R), lg(eps(gp, g, G, R))))
    small = 30 * eps(56, 56, 64, 2**13) + eps(2**13, 4, 64, 2**13)
    large = 30 * eps(120, 120, 128, 2**15) + eps(2**15, 4, 128, 2**15)
    print(
        'Tags, 30 lists and the short pass: %.1f in the shape of 64 slots, %.1f in one of 128, %.1f over one and two of these'
        % (lg(small), lg(large), lg(small + 2 * large))
    )
    for R in 2**17, 2**18:
        print(
            'Files at R = 2^%d, one list of 116 notes and the short pass: %.1f'
            % (log2(R), lg(eps(120, 120, 128, R) + eps(R, 16, 128, R)))
        )
