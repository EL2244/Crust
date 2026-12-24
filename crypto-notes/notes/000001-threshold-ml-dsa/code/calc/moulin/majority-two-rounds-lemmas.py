"""Constants in Lemmas 1 and 2 of proofs/moulin-two-rounds.md.

Run: python3 majority-two-rounds-lemmas.py   (under a minute)

Part 1 gives the mass of the vectors of the largest allowed weight with one given entry zero, exactly for n up to 12,288, and the chance
that a false link passes once half of this mass is taken from the chance 1/2 that a repetition fails. Part 2 gives the factor of the
shift of the honest roundings by Hoeffding's lemma, and the move of the mean under rounding down, with an exact count on small moduli.
"""
import sys
from fractions import Fraction
from math import comb, expm1, floor, log2

from _moulin import P, UNIT

failed = []


def want(words, good):
    print("ok  " if good else "FAIL", words)
    failed.extend([] if good else [words])


def mass(n, share=Fraction(11, 20)):
    """Among vectors of weight at most w = floor(share n), the part that has weight w and a zero at a given entry."""
    w, term, above = floor(share * n), comb(n, floor(share * n) + 1), 0
    for i in range(w + 1, n + 1):
        above += term
        term = term * (n - i) // (i + 1)
    return Fraction(comb(n - 1, w), 2**n - above)


bits = lambda x: log2(x.numerator) - log2(x.denominator)
print("1. The cap on the weight of a coin of the link")
at = {n: mass(n) / 2 for n in [*range(1000, 1400), *range(1536, 12289, 384)]}
worst = max(at, key=at.get)
print(f"half the mass: 2^{bits(at[12288]):.1f} at n = 12,288, and at most 2^{bits(at[worst]):.2f}, at n = {worst:,}")
want("under 2^-97 at n = 12,288, and under 2^-14 for n from 1,000 to 1,399 and each batch size above", at[12288] < Fraction(1, 2**97) and at[worst] < Fraction(1, 2**14))
want("20 more values lower the mass, so the first 20 sizes hold the largest", all(at[n + 20] < at[n] for n in range(1000, 1380)))
fail = Fraction(1, 2) - Fraction(1, 2**14)
tail = sum(comb(768, i) * fail**i * (1 - fail) ** (768 - i) for i in range(205))
print(f"768 repetitions that fail with 1/2 - 2^-14 fail 204 times or fewer with 2^{bits(tail):.2f}")
want("this lies under 2^-130", tail < Fraction(1, 2**130))
want("control: a cap at 0.51 n leaves over 2^-14 at n = 1,000", mass(1000, Fraction(51, 100)) / 2 > Fraction(1, 2**14))

print("2. The shift of the honest roundings, and rounding down")
factor = lambda f, m: log2(expm1(325 * (f + 1) * (P / m / UNIT) ** 2 / 2))
print(f"at M = 2^34 the factor lies within 2^{factor(42, 2**34):.2f} of 1 for f = 42 and 2^{factor(63, 2**34):.2f} for f = 63")
want("under 2^-50 and 2^-49.5; control: M = 2^33 is over", factor(42, 2**34) < -50 and factor(63, 2**34) < -49.5 and factor(42, 2**33) > -50)


def move(p, m):
    """The largest gap, over x in steps of 1/m, of the mean of floor(x - e/m) to x - (m - 1)/(2m), for e the difference of two uniform values in [0, p)."""
    return max(abs(sum(Fraction(p - abs(e), p * p) * ((x - e) // m) for e in range(1 - p, p)) - Fraction(x, m) + Fraction(m - 1, 2 * m)) for x in range(m))


pairs = [(421, 105), (431, 105), (473, 105), (1153, 210)]
print("exact gaps, in units of r:", *(f"{float(move(p, m)):.5f} at P = {p}, M = {m};" for p, m in pairs))
want("each lies under M/(8P); control: with no such e the gap is near 1/2", all(move(p, m) <= Fraction(m, 8 * p) for p, m in pairs) and move(1, 105) > Fraction(49, 100))
print(f"M/(8P) at M = P/4 is 1/32, or 2^{log2(1 / 32 / UNIT):.2f} on the scale of theta")
want("this lies under 2^-45.5, and 2^-49.5 + 2^-45.5 under 2^-45", log2(1 / 32 / UNIT) < -45.5 and 2**-49.5 + 2**-45.5 < 2**-45)
sys.exit(bool(failed))
