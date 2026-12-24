#!/usr/bin/env python3
"""A small part of the specification of Pingo: a second program, written from its text alone.

Run: python3 pingo_sums.py rows        cover, Bt, half and Theta of each row (pingo.md, section 3 and line 3 of Shape)
     python3 pingo_sums.py constants   the same without cover
Unit tests hold these values as literals, in code/glaze/shared/src/shape.rs and relation.rs. Each printed line lists words
that stand in a row in the file, and code/tools/reference.py looks for them there. The program takes nothing from the crate.
On all rows omega^2 is 1200^2 / V2.
"""
import sys
from fractions import Fraction
from math import isqrt

from mpmath import mp, mpf

mp.prec = 640

# Table 1 of pingo.md, in its order: T, N, T', dev1, dev2, B.
TABLE = [
    (5, 5, 3, 115_000, 20_250, "0.0658"),
    (5, 7, 3, 115_000, 20_250, "0.0696"),
    (5, 7, 5, 115_000, 20_250, "0.0427"),
    (5, 9, 3, 115_000, 20_250, "0.0716"),
    (7, 10, 4, 117_500, 20_750, "0.0845"),
    (7, 10, 7, 115_000, 20_250, "0.0460"),
    (9, 13, 7, 117_500, 20_750, "0.0616"),
    (9, 13, 9, 117_500, 20_500, "0.0475"),
    (13, 19, 13, 117_500, 21_250, "0.0495"),
    (17, 25, 17, 117_500, 21_750, "0.0516"),
]

LN2 = mp.log(2)
DELTA = LN2 / 256
VARPI = 2**14 / DELTA


def real(fraction):
    """Return an exact fraction as a number of 640 bits."""
    return mpf(fraction.numerator) / mpf(fraction.denominator)


def floor(value):
    """Round down, and refuse a value too near an integer for 640 bits to decide."""
    below = mp.floor(value)
    assert mpf(2) ** -300 < value - below < 1 - mpf(2) ** -300
    return int(below)


def ceiling(value):
    return -floor(-value)


def nearest(value):
    return floor(value + mpf(1) / 2)


def variances(row):
    """Return V1 and V2 of a row."""
    _, _, active, dev1, dev2, _ = row
    return dev1**2 // active, dev2**2 // active - 5_592_406


def rows():
    """Return [cover, Bt, half, Theta] for each row of Table 1."""
    result = []
    for row in TABLE:
        v1, v2 = variances(row)
        omega_squared = max(Fraction(32 * 1183**2, v1), Fraction(1200**2, v2))
        cover = ceiling(VARPI**2 / real(1 - omega_squared))
        bt = floor(VARPI * real(Fraction(row[5])))
        half = nearest(2**26 * bt**2 * LN2)
        rational_part = 1 + Fraction("0.0226") * bt / 2**14
        theta = floor(2**63 * (real(rational_part) + real(Fraction(1, 10**5)) / DELTA))
        result.append([cover, bt, half, theta])
    return result


def main(part):
    if part == "rows":
        print(*(v for derived in rows() for v in derived))
    elif part == "constants":
        print(*(v for derived in rows() for v in derived[1:]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(*sys.argv[1:2] or [""])
