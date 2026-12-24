"""The count of lanes for the early test in one round (proofs/glaze-menu-rounds.md): integer points that pass K3 or K3', against Q^k."""
from fractions import Fraction
from math import ceil, lgamma, log, log2, pi, sqrt

import lasting_samples_levers as levers

Q = 2 ** 132 - 10239
DASH = [y for y in levers.CLASSES if y["hashed"]]


def points(m, radius):
    """log2 of a bound on the integer points of Z^m within this length: the volume of a ball that is longer by sqrt(m)/2."""
    return (m / 2 * log(pi) - lgamma(m / 2 + 1)) / log(2) + m * log2(radius + sqrt(m) / 2)


def bound(row, signers, anchor):
    """Rows, and the length that passes, with the room of 2^-25 for a late quotient."""
    m = row["m"] + 2 * anchor
    beta = ceil(Fraction(row["b1"] * m, row["m"])) if anchor else row["b1"]
    return m, sqrt(float((signers - Fraction(7, 8) if anchor else signers - 1) * beta)) * (1 + 2.0 ** -25)


def error(row, signers, anchor, k): return points(*bound(row, signers, anchor)) - k * log2(Q)


def lanes(row, anchor, goal=-215, signers=32): return next(k for k in range(1, 200) if error(row, signers, anchor, k) <= goal)


if __name__ == "__main__":
    for y in DASH:
        for a in (0, 1):
            print(y["slots"], a, bound(y, 32, a)[0], [round(points(*bound(y, s, a))) for s in (17, 25, 32)], lanes(y, a), [round(error(y, 32, a, k), 1) for k in (lanes(y, a) - 1, lanes(y, a))], [round(error(y, 25, a, k), 1) for k in (lanes(y, a) - 1, lanes(y, a))])
