# seed_pairs.py : what Lemma 6 and published bounds give the polynomial-multiplier test.
# Integers and fractions decide; floats only print, rounded down.
from fractions import Fraction
from math import floor, isqrt, log2

Q = 2**64  # the field of the seeds

# name, log2 |F|, n, N, w, t, grinding; then bound (J) at s = 1 and at s = 2, each as
# A, (d1, d2) for d = 1, (d1, d2) for d = w - 1. All these certificates have omega = 1.
ROWS = [
    ("V", 128, 51200, 1472, 644, 25, 13, (26129, (2, 3), (2, 2005)), (20703, (3, 4), (2, 5419))),
    ("S", 128, 51200, 1578, 596, 25, 15, None, (21752, (2, 6), (2, 3660))),
    ("V'", 128, 53248, 1792, 644, 26, 17, None, (24468, (2, 4), (2, 2803))),
    ("S'", 128, 55296, 1930, 596, 27, 15, None, (24908, (2, 4), (2, 2838))),
    ("Pool", 192, 131072, 597, 96, 16, 16, (48788, (2, 10), (2, 1008)), (37967, (3, 12), (3, 1210))),
    ("Seal", 192, 229376, 608, 48, 14, 20, (88102, (2, 7), (2, 370)), (69174, (3, 9), (3, 437))),
    ("Big", 192, 16384, 1057, 48, 32, 14, None, (7964, (2, 4), (2, 201))),
    ("Mid", 192, 43008, 738, 96, 21, 16, (19287, (2, 4), (2, 407)), (15942, (3, 5), (3, 496))),
]


def bits(x):
    return "%.1f" % (floor(10 * (log2(x.denominator) - log2(x.numerator))) / 10)


def is_certificate(n, N, A, d, omega, d1, d2):
    unknowns = sum(max(omega * A - (N - 1) * i, 0) * max(d2 + 1 - d * i, 0) for i in range(d1 + 1))
    equations = n * sum((omega - i) * max(d2 + 1 - d * i, 0) for i in range(omega))
    return unknowns > equations


def count(n, N, A, d, d1, d2):
    """The bound E_d that a certificate gives."""
    D = N - 1
    return (2 * d1 - 1) * d2 + Fraction(n - D, A - D) * (d * d1 + d2 * (1 + 4 * D * d1)) + d * (n - D - 1) * d1


def least_count(n, N, A, d):
    """The least E_d over certificates with omega <= 4, d1 <= 12 and d2 <= 2^24, or Q if there is none."""
    best = Fraction(Q)
    for omega in range(1, 5):
        for d1 in range(1, 13):
            lo, hi = -1, 2**24
            if not is_certificate(n, N, A, d, omega, d1, hi):
                continue
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (lo, mid) if is_certificate(n, N, A, d, omega, d1, mid) else (mid, hi)
            best = min(best, count(n, N, A, d, d1, hi))
    return best


for name, lq, n, N, w, t, g, *listed in ROWS:

    def points(A):
        return (Fraction(A - 1, n) ** t + Fraction(t, 2**lq)) / 2**g

    def seeds(E1, Ew, s):
        return Fraction(E1) / Q + (Fraction(Ew) / Q) ** s

    unique = seeds(n, n * (w - 1), 1), points((n + N) // 2 + 1)
    print(name, "(U), s = 1: seeds", bits(unique[0]), "points", bits(unique[1]))

    for s, entry in enumerate(listed, 1):
        if entry:
            A, c1, cw = entry
            assert is_certificate(n, N, A, 1, 1, *c1) and is_certificate(n, N, A, w - 1, 1, *cw)
            e = seeds(count(n, N, A, 1, *c1), count(n, N, A, w - 1, *cw), s), points(A)
            print("  (J), s = %d: A %d seeds %s points %s weaker %s" % (s, A, bits(e[0]), bits(e[1]), bits(max(e))))
        else:  # no entry: balance the two rounds by search, and compare with (U)
            lo, hi, best = isqrt(n * (N - 1)), n, Fraction(1)
            while hi - lo > 1:
                A = (lo + hi) // 2
                e = seeds(least_count(n, N, A, 1), least_count(n, N, A, w - 1), s), points(A)
                best = min(best, max(e))
                lo, hi = (A, hi) if e[0] > e[1] else (lo, A)
            print("  (J), s = %d: best found %s, better than (U): %s" % (s, bits(best), best < max(unique)))

    # A ceiling for any number of pairs: balance the term E_1/Q alone against the points.
    lo, hi, best = isqrt(n * (N - 1)), n, Fraction(1)
    while hi - lo > 1:
        A = (lo + hi) // 2
        e = least_count(n, N, A, 1) / Q, points(A)
        best = min(best, max(e))
        lo, hi = (A, hi) if e[0] > e[1] else (lo, A)
    print("  (J), any s: best found %s" % bits(best))
