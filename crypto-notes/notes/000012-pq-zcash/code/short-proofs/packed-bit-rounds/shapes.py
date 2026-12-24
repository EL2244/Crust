#!/usr/bin/env python3
"""Round errors of Theorem 2 for the skew system's shapes in Section G, in exact rationals.

Thresholds and certificates are found as in ../blake3-leaf-proof/shapes.py.
"""

from fractions import Fraction
from functools import lru_cache
from math import isqrt, log2

q = 2**192
N_A, N_B = 2, 1  # lanes, and tables of linear constraints

# (name, nu, n_f, levels), where a level is (k, d, t, g)
SHAPES = [
    ("wallet proof", 11, 512, [(6, 12, 48, 18), (4, 12, 28, 19)]),
    ("2-to-1 merge", 12, 371, [(6, 14, 39, 19), (5, 13, 24, 21)]),
    ("16-to-1 and 8-to-1 merges", 15, 383, [(6, 12, 106, 18), (4, 11, 54, 18), (4, 10, 35, 15)]),
    ("first wrap", 12, 393, [(6, 15, 33, 24), (5, 15, 20, 22)]),
    ("block proof", 11, 334, [(6, 18, 21, 24), (4, 17, 17, 21)]),
    ("wallet proof with more queries", 11, 512, [(6, 12, 55, 18), (4, 12, 33, 16)]),
]

# The thresholds tried are A = ceil(sqrt(nD) (1 + 1/(2M))) for these M.
GRID = (3, 4, 6, 8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 4096)


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


@lru_cache(None)
def certificate(n, D, A):
    """The best (bound on bad challenges, m, b, H) found for length n, degree D and threshold A."""

    def counts(m):
        c = m * A
        b = (c - 1) // D
        s0 = (b + 1) * c - D * b * (b + 1) // 2
        s1 = c * b * (b + 1) // 2 - D * b * (b + 1) * (2 * b + 1) // 6
        return b, s0 - n * m * (m + 1) // 2, s1 - n * (m - 1) * m * (m + 1) // 6

    hi = 1
    while counts(hi)[1] <= 0:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if counts(mid)[1] > 0 else (mid, hi)
    found = []
    for percent in range(100, 260, 4):
        m = hi * percent // 100
        b, d0, d1 = counts(m)
        if d0 > 0:
            H = max(b, m, d1 // d0)
            assert (H + 1) * d0 > d1  # more unknowns than equations
            bound = (H * ((A - D) * 2 * b + (n - D) * (1 + 4 * D * b)) + b * (A - D + 1) * (n - D)) // (A - D)
            found.append((bound, m, b, H))
    return min(found)


def errors(nu, n_f, levels, Ms):
    """The front end's errors, each level's errors, and each level's (n, D, A, L, certificate)."""
    codes = []
    for l, (k, d, t, g) in enumerate(levels):
        n, D, M = t << d, (n_f << sum(later[0] for later in levels[l + 1 :])) - 1, Ms[l]
        A = -(-(isqrt(n * D * (2 * M + 1) ** 2 - 1) + 1) // (2 * M))
        assert A <= n and A * A > n * D
        codes.append((n, D, A, n * (A - D) // (A * A - n * D), certificate(n, D, A)))
    L0 = codes[0][3]
    front = {
        "rho": Fraction((N_A + 1) * 2 ** (nu + 6) * L0, q),
        "xi": Fraction(2 * L0, q),
        "alpha": Fraction((2 * N_A + N_B + 4) * L0, q),
        "lambda": Fraction(L0, q),
    }
    back = []
    for l, (k, d, t, g) in enumerate(levels):
        n, D, A, L, cert = codes[l]
        L_next = codes[l + 1][3] if l + 1 < len(levels) else 1
        e = {"combine": Fraction(cert[0], q - 1) + Fraction(2 * L, q)}
        if l:
            e["out-of-domain"] = Fraction(L * (L - 1) // 2 * codes[l - 1][1], q)
        e["query"] = (Fraction(A - 1, n) ** t + Fraction((t + 1) * L_next, q)) / 2**g
        back.append(e)
    return front, back, codes


def show(e):
    return ", ".join("%s %.2f" % (name, bits(x)) for name, x in e.items())


print("Errors are given as -log2.")
largest = []
for name, nu, n_f, levels in SHAPES:
    Ms = [64] * len(levels)
    for l in range(len(levels)):
        Ms[l] = min(GRID, key=lambda M: max(errors(nu, n_f, levels, Ms[:l] + [M] + Ms[l + 1 :])[1][l].values()))
    front, back, codes = errors(nu, n_f, levels, Ms)
    largest.append(max(x for e in [front] + back for x in e.values()))
    print("\n%s: largest error %.2f" % (name, bits(largest[-1])))
    print("  front end:", show(front))
    for l, (n, D, A, L, cert) in enumerate(codes):
        print("  level %d: %s" % (l, show(back[l])))
        print("    n %d, D %d, A %d, L %d, certificate %s" % (n, D, A, L, cert[1:]))

# The base system's largest tree: 2^19 wallet proofs, six levels of wide merges and two wraps.
wide = sum(8**i for i in range(6))
merges = wide * largest[2] + largest[3] + largest[4]
print("\ntree of 2^19 wallet proofs and %d merges:" % (wide + 2))
print("  sum of errors %.2f, merges alone %.2f" % (bits(2**19 * largest[0] + merges), bits(merges)))
