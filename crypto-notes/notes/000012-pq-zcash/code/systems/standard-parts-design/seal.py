"""Computed figures for the one-layer seal (Appendix F)."""
from math import ceil, log2, sqrt

P = 2.0 ** -256  # probability that a fresh digest takes a given value


def error(T, C, eps):
    """E(T, C): Theorem 2 of notes/recursion/flat-block-seal.md, at p = p'."""
    if T == 0:
        return C * eps + C * C * P / 2
    n = T + C
    root = (T * sqrt(2 * eps + 4 * eps ** 2 + 3 * n * P)
            + sqrt(C * eps) + C * sqrt(2 * n * P))
    return 8 / 9 * (1 + n * P) ** 2 * n ** 3 * P + root ** 2


def half(f):
    """log2 of the count at which the increasing function f reaches 1/2."""
    lo, hi = 0.0, 140.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2 ** mid) < 0.5 else (lo, mid)
    return lo


print("wallet proofs of 512 payments: %.1f MB" % (512 * (49171 + 93883) / 1e6))

print("\nF.2: log2 of the count at which E reaches 1/2")
for X in (4, 8):
    eps = 2.0 ** -(128 + X)
    print("  X = %d: classical %.1f; quantum %.1f, beside 2^64 classical calls"
          % (X, half(lambda C: error(0, C, eps)),
             half(lambda T: error(T, 2.0 ** 64, eps))))
    print("         320 T^2 eps, the leading term in ePrint 2025/2166: %.1f"
          % half(lambda T: 320 * T * T * eps))

eps = 2.0 ** -132
print("  X = 4, beside 2^80 classical calls: quantum %.1f" % half(lambda T: error(T, 2.0 ** 80, eps)))
print("  X = 4, beside one quantum query: classical %.1f" % half(lambda C: error(1, C, eps)))


def second(T, C, eps):
    """The second bound in Section E of notes/recursion/flat-block-seal.md."""
    n = T + C
    a, b = T * sqrt(3 * (eps + n * P)), sqrt(C * eps)
    return (a + 2 * sqrt(a * b) + 4.24 * b + sqrt(C * n * P + 2 * sqrt(C * T * n * P))) ** 2


for t in (0, 60):
    print("  X = 4, second bound, beside 2^%d quantum queries: classical %.1f"
          % (t, half(lambda C: second(2.0 ** t, C, eps))))


def tries(levels):
    """Expected grinding tries at the levels: for the queries, and for the folds."""
    return sum(2 ** gq for R, gq, gf in levels), sum(R * 2 ** gf for R, gq, gf in levels)


# The rate of grinding, from the two runs of format u6,1,1 in one-layer-seal/bench.out
# and tables.out: (rows folded, grinding for queries, for folds) at each level, and seconds.
at4 = [(7, 25, 27), (4, 23, 25), (4, 23, 22), (3, 22, 18)]
at0 = [(7, 23, 23), (4, 23, 21), (4, 22, 18), (3, 21, 14)]
rate = (sum(tries(at4)) - sum(tries(at0))) / (29.81 - 11.25)
# Format 3,9,8,4 in one-layer-seal/formats.out: R, n, a0, d, queries, grinding.
FORMAT = [(7, 14680064, 5613326, 967, 78, 24, 18), (4, 4194304, 750389, 655, 44, 23, 17),
          (4, 2097152, 132712, 321, 28, 21, 17), (4, 524288, 16622, 166, 23, 19, 16)]
queries, folds = tries([(R, gq, gf) for R, n, a0, d, t, gq, gf in FORMAT])
more = sum(ceil((136 - gq) / log2(n / (a0 + R * d - 1))) - t for R, n, a0, d, t, gq, gf in FORMAT)
print("F.2: X = 8 for 576 + 512 slots, counting the levels' grinding at %.0f million tries per second:" % (rate / 1e6))
print("  %.0f s more, or %.0f s and %d more queries if the queries keep their grinding"
      % (15 * (queries + folds) / rate, 15 * folds / rate, more))

print("\nF.2: rounds over GF(2^128) at X = 4")
for a in (1, 2, 3, 5, 7, 29, 63, 157, 254):
    ground = 4 + ceil(log2(a))
    print("  degree %3d, ground by %2d bits: error 2^-%.2f"
          % (a, ground, 128 + ground - log2(a)))
for name, a in (("F.2: ACC", 15), ("F.3: ACC2", 63)):
    print("%s over GF(2^192), degree %d: %.1f bits to spare"
          % (name, a, 192 - log2(a) - 132))

print("\nF.6: a bad seal of 137 kB for each constraint: %.1f GB" % ((21885 + 31902) * 137e3 / 1e9))
print("F.6: probability that the junk proofs miss a difference triggered by bits")
for name, trials, degree in (("P", 60000, 11), ("A", 160000, 13)):
    print("  %s: below e^-%.1f" % (name, trials / 2 ** degree))
