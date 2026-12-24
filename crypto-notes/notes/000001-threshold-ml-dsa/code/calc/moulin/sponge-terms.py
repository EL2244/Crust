#!/usr/bin/env python3
"""Numbers for proofs/sponge.md.

Run:  python3 sponge-terms.py

The error terms are copied from lean/Sponge/Def, Stmt under machine/shared/quorum, and from lean/SpongeEnd/Stmt,
lean/Moulin/Stmt and lean/Adaptive/Stmt under machine/quorum-65 and quorum-87. All advantages are set to zero. The counts of
Lemma 3 are those of lean/SpongeKem/Spread*. The steps of the solvers are counts by hand. Logarithms are binary."""
from fractions import Fraction as F
from math import ceil, log2

two = lambda e: F(2) ** e
lg = lambda x: log2(F(x).numerator) - log2(F(x).denominator)
up = lambda x: "trivial" if x >= 1 else str(next(e for e in range(ceil(lg(x)) - 1, 1) if x <= two(e)))
K, GAMMA = F(21, 20), two(-255)
SETS = {65: (195, 290), 87: (259, 364)}  # exponents of beta and of the chance of bad tables


def term(q): return (q + 1) * two(-254) + (q + 1) ** 2 * two(-509)
def term_long(q): return q * (q + 3) * two(-256)
def meet(k, q): return k * q * two(-256) + q * q * two(-512) + two(-279)
def sigma(q, n): return q * (n + 1) * two(-321) + (n + 1) ** 2 * two(-300) + q * q * two(-512)
def delta(q, n, c): return two(-278) + 65 * q * two(-262) + 6 * q * q * two(-512) + (c * (c + two(8) * n) + n * q * two(-239)) * GAMMA
def delta_a(q, n, c): return two(-278) + 17 * q * two(-259) + 85 * q * q * two(-512) + (c * (c + two(10) * n) + q * q * two(-253)) * GAMMA
def chi(u, nu): return u * (nu + two(110)) * two(-384)


def static(level, q, n, k, r, g):
    b, e = (two(-x) for x in SETS[level])
    few = q + two(33) * (n + 1)
    oracles = K * (g * (b + sigma(few, n)) + delta(few, n, k * r))
    perm = K * (g * (b + sigma(few, n)) + delta(few + 3 * q, n, k * r) + meet(k, few) + 2 * e) + term(few)
    return oracles, perm, term(few), K * meet(k, few), term_long(few)


def adaptive(level, q, n, k, r, g, nu):
    b, e = (two(-x) for x in SETS[level])
    few = q + two(34) * (n + 1)
    oracles = K * (g * (b + sigma(few, n)) + chi(n, nu) + delta_a(few, n, k * r))
    perm = K * (g * (b + sigma(few, n)) + chi(n, nu) + delta_a(few + 3 * q, n, k * r) + meet(k, few) + e) + term(few)
    return oracles, perm


print("1. Lemma 1: the chance of a stop, as counted, lies under the term")
counted = lambda q: (3 * q + 2) * two(-256) + (5 * q * q + 7 * q) * two(-512) + 4 * q * q * two(-1344)
print("ok" if all(counted(two(e)) <= term(two(e)) for e in range(256)) else "FAIL", "at all powers of two up to 2^255")
print("least log Q at which the term reaches 1:", min(e for e in range(300) if term(two(e)) >= 1),
      "| on inputs of any length:", min(e for e in range(300) if term_long(two(e)) >= 1))

print("2. Terms beside the advantages, rounded up; k = r = g = 2^10, g0 = 1, l = 0, u = n, nu = 2^127")
print("set, log Q, log n | static: oracles, permutation | adaptive: oracles, permutation | static parts: sponge, meeting, sponge on any length")
for level in SETS:
    for q, n in [(64, 40), (64, 59), (128, 40), (128, 59)]:
        s = static(level, two(q), two(n), two(10), two(10), two(10))
        a = adaptive(level, two(q), two(n), two(10), two(10), two(10), two(127))
        print(level, q, n, "|", up(s[0]), up(s[1]), "|", up(a[0]), up(a[1]), "|", *map(up, s[2:]))
print("with Proposition 4 at x = 2^9 n, without k r times the failure rate: set, log Q, log n | static, adaptive")
for level in SETS:
    c, e = two(20), two(-SETS[level][1])
    for a, b in [(64, 40), (64, 59), (128, 40)]:
        q, n = two(a), two(b)
        s = static(level, q, n, two(10), two(10), two(10))[1] + K * (c * (two(10) + two(9) * n) * GAMMA + (c + 1) * e)
        t = adaptive(level, q, n, two(10), two(10), two(10), two(127))[1] + K * (c * (two(10) * n * GAMMA + (4 * q + two(34) * (n + 1)) * two(-256)) + (c + 1) * e)
        print(level, a, b, "|", up(s), up(t))
print("1.05 k r times the failure rates of FIPS 203:", *(f"{lg(K) + 20 - x:.1f}" for x in (164.8, 174.8)))
print("one committee, one try of key generation (k = r = N, one key): set, N, log Q, log n | oracles, permutation, bits lost")
for level in SETS:
    for N in (5, 25, 128):
        s = static(level, two(128), two(40), N, N, 1)
        print(level, N, 128, 40, "|", f"{lg(s[0]):.1f} {lg(s[1]):.1f} {lg(s[1] / s[0]):.1f}")

print("3. Lemma 3")
q = 3329
noise = {-2: 1, -1: 4, 0: 6, 1: 4, 2: 1}
compress = lambda d, x: ((2 ** (d + 1) * (x % q) + q) // (2 * q)) % 2 ** d
def likeliest(d):
    best = 0
    for a in range(q):
        cells = {}
        for e, w in noise.items():
            cells[compress(d, a + e)] = cells.get(compress(d, a + e), 0) + w
        best = max(best, max(cells.values()))
    return best
print("a flipped message bit changes v:", all(compress(d, x) != compress(d, x + 1665) for d in (4, 5) for x in range(q)))
print("largest chance, in sixteenths, that the noise gives one compressed value: 11 bits", likeliest(11), "| 10 bits", likeliest(10))
print("ML-KEM-1024, three coins:", f"{lg(two(1024) * F(10, 16) ** 2048):.1f}", "| the same union bound on two coins is trivial:", f"{lg(two(768) * F(10, 16) ** 1024):.1f}")
widest = max(min((x - y) % q, (y - x) % q) for x in range(q) for y in range(x - 8, x + 9) if compress(10, x) == compress(10, y))
trio = max(sum(w * noise.get(x + i, 0) * noise.get(x + j, 0) for x, w in noise.items()) for i in range(-4, 5) for j in range(-4, 5))
lack = F(4349, 14336) ** 560 * 7 ** 217
row = F(7 ** 256, q ** 92) + 3 * lack
far, near = two(768) * row ** 3, two(768 + 218) * F(173, 2048) ** 384
print("ML-KEM-768: widest gap in a cell", widest, "| two given differences", F(trio, 4096), "| patterns over the matrix",
      f"{lg(F(7 ** 256, q ** 92)):.1f}", "| short stream", f"{lg(lack):.1f}", "| one entry", f"{lg(row):.2f}")
print("ML-KEM-768: far coins", f"{lg(far):.1f}", "| near coins", f"{lg(near):.1f}", "| sum", f"{lg(far + near):.1f}")

print("4. Steps of the solvers for look-ups and for spelling paths, forged messages up to 2^32 bytes")
cap = 2 ** 26 + 2 ** 32 // 136
print("log of the cap on blocks", f"{lg(cap):.1f}", "| of the bytes spelled for one call", f"{lg(544 * cap):.1f}")
print("log Q, log n | lists, maps (static, rounded up, with the look-ups for honest calls, without running them)")
for e, n in [(64, 40), (64, 59), (128, 40)]:
    w = 4 * two(e) + two(33) * (two(n) + 1)
    print(e, n, "|", ceil(lg(68 * cap * w * w)), ceil(lg(544 * cap * two(e) + w)))
print("bits lost on maps, at 8 gates a byte and 2^19.2 for a permutation, l = 0 and 2^32:", *(f"{lg(8 * 544 * c) - 19.2:.1f}" for c in (2 ** 26, cap)))
print("any length, factors of Q^3 on lists and of Q^2 on maps:", ceil(F(16 * 136, 6)), 4 * 136 // 2)
