"""The share of stock keys that meet the key tests of Serac and Frazil, the losses at this share, and the sizes of terms (proofs/serac-large-keys.md).

Run:  python3 serac_key_share.py        (about a minute)

Masses are integers in units of 2^-90. They are rounded down where a lower bound is wanted and up where an upper one is.
Closed forms are evaluated at 100 digits.
"""
import random
import sys
from fractions import Fraction as Fr
from math import comb, exp, factorial, log, log2

import mpmath as mp

mp.mp.dps = 100
ONE, SLOT, bad = 1 << 90, 200, []
TESTS = (("Serac", (5, 0), 9125, 10212485, Fr(1, 8), "0.0025", "0.0510", "0.94"), ("Frazil", (5, 6), 138100, 1912958658, Fr(25), "0.0080", "0.0104", "0.98"))
THETA = Fr(256 * 20, 3)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def product(a, b, n, up):
    """The first n masses of a sum of two independent variables on 0, 1, 2, ..., by one product of long integers."""
    pack = lambda v: int.from_bytes(b"".join(x.to_bytes(SLOT // 8, "little") for x in v), "little")
    raw = (pack(a) * pack(b)).to_bytes((len(a) + len(b)) * SLOT // 8, "little")
    out = [int.from_bytes(raw[i * SLOT // 8:(i + 1) * SLOT // 8], "little") for i in range(min(n, len(a) + len(b) - 1))]
    return [-(-x >> 90) if up else x >> 90 for x in out]


def power(a, e, n, up):
    out = None
    while e:
        if e & 1:
            out = a if out is None else product(out, a, n, up)
        e >>= 1
        if e:
            a = product(a, a, n, up)
    return out


print("1. A coefficient lies under the normal of its variance in the order of cubes")
sd = mp.sqrt(mp.mpf(20) / 3)
normal = lambda t: sd ** 3 * (((t / sd) ** 2 + 2) * mp.npdf(t / sd) - (t / sd) * ((t / sd) ** 2 + 3) * mp.erfc(t / sd / mp.sqrt(2)) / 2)
flat = lambda t: sum(max(s - t, 0) ** 3 for s in range(-4, 5)) / 9
gap = min(normal(mp.mpf(i + 1) / 100) - flat(mp.mpf(i) / 100) for i in range(400))
check("the variance is 20/3, and on each step of 0.01 up to 4 the normal at its right end passes the coefficient at its left end, by %.3f or more" % (int(gap * 1000) / 1000), Fr(sum(s * s for s in range(-4, 5)), 9) == Fr(20, 3) and gap > 0)
check("control: the closed form meets the integral at 1.3", abs(normal(mp.mpf("1.3")) - mp.quad(lambda x: (x - mp.mpf("1.3")) ** 3 * mp.npdf(x / sd) / sd, [mp.mpf("1.3"), 10, 60])) < 1e-20)
check("control: a normal does not lie under the coefficient", flat(0) < normal(0))

print("2. The sum of squares as a spread of 128 values")
rnd, roots = random.Random(1), [mp.expjpi(mp.mpf(2 * k - 1) / 256) for k in range(1, 129)]
mp.mp.dps = 30
key = [([rnd.randrange(-4, 5) for _ in range(256)], w) for w in (1, 1, 12)]
G = [sum(w * sum(s[j] * (s[j - i] if j >= i else -s[256 + j - i]) for j in range(256)) for s, w in key) for i in range(256)]
P = [sum(w * abs(mp.polyval(s[::-1], z)) ** 2 for s, w in key) for z in roots]
check("on a drawn key the mean of the values is Gamma_0, Gamma_128 is 0, and Y_2 is 1/256 of the sum of squared distances from the mean", abs(sum(P) / 128 - G[0]) < 1e-12 and G[128] == 0 and all(G[256 - i] == -G[i] for i in range(1, 256)) and abs(sum((p - G[0]) ** 2 for p in P) / 256 - sum(g * g for g in G[1:128])) < 1e-6)
mp.mp.dps = 100


def density(n1, n2):
    """Terms (a, j, r) of the density of G(n1) + 12 G(n2), a sum of a x^(j-1) e^(-r x), by partial fractions of (1 + s)^-n1 (1 + 12 s)^-n2."""
    if not n2:
        return [(Fr(1, factorial(n1 - 1)), n1, Fr(1))]
    terms = []
    for (n, r), (m, t) in (((n1, Fr(1)), (n2, Fr(1, 12))), ((n2, Fr(1, 12)), (n1, Fr(1)))):
        for i in range(n):      # (s + t)^-m around s = -r
            terms.append((Fr(1, 12 ** n2) * comb(m + i - 1, i) * (-1) ** i / (t - r) ** (m + i) / factorial(n - i - 1), n - i, r))
    return terms


moment = lambda terms, k: sum(a * factorial(j - 1 + k) / r ** (j + k) for a, j, r in terms)
num = lambda x: mp.mpf(x.numerator) / x.denominator


def below(terms, v):
    """The integrals of x^k times the density over [0, v], for k = 0, 1, 2."""
    if v <= 0:
        return [mp.mpf(0)] * 3
    out = [mp.mpf(0)] * 3
    for r in {r for _, _, r in terms}:
        x = num(r) * v
        e, part, t = mp.exp(-x), [], mp.mpf(1)
        for i in range(16):
            part.append(t + (part[-1] if part else 0))
            t *= x / (i + 1)
        for a, j, s in terms:
            if s == r:
                for k in range(3):
                    out[k] += num(a * factorial(j - 1 + k) / r ** (j + k)) * (1 - e * part[j - 1 + k])
    return out


def tail_of_squares(terms, c, h, y):
    """An upper bound on E(S - a)_+^3 / (y - a)^3 at the best a on the grid, for a sum S of 128 copies of (P - c)^2."""
    n = int(Fr(9, 10) * y / h)

    def short(x):      # E(x - T)_+
        d = mp.sqrt(x)
        lo, hi = below(terms, num(c) - d), below(terms, num(c) + d)
        m = [b - a for a, b in zip(lo, hi)]
        return x * m[0] - (m[2] - 2 * num(c) * m[1] + num(c) ** 2 * m[0])
    A = [mp.mpf(0), mp.mpf(0)] + [short(num(h) * i) for i in range(1, n + 2)]
    mass = [int(mp.ceil((A[i + 2] - 2 * A[i + 1] + A[i]) / num(h) * ONE)) + 1 for i in range(n)]
    S = power(mass, 128, n, True)
    t = [sum(comb(2 * k, i) * (-c) ** (2 * k - i) * moment(terms, i) for i in range(2 * k + 1)) for k in (1, 2, 3)]
    k1, k2, k3 = 128 * t[0], 128 * (t[1] - t[0] ** 2), 128 * (t[2] - 3 * t[0] * t[1] + 2 * t[0] ** 3)
    best = None
    for i in range(n // 2, n, n // 100):
        a = h * i
        whole = k3 + 3 * k2 * (k1 - a) + (k1 - a) ** 3
        b = (whole + Fr(sum(m * (i - j) ** 3 for j, m in enumerate(S[:i])), ONE) * h ** 3) / (y - a) ** 3
        best = (b, a) if best is None or b < best[0] else best
    return best, k1, Fr(sum(mass), ONE)


print("3. The two tails")
one = [0] * 17
for s in range(-4, 5):
    one[s * s] += ONE // 9
first, share = power(one, 1280, 20481, False), {}
over = lambda x: "%.5f" % (-(-x * 10 ** 5 // 1) / 10 ** 5)      # rounded up
for name, (n1, n2), y1, y2, h, tail1, tail2, claim in TESTS:
    if n2:
        second, run = power(one, 256 * n2, y1 // 12 + 1, False), [0]
        for m in first:
            run.append(run[-1] + m)
        low = Fr(sum(m * run[min(len(first), y1 - 12 * b + 1)] for b, m in enumerate(second)), ONE * ONE)
    else:
        low = Fr(sum(first[:y1 + 1]), ONE)
    terms = density(n1, n2)
    mean = n1 + 12 * n2
    check("%s: the density has mass 1, mean %d and variance %d" % (name, mean, n1 + 144 * n2), moment(terms, 0) == 1 and moment(terms, 1) == mean and moment(terms, 2) - mean ** 2 == n1 + 144 * n2)
    (b, a), k1, total = tail_of_squares(terms, Fr(104, 100) * mean, h, 256 * y2 / THETA ** 2)
    share[name] = 1 - (1 - low) - b
    print("   %s: the cap on Y_2 is %.1f in units of the spread, whose mean is %.1f, and the best a is %.1f" % (name, 256 * y2 / THETA ** 2, k1, a))
    check("%s: Y_1 passes its cap with chance %s at most, under %s, and Y_2 with chance %s at most, under %s" % (name, over(1 - low), tail1, over(b), tail2), 1 - low < Fr(tail1) and b < Fr(tail2) and total < 1 + Fr(1, 10 ** 9))
    check("%s: at least %.4f of keys pass, so %s or more" % (name, int(share[name] * 10 ** 4) / 10 ** 4, claim), share[name] > 1 - Fr(tail1) - Fr(tail2) > Fr(claim))

draw = random.Random(2)
runs = [sum((draw.gammavariate(5, 1) - 5.2) ** 2 for _ in range(128)) for _ in range(40000)]
seen = sum(max(x - 731.9, 0) ** 3 for x in runs) / len(runs) / (897.6 - 731.9) ** 3
check("control: 40,000 drawn sums give %.3f for Serac's ratio" % seen, 0.04 < seen < 0.06)

print("4. Bits lost on key-only forgery, beside the count of keys, rounded up")
q, up = 8380417, lambda x: -(-100 * x // 1) / 100


def lost(level, cells, a, T, k=480):
    Lv = 9.05 * 843 / (3 * k * q / 2 ** 17)
    p0, lack = exp(2.0 ** -17 - Lv), 2.0 ** -68.7
    eps = 2.0 ** -41.5 + 2.0 ** -67.4 + 2 * lack + 2.0 ** -100
    step = 1.01 * (2 * a * 2.0 ** -81.5 + lack + a * eps ** 2 * (1 + p0 / (2 * (1 - p0))))
    return (2.0 ** 65 * step + T * 2.0 ** (67 - 89) + 6 * 2.0 ** (67 - 110)) / log(2) + (level + cells) / a


best = lambda level, cells, T, ks=(480,): max(min(lost(level, cells, a, T, k) for a in range(2, 1025)) for k in ks)
x = [best(level, 0, 132, (320, 384, 480)) for level in (128, 192)]
check("Serac, static, with no factor for the key: %.3f and %.3f on the worst scale, under the printed 0.31 and 0.38" % tuple(x), x[0] < 0.31 and x[1] < 0.38)
print("   the shares 0.94 and 0.98 cost %.3f and %.3f bit, and 0.99 costs %.3f" % tuple(log2(1 / s) for s in (0.94, 0.98, 0.99)))
for M, f, T in ((25, 8, 17), (34, 11, 23), (50, 16, 34), (64, 21, 43), (100, 33, 67), (128, 42, 86), (200, 66, 134)):
    cells = log2(comb(M, f))
    row = "Serac %.2f; %.2f (at 0.99: %.2f; %.2f), " % tuple(up(best(level, cells, T, (320, 384, 480)) + log2(1 / s)) for s in (0.94, 0.99) for level in (128, 192)) if M <= 100 else ""
    print("   adaptive, %d of %d: %sFrazil %.2f; %.2f (at 0.99: %.2f; %.2f)" % (T, M, row, *(up(b + cells / 256 + log2(1 / s)) for s in (0.98, 0.99) for b in (0.6875, 0.9375))))
check("control: at 0.99 the rows among 100 are the printed 0.41, 0.48 and 1.05", (up(best(128, log2(comb(100, 33)), 67, (320, 384, 480)) + log2(1 / 0.99)), up(best(192, log2(comb(100, 33)), 67, (320, 384, 480)) + log2(1 / 0.99)), up(0.6875 + log2(comb(100, 33)) / 256 + log2(1 / 0.99))) == (0.41, 0.48, 1.05))

SIZES = ((25, 8), (34, 11), (50, 16), (64, 21), (100, 33), (128, 42), (200, 66))
check("Frazil's rows round alike with the further factor 1 + 2^-13 of the run with no link", all(up(b + log2(comb(M, f)) / 256 + log2(1 / 0.98)) == up(b + log2(comb(M, f)) / 256 + log2((1 + 2 ** -13) / 0.98)) for M, f in SIZES for b in (0.6875, 0.9375)))
cells = log2(comb(100, 33))
print("   among 100 at 2^-128, adaptive less static: Serac %.2f, Frazil %.2f; the proofs for adaptive corruption, read for a fixed set: Serac %.2f, Frazil %.2f"
      % (up(best(128, cells, 67, (320, 384, 480)) + log2(1 / 0.94) - best(128, 0, 67, (320, 384, 480))), up(cells / 256 + log2((1 + 2 ** -13) / 0.98)), up(best(128, 0, 67, (320, 384, 480)) + log2(1 / 0.94)), up(0.6875 + log2((1 + 2 ** -13) / 0.98))))

print("5. Ranges in key generation, and the terms of the joined bound")
c0, top = 2 ** 20 - 8191, 8 * (16 ** 5 - 1) // 15
check("a line holds at most %d, the first name starts at %d, and the folded value lies in [%d, %d]" % (top, 8191 * 127, c0, c0 + top), 8191 * 127 <= c0 and c0 + top < q and top < 2 ** 20)
fold = lambda T: T % 2 ** 23 + 8191 * (T // 2 ** 23 + 1)
check("the fold gives Y + 2^20 at both ends of the range, for each multiple of q under 127 * 2^23", all(fold(y + c0 + m * q) == y + 2 ** 20 for y in (0, 1, top) for m in range(128) if y + c0 + m * q < 127 * 2 ** 23))
check("control: with 129 summands the fold can take its second name", any(fold(c0 + m * q) != 2 ** 20 for m in range(131) if c0 + m * q < 129 * 2 ** 23))
check("Y_1 and Y_2 lie under 20,480 and 2^36 for Serac, and under 315,392 and 2^44 for Frazil", 16 * 1280 == 20480 and 127 * 20480 ** 2 < 2 ** 36 and 16 * (1280 + 12 * 1536) == 315392 and 127 * 315392 ** 2 < 2 ** 44)
add = lambda *x: log2(sum(2.0 ** y for y in x))
for M, l in ((25, 260), (34, 258), (100, 256)):
    rings, link = add(2 - l, -11 * log2(q)), add(-9 * log2(q), log2(q + 1) + 43 - l)
    print("   Serac among %d: a call %.2f, a link %.2f; at 2^128 calls, 2^62 batches, 2^68 attempts and kits and 2^76 tests: calls %.1f, notes %.1f, links %.1f, locks %.1f, check keys %.1f, the end of a check %.1f, tests %.1f"
          % (M, log2(14) + rings, link, 128 + log2(14) + rings, -128, 62 + link, 128 - l, 69 + add(-l, -11 * log2(q)), 64 + rings, 76 - 256))
print("   Frazil, a call in a run with four rings of rows: %.2f" % (log2(14) + add(log2(3) - 256, -11 * log2(q))))
print("   failures of ML-KEM in a run for pair keys among 100: %.1f" % (-(-10 * (log2(100 * 99) - 174.8) // 1) / 10))
check("256 lines, or their groups of 24, 32, 48, 64 and 96 on the printed codes, fill no whole number of wires of 15, 18, 36, 44 and 68 values", all(256 % n and -(-256 // k) % n for n, k in ((15, 24), (18, 32), (36, 48), (44, 64), (68, 96))))

print("6. Streams from AES, at 2^62 names and 2^128 calls of an ideal cipher, rounded up: hidden keys, the search for one, keys of other streams alone, sigma at 2^20 blocks a stream")
check("a string of 23 bits is refused with chance under 2^-10", Fr(2 ** 23 - q, 2 ** 23) < Fr(1, 2 ** 10))
tenth = lambda x: -(-10 * x // 1) / 10
for M, f, g in ((25, 8, 2), (50, 16, 2), (100, 33, 2), (100, 33, 3), (200, 66, 2)):
    keys = lambda n: 62 + log2(comb(n, 2) + (g > 2) * comb(n, g) + n)
    hidden, every = keys(M - f), keys(M)
    print("   %d holders, keys of %d: %.1f, %.1f, %.1f, %.1f" % (M, g, tenth(hidden), tenth(add(128, every) + hidden - 256), tenth(every + hidden - 256), tenth(hidden + log2(1.01) + 40 - 129)))
sys.exit(1 if bad else 0)
