"""Variants of Frazil as specified (proofs/frazil-variants-as-specified.md): each profile, table and position against the conditions of its proof.

Run: python3 frazil_variants_as_specified.py   (it reads four files in specs/ and one table in code/, and needs mpmath)
"""
import re
from fractions import Fraction as Fr
from math import comb, isqrt, log2
from pathlib import Path

from mpmath import ceil, mp, mpf, nint, sqrt

mp.prec = 500
TOP = Path(__file__).resolve().parents[3]
q = 8380417
P = 60392640 * q + 1
spec = lambda name: (TOP / "specs" / (name + ".md")).read_text()
say = lambda good, text: print(("ok   " if good else "FAIL ") + text)
lg = lambda x: log2(x.numerator) - log2(x.denominator)
nums = lambda s: [int(x.replace(",", "")) for x in re.findall(r"\d[\d,]*\d|\d", s)]
cells = lambda line: [c.strip() for c in line.strip().strip("|").split("|")][1:]
line = lambda text, start: next(x for x in text.split("\n") if x.startswith(start))


def chain(W, h):
    """The index of the chain of Commit for h honest members, and 100 times its variance. It checks that the last weight is in range."""
    want, a = -(-W // (17424 * h)), [1, 6]
    while len(a) < 20:
        a.append(7 * a[-1] - a[-2])
    m = max(i for i in range(20) if sum(x * x for x in a[:i]) < want)
    last = isqrt(want - sum(x * x for x in a[:m]) - 1) + 1
    assert last <= a[m]
    return m, 17424 * (sum(x * x for x in a[:m]) + last * last)


margin = lambda n0: mpf("10.9") * sqrt(n0) / 2 ** 22 + mpf(25 * (n0 + 1)) / P
level3 = lambda n0: int(ceil((mpf("9.13") * 3140 * sqrt(mpf(8) / 3) / 2 ** 17 + margin(n0)) * 2 ** 40))
W1 = 260 * (516 * q) ** 2 + 3200 * 1183 ** 2 * 4 ** 17
W2 = {16: 170 * (43 * q) ** 2 + 100 * 1200 ** 2 * 4 ** 16, 17: 170 * (86 * q) ** 2 + 100 * 1200 ** 2 * 4 ** 17}
wide = lambda W, h: h * chain(W, h)[1] >= W

print("1. Large groups")
t = spec("frazil-large")
sizes = [nums(c.replace(",", " ")) for c in cells(line(t, "| $`T`$ of"))]
slots = [nums(c) for c in cells(line(t, "| $`\\kappa`$;"))]
panels = [nums(c.replace(",", " ")) for c in cells(line(t, "| $`T_1, T_2"))]


def large(T, N, f, k, kz, T1, T2):
    g = f + k - 1
    parts = [(M, c) for c in range(1, k + 1) for M in range(2 * (f + c - 1) + 1, N + 1)]
    tests = {"slots": k == (N + 1 - 2 * f) // 2 >= 2 and N >= 2 * g + 1 and N + k <= 256 and kz == 2 ** (k.bit_length() - 1),
             "signers": 2 * f + 1 <= T <= N and T > g and 2 * T - N > f,
             "panels": g < T1 <= T2 <= N and T2 - f <= 140 and f + 1 <= 127,
             "list 4": g + k - 1 < N - f,
             "parts": all(f + c - 1 < min(T1, T, M) for M, c in parts),
             "chains": all(wide(W1, min(T1, M) - f) and wide(W2[17], min(T2, M) - f) for M, c in parts)}
    return [x for x, v in tests.items() if not v], len(parts)


for (T, N, f), (k, kz), (T1, T2, _) in zip(sizes, slots, panels):
    bad, n = large(T, N, f, k, kz, T1, T2)
    say(not bad, "%d of %d, %d: tests that fail: %s; %d parts" % (T, N, f, ", ".join(bad) or "none", n))
say(len(sizes) == 5 and large(67, 100, 33, 17, 16, 49, 68)[0] == ["panels", "parts"] and large(66, 100, 33, 17, 16, 50, 68)[0] == ["signers"], "five rows; controls: a panel of 49 and 66 signers among 100 are refused")
L = mpf(4) ** 17 / (mpf(8) / 3 * 516 * q)
g, lam = nums(re.search(r"g' = ([\d{},]+)", t).group(1).replace("{,}", ""))[0], nums(re.search(r"rceil = ([\d{},]+)", t).group(1).replace("{,}", ""))[0]
say(g == int(nint(mpf(2) ** 64 / (2 * 516 * q))) and lam == int(ceil(2 ** 64 * (mpf("9.13") * 3140 * sqrt(mpf(8) / 3) / 2 ** 17 + mpf(2) ** -30 / L))), "g' and the level are those of the proof")
a, b = (int(Fr(2 ** 40 * x, 9) + Fr(1, 2)) for x in (7, 8))
mass = [0] * 16
for j, (th, other) in enumerate([(a, 7)] * 3 + [(a, 8)] * 3 + [(a, 7), (b, 8), (0, 8)] + [(0, x) for x in range(7)]):
    mass[j], mass[other] = mass[j] + th, mass[other] + 2 ** 40 - th
worst = max(abs(Fr(9 * m, 2 ** 44) - 1) for m in mass[:9])
say(not any(mass[9:]) and worst < Fr(1, 2 ** 39), "the table of the key lies on 0 to 8, within a factor 1 + 2^%.1f of 1/9" % lg(worst))
call = 14 * (Fr(2, 2 ** 256) + Fr(1, q ** 11))
say(lg(call) < -248.8, "three check rings, for each call: %.2f" % lg(call))
pts = (TOP / "code" / "large-engine" / "src" / "points.rs").read_text()
IN, OUT = ([[int(x, 16) for x in re.findall(r"0x[0-9a-f]+", row)] for row in re.findall(r"\[([^\[\]]*)\]", re.search(r"pub const %s: .*?= \[(.*?)\n\];" % x, pts, re.S).group(1))] for x in ("IN", "OUT"))


def times(x, y):
    z = [0] * 15
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i + j] += u * v
    for i in range(14, 7, -1):
        for d in (4, 5, 7, 8):
            z[i - d] -= z[i]
    return [u % 2 ** 64 for u in z[:8]]


def rank2(rows):
    rows, n = [sum((u & 1) << i for i, u in enumerate(r)) for r in rows], 0
    while rows:
        top = rows.pop()
        if top:
            n, low = n + 1, top & -top
            rows = [r ^ top if r & low else r for r in rows]
    return n


def irreducible(m, n):
    """For a polynomial over GF(2) whose degree n is a power of two: x^(2^n) = x, and x^(2^(n/2)) - x has no common factor with it."""
    x = 2
    for i in range(n):
        if i == n // 2:
            u, v = m, x ^ 2
            while v:
                while u.bit_length() >= v.bit_length():
                    u ^= v << (u.bit_length() - v.bit_length())
                u, v = v, u
            if u != 1:
                return False
        x = int("0".join(bin(x)[2:]), 2)
        while x.bit_length() > n:
            x ^= m << (x.bit_length() - n - 1)
    return x == 2


out = lambda y: [sum(u * v for u, v in zip(row, y)) % 2 ** 64 for row in OUT]
unit = lambda i, n: [int(i == j) for j in range(n)]
kernel = [[(u - sum(c * row[i] for c, row in zip(out(unit(k, 8)), IN))) % 2 ** 64 for i, u in enumerate(unit(k, 8))] for k in (1, 2, 4, 5)]
say(all(out(times(IN[i], IN[j])) == [int(i == j == x) for x in range(4)] for i in range(4) for j in range(4)) and [sum(c) % 2 ** 64 for c in zip(*IN)] == unit(0, 8),
    "the maps in and out of the crate meet the equations of an embedding modulo 2^64")
say(rank2(kernel) == 4 and not any(any(out(k)) for k in kernel) and sum(times(unit(5, 8), unit(i, 8))[i] for i in range(8)) % 2 == 1, "the four unknowns of a zero cover span the kernel of out, and the trace of z^5 is odd")
say(irreducible(0x11B, 8) and irreducible(2 ** 256 + 0x425, 256) and not irreducible(2 ** 256 + 0x427, 256), "both moduli over the bits are irreducible; control: one more term is not")

print("\n2. Outside signers")
t, base = spec("outside-tables"), spec("frazil")
rows = {(int(N), int(f)): (int(T), int(k)) for T, N, f, k in re.findall(r"\| (\d+) of (\d+), (\d+) \| (\d+) \|", base)}
heads = [nums(c) for c in cells(line(t, "| $`M; h"))]
for (M, h), (T1, T2, _) in zip(heads, [nums(c.replace(",", " ")) for c in cells(line(t, "| $`T_1, T_2"))]):
    m = chain(W1, T1 - h)[0], chain(W2[16], T2 - h)[0]
    kit = -(-8 * (6 + 8 * (h + 1)) // 16) + 2 * (1 + 2 * (h + 1))
    say(rows.get((M, h)) == (2 * h + 1, M - 2 * h) and h + 1 <= T1 <= T2 <= M and M - 2 * h <= h + 1 and wide(W1, T1 - h) and wide(W2[16], T2 - h) and m[0] <= 11 and m[1] <= 10 and kit <= 128,
        "%d helpers, %d: a row of the base, makers, chains at %s, a kit in %d of 128 blocks" % (M, h, m, kit))
say(P % 4 == 1 and pow(31, (P - 1) // 2, P) == P - 1, "X^4 - 31 is irreducible modulo P, since 4 divides P - 1 and 31 is no square")
say(len(heads) == 10 and 64 * 128 < 2 ** 30 and 2 ** 57 * 768 <= 2 ** 67, "ten rows; attempts lie under the kits; 2^57 requests make at most 2^67 items")

print("\n3. The robust form")
t = spec("frazil-robust")
for f, T1, x in zip(range(1, 9), nums(" ".join(cells(line(t, "| $`T_1")))), nums(" ".join(cells(line(t, "| level less"))))):
    N, T = 3 * f + 1, 2 * f + 1
    m = chain(W1, T1 - f)[0], chain(W2[16], T - f)[0]
    say(392 * 10 ** 9 + x == level3(comb(N, f)) and f + 1 <= T1 <= T and wide(W1, T1 - f) and wide(W2[16], T - f) and m[0] <= 11 and m[1] <= 10 and comb(N, f) * (2 ** 26 - 1) + 8 < P,
        "f = %d: level, panels, chains at %s, no wrap in key generation" % (f, m))
spans = sorted([(0, 320), (320, 64)] + [(576 + 2 * j, 2) for j in range(25)] + [(640 + 2 * (32 * j + l), 2) for j in range(25) for l in range(j + 1, 25)])
say(all(x + n <= y for (x, n), (y, _) in zip(spans, spans[1:] + [(4352, 0)])) and 5 * (32 * 23 + 24) + 5 <= 4352, "keys of an attempt lie apart, up to block %d of 4,352, and so do the masks of sketches" % sum(spans[-1]))

print("\n4. Added terms at 2^128 calls, 2^70 items and 2^30 runs, as base-2 logarithms")
pick, page, spare = Fr(2 ** 128, 2 ** 420), Fr(3 * 2 ** 256, 2 ** 512), Fr(2 ** 12 * 2 ** 70 + 2 ** 14 * 2 ** 30, 2 ** 265)
for name, x in (("large groups", pick), ("outside signers", pick + page + spare),
                ("the robust form", pick + page + Fr(2 ** 128, 2 ** 256) + Fr(4 * 2 ** 256, 2 ** 512))):
    print("     %s: %.2f" % (name, lg(x)))
