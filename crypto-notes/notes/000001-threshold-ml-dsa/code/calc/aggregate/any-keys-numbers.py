"""Numbers of specs/unregistered-keys.md: the cut on ExpandA, and counts of words from the verifiers' steps.

Run: python3 any-keys-numbers.py
"""
import importlib.util
from fractions import Fraction
from math import comb, log2
from pathlib import Path

spec = importlib.util.spec_from_file_location("counts", Path(__file__).with_name("_counts.py"))
counts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(counts)
dense, bottom, outer = counts.dense, counts.bottom, counts.outer

# One call of RejNTTPoly overruns if 280 draws of 23 bits hold fewer than 256 values below q.
keep = Fraction(8380417, 2**23)
one = sum(comb(280, k) * keep**k * (1 - keep) ** (280 - k) for k in range(256))
print(f"some of 30 polynomials needs more than 280 draws: 2^{log2(30) + log2(one.numerator) - log2(one.denominator):.2f}")

# nu: t, cap, lr, lv, len(MC), columns of O2 and O3, row bits of group 1, levels, words
INNER = {
    6: (20, 4, 13, 15, 11, 7, 60, 12, [(4, 6, 72), (4, 8, 52)], 81134),
    8: (25, 4, 14, 16, 11, 14, 60, 13, [(5, 6, 72), (4, 8, 52)], 94599),
    10: (34, 5, 15, 17, 12, 14, 34, 15, [(5, 7, 64), (5, 10, 44)], 107296),
}


def inner(nu, t, cap, lr, lv, mc, c2, c3, g1, levels):
    np, top, cells, lm, g0 = 14 + 2 * (2 ** (nu // 2) - 1), 22 - cap, lr + 1, 10, nu + 10
    words = 904 + 1 + 2560 + 1 + 26 * nu + 111 + 900 + 1 + 21 * (6 + nu) + 20
    words += t * (130 + np + 21 * (top // 2) + 7 * (top % 2)) + 901
    e = 4 * (lr + 1) + 5 + 1 + dense(5, mc + 1, 0) + 2 * cells + 2
    e += 2 * cells + 2 + sum(4 * (k + cells) + 4 for k in (1, 3, 5, 7))
    e += 2 * (4 + cells) + 46 + 2 * (cells + 4) + 1 + 2 * (lr + 7) + 65
    e += 2 * (lv + 1) + 2 + dense(7, lm, lv - lm + 1) + bottom(lv - lm + 4, lm) + 3
    e += dense(5, 6, 8) + 25 + 60 + dense(nu + 1, 10, 7) + bottom(nu + 4, 10) + 3 + 4 * (nu + 4) + 7
    e += 63 + 4 * nu + 6 + 24 + 15 + 4 + 47 + 44
    e += 64 + 14 + 2 * (g1 + 13) + 64 + 14
    (f0, r0, q0), (f1, r1, q1) = levels
    b0, b1 = q0.bit_length(), q1.bit_length()
    words += 4 * e + 7 * 2**b0 + 5 + 104 * (119 + 7 * (g0 + 4 - 7)) + 8 * f0
    size = g0 - f0
    words += 7 * 2**b1 + 5 + q0 * (4 * 2**f0 + 7 * (size + r0 - b0)) + 72 * (c2 + c3 + 14 * (g1 + 6 - 7)) + 8 * f1
    size += 1 - f1
    return words + 4 * 2**size + 1 + q1 * (4 * 2**f1 + 7 * (size + r1 - b1)) + 8 * size


for nu, (*p, want) in INNER.items():
    got = inner(nu, *p)
    assert got == want, (nu, got, want)
    print(f"inner proof at nu = {nu}: {got} words, {1 + 8 * (1 + 7 * 2 ** p[1] + 2928 + got)} bytes")
S1, F1 = [(6, 11, 411, 21), (5, 15, 86, 16)], [(6, 8, 342, 30), (5, 13, 402, 19)]
OUTER = {
    109: (20, 134, 1, 19, 376832, 401, S1, 180, 7538),
    111: (20, 134, 1, 19, 376832, 401, F1, 180, 8481),
    13: (20, 152, 1, 19, 294912, 401, S1, 180, 7643),
    15: (20, 152, 1, 19, 294912, 401, F1, 180, 8631),
    141: (20, 172, 1, 19, 212992, 401, [(6, 11, 214, 22), (5, 16, 86, 15)], 184, 7801),
    143: (20, 172, 1, 19, 212992, 401, [(6, 8, 342, 30), (5, 12, 86, 20)], 184, 8831),
    29: (22, 605, 2, 21, 1245184, 465, [(6, 9, 218, 26), (4, 12, 86, 20), (4, 16, 150, 15)], 192, 9482),
    31: (22, 605, 2, 21, 1245184, 465, [(6, 8, 87, 30), (4, 10, 86, 24), (4, 13, 402, 19)], 192, 10254),
    169: (22, 686, 2, 21, 851968, 465, [(6, 9, 469, 27), (4, 12, 86, 20), (4, 16, 150, 15)], 196, 9769),
    171: (22, 686, 2, 21, 851968, 465, [(6, 7, 471, 34), (4, 11, 85, 22), (4, 15, 150, 16)], 196, 10540),
}
for byte, (*p, want) in OUTER.items():
    _, nb, part = outer(*p)
    assert sum(part.values()) == want, (byte, sum(part.values()), want)
    print(f"system {byte}: NB {nb}, most words {want}")
*p, want = INNER[10]
p[2] += 1
assert inner(10, *p) != want
print("control: a changed count differs")
