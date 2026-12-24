#!/usr/bin/env python3
# Prints the figures of proofs/adaptive-moulin-majority.md: Tables 1, 2 and 4 and the numbers in its text.
# Run: python3 code/calc/security/adaptive-moulin-majority-numbers.py
# It ends with four checks against the specifications and one control that must fail.
# Expected output: adaptive-moulin-majority-numbers.out
from math import comb, cosh, log, log2, sinh, sqrt

q = 8380417
P = 240 * q * 2**13 + 1
K, Kq = P**4, q**8


def sets(m, f):
    """log2 of the number of subsets of at most f among m parties"""
    return log2(sum(comb(m, j) for j in range(f + 1)))


def up(a, b):
    return -(-a // b)


def folds(count):
    """M_1 and M_2 of the check"""
    m1 = min((2**j + up(count, 2**j), 2**j) for j in range(17))[1]
    return m1, up(count, m1)


def add(*bits):
    top = max(bits)
    return top + log2(sum(2.0 ** (b - top) for b in bits))


def packing(T, N, f):
    most = (N - 2 * f + 1) // 2
    k = up(256, up(256, most))
    return k, max(T, 2 * (f + k) - 1)


print("log2 of the fields of degree 4 and 8: %.2f, %.2f" % (log2(K), log2(Kq)))
rows = lambda d: log2(2944 / K**d + 1280 / Kq**d)  # a row test on one coin, at d times the degrees 4 and 8
tags = lambda d: log2((6000 + 2 * 738 / d) / K**d + (2700 + 2 * 162 / d) / Kq**d)
guesses = lambda d: log2(3 / K**d + 3 / Kq**d)
print("check %.1f, %.1f; rows %.1f, %.1f; tag test %.1f, %.1f; its guesses %.1f, %.1f; two coins for fit %.1f"
      % (22.1 - log2(K), 22.1 - 2 * log2(K), rows(1), rows(4), tags(1), tags(2), guesses(1), guesses(2),
         log2(2 * (2**22 / K) ** 2 + (2**18 / Kq) ** 2)))
outputs = lambda more, more_q=0: (6130 * 32 + 2816 + more) / K + (5632 * 32 + more_q) / Kq
three = outputs(160 * 8 * 32, 16 * (96 + 32 * (1 + 128)))  # specs/moulin-majority-three-rounds.md, section 2, at 128 signers
print("output values over their fields: %.2f, with the MAC values %.2f, with the values of three rounds %.2f"
      % (log2(outputs(0)), log2(outputs(1284 * 32 + 4)), log2(three)))
print("Table 1: T N f, guess, pairs; check at degree 4 (all forms, plain form), degree 8, fit first;")
print("         resharing at degrees 4 and 16, or tag test at degrees 4 and 8")
for T, N, f, helped in [(3, 5, 1, 0), (7, 10, 3, 0), (17, 25, 8, 0), (67, 100, 33, 0), (86, 128, 42, 0), (127, 128, 63, 0),
                        (2, 3, 1, 1), (3, 5, 2, 1), (13, 25, 12, 1), (34, 100, 33, 1)]:
    n = sets(N, f)
    plain = 2 * f + log2(2**-153.5 + (N - 2 * f - 1) * outputs(helped * (1284 * 32 + 4)))
    last = (add(n - 162, -174), add(n - 338, -349)) if helped else (2 * n - 164, 2 * n - 690)
    print("%3d %3d %2d  %5.1f %4.1f  %6.1f %6.1f %6.1f %6.1f  %6.1f %6.1f"
          % ((T, N, f, n, log2(N * (N - 1)), n - 153.5, plain, n - 329, add(log2(f + 1) - 153.5, n - 306)) + last))
void = min(N for N in range(4, 129) if 2 * sets(N, (N - (N - 1) // 3 - 1) // 2) >= 164)
print("row test for changing committees at degree 4: void from N =", void)

print("Table 2: ML-KEM term at Q = 2^128, D = 2^32, with 4 r D Q / 2^256 as the estimate of the advantage")
Q, D = 128, 32
for name, pairs, r in [("17 of 25, one key run", log2(600), 0), ("two committees of 128, 2^23 key runs", 16, 23),
                       ("2^20 keys, 2^8 senders, 2^23 key runs", 28, 23), ("changing committees, 25 parties, 2^41 runs", log2(600), 41)]:
    kem = add(2 + pairs + r + D + Q - 256, pairs + 2 + Q - 256)
    c = 1 + min(J * sinh(D * log(2) / (2 * J)) / sqrt(cosh(D * log(2) / (2 * J))) for J in range(1, 20))
    weak = log2((c * 2 ** (kem / 2) + 6 * 2 ** ((D + Q - 256) / 2)) ** 2 + 2**kem + 9 * 2 ** (D + Q - 256))
    print("%-44s alone %.1f, by Lemma N0-Q %.1f, Theorem 2 %.1f (void from Q = 2^%.0f)" % (name, kem, 2 + D + kem, weak, Q - weak))

extra = lambda m, f: (2 * (22 + 23) + (22 + 22 + 23) + (12 * 5.5 + 8 * 2.875) * (f - 1) / (f + 1)
                      + (4 * 5.5 + 8 * 2.875) * (m - f - 2) / (f + 1) + 32 * (m - 1))
print("Table 4: fit first, coins, sums, dealt values and the tags of one echo:",
      [round(extra(m, f) / 1e3, 1) for m, f in ((25, 8), (128, 42))], "kB")
word = 44 / 8
batch = {(17, 25): (23.51e6, 6.26e6), (67, 100): (25.73e6, 2.73e6), (86, 128): (25.94e6, 2.34e6)}  # specs/moulin-packed.md, section 7
for (T, N), (plain, packed) in batch.items():
    f = (T - 1) // 2
    v = 8 * sum(folds(72329 * 32))
    a = word * (v + v * (f - 1) / (f + 1))  # fold sums, and dealt masks sent under pads
    k, m = packing(T, N, f)
    c, groups = up(256, k), up(32, k)
    v = 8 * sum(folds(max(82 * 11 * c * 32 + 3457 * groups + c + 1, 2816 * 32)))
    b = word * (v + v * (T - f - 1) / (m - f))  # fold sums, and corrections for the masks
    print("degree 8 at %d of %d, 32 attempts: plain +%.0f kB (%.1f%%), packed +%.0f kB (%.1f%%)"
          % (T, N, a / 1e3, 100 * a / plain, b / 1e3, 100 * b / packed))

assert [packing(T, N, (T - 1) // 2) for T, N in batch] == [(5, 25), (16, 97), (22, 127)]
assert P == 16476570255361 and 22 - log2(K) < -153.5
assert folds(72329 * 32) == (2048, 1131)
square = lambda a, p: pow(a, (p - 1) // 2, p) == 1  # Z^(2^k) - a is irreducible iff a is no square, for p = 1 mod 4
assert P % 4 == 1 and q % 4 == 1 and not square(7, P) and not square(5, q) and square(49, P) and square(25, q)
print("checks against the specifications, and irreducible Z^(2^k) - 7 and Z^(2^k) - 5: pass")
print("control, a count of sets of exactly f:", "fails as wanted" if abs(sets(25, 8) - log2(comb(25, 8))) > 0.5 else "DID NOT FAIL")
