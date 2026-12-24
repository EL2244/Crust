#!/usr/bin/env python3
"""Prints each number that specs/graupel.md derives from its parameters.

Run: python3 code/calc/graupel/spec_numbers.py
"""
from fractions import Fraction
from math import ceil, log2, prod, sqrt

P, q = 769, 8380417
P4 = P**4
PRIMES = [
    232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401,
    378273281, 1001566721, 268477441, 269660161, 1002355201, 95208961, 94026241, 1000975361,
    536166401, 537349121, 266506241, 19909121, 20697601, 21091841, 16360961, 21880321,
    14784001, 24640001, 24837121, 13009921, 47308801,
    935925761, 931392001, 939079681, 939671041, 929420801]
STEP = [
    ([36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16],
     [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137]),
    ([40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16],
     [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140])]
K1, K2, E0 = 197256, 32876, 7661000000


def width(m):
    return (m - 1).bit_length()


def section_3():
    assert all(p % 197120 == 1 for p in PRIMES) and all(16 + sum(w) == 384 for w, _ in STEP)
    print("P^4", P4, "| log2 Q", round(log2(prod(PRIMES[:6])), 2), "| log2 Q'", round(log2(PRIMES[29] * PRIMES[30]), 2))
    squares = sum(2 * w * v * v for widths, values in STEP for w, v in zip(widths, values))
    deviation = sqrt(20480 * 2 * squares / P)
    kappa = [q * K1 / P4, q * K2 / P4]
    gamma0 = Fraction(17365 * 223 * 31483 * 123 * P4**2, 20480 * (17365 * 223 + 31483 * 123) * (K1 * q) ** 2)
    print("kappa", *[round(k, 6) for k in kappa], "| deviations of kappa x", *[round(k * deviation, 1) for k in kappa])
    print("gamma_0", round(float(gamma0), 7), "| log2 L", round(log2(2 * gamma0 * (kappa[0] * deviation) ** 2), 3))


def section_7():
    def row(level, special, degree):
        return sum(degree * width(p) // 8 for p in PRIMES[:level] + PRIMES[29:29 + special])
    small = [(1, 6, 0), (3, 6, 0), (20, 6, 2)]
    main = [(6, 29, 5), (6, 6, 2), (6, 29, 5), (6, 29, 5), (3, 9, 4), (7, 29, 5), (2, 18, 5), (3, 27, 5),
            (3, 29, 0), (5, 8, 0), (1, 6, 0)]
    total = 32 + sum(n * row(l, s, 15360) for n, l, s in small) + sum(n * row(l, s, 61440) for n, l, s in main)
    print("rows", sum(n for n, _, _ in small + main), "| table bytes", total, "| share bytes", row(6, 0, 15360))
    print("log2 chance that the zero rows fail", round(log2(sum(15360 / p**3 for p in PRIMES[:6])), 1))


def section_8():
    weights = sum((P4 + 2**i) >> (i + 1) for i in range(12))
    half = weights * (P4 // 2 + 1) % P4
    print("half the mask's weights", half, "| E_1", (half + E0) % P4)
    bound = 49 * (42200 + 4 * sqrt(1280) / 2)
    print("log2 error of ct_z", round(log2(bound) - log2(prod(PRIMES[:6])), 3))


def section_10():
    weights = [1, 6]
    while len(weights) < 19:
        weights.append(7 * weights[-1] - weights[-2])
    for use, last, k in [("y", 587 << 43, 43), ("y'", 765 << 42, 45), ("v, z", 611 << 43, 55), ("lock", 650 << 43, 54)]:
        print("deviation for", use, round(13.2 * sqrt(sum(w * w for w in weights + [last])) / 2**k, 6))


def section_14():
    for signers in (2, 3, 7, 17, 67, 128):
        bits = 4 if signers <= 8 else 3 if signers <= 32 else 2
        lock = ceil(11 * ceil(256 / bits) * signers / 8)
        rounds = [64 + 1536 * 14 // 8, 48 + 32 * (signers - 1), ceil(width(256 * P4) / 8),
                  lock + 1280 * width(256 * q) // 8]
        print("signers", signers, "| lock", lock, "| P3, R1, R2, R3 for one attempt", *rounds)


def appendix_a():
    def times(x, y):
        return (x[0] * y[0] + 7 * x[1] * y[1]) % P4, (x[0] * y[1] + x[1] * y[0]) % P4

    def power(x, e):
        out = (1, 0)
        for i in reversed(range(e.bit_length())):
            out = times(out, out)
            out = times(out, x) if e >> i & 1 else out
        return out

    def times5(x, y):
        grid = [0] * 5
        for i in range(4):
            for j in range(4):
                grid[(2**i + 2**j) % 5] += x[i] * y[j]
        return [grid[2**i % 5] - grid[0] for i in range(4)]

    root = power((7, 1), 3 * P**6)
    assert power(root, 197120) == (1, 0) and all(power(root, 197120 // r) != (1, 0) for r in (2, 5, 7, 11))
    zeta = [power(root, 512 * e) for e in range(385)]
    pi, bar = [-9, 16, -9, 16], [16, -9, 16, -9]
    pi4, bar4 = (times5(times5(x, x), times5(x, x)) for x in (pi, bar))
    assert times5(pi, bar) == [P] * 4
    d = sum((-1) ** i * zeta[55 * 3**i % 385][1] for i in range(6)) % P4
    c = sum(a * zeta[77 * 2 ** (i + 1) % 385][0] for i, a in enumerate(bar4)) % P4
    dropped = prod(PRIMES[i] for i in (6, 7, 8, 10, 11, 12, 12, 13, 13))
    print("pi^4", pi4, "| pibar^4", bar4)
    print("D", d, "| D mod P", d % P, "| C", c, "| F", 16 * pow(dropped, -1, P4) % P4)


for part in (section_3, section_7, section_8, section_10, section_14, appendix_a):
    part()
