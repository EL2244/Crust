"""Bits that a proof loses under adaptive corruption by guessing a set or one party.

Run: python3 adaptive-losses.py
"""
from math import comb, log2


def upto(n, f):
    return sum(comb(n, j) for j in range(f + 1))


print("T of N | T-1 of N | all sizes to T-1 | f = (T-1)//2 | f of N | all sizes to f | one of N | one of T | 2 C(N-a, f)")
for t, n in [(2, 3), (3, 5), (5, 5), (7, 10), (17, 25), (67, 100), (86, 128)]:
    f = (t - 1) // 2
    a = min(f, n - t)
    row = [comb(n, t - 1), upto(n, t - 1), comb(n, f), upto(n, f), n, t, 2 * comb(n - a, f)]
    b = [f"{log2(x):.1f}" for x in row]
    print(f"{t} of {n} | {b[0]} | {b[1]} | {f} | {b[2]} | {b[3]} | {b[4]} | {b[5]} | {b[6]}")
