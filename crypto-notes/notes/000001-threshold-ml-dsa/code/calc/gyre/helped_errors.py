"""Error terms of helped Gyre: spares that run out, and the term of one check (proofs/gyre-helped.md).

Run: python3 helped_errors.py
Chances are exact fractions. Bounds in bits are rounded to the safe side.
"""
import sys
from fractions import Fraction as F
from math import ceil, comb, log2

Q = 8380417
L, K = 1280, 1536
CAP = 2 ** 24  # shows and random sharings of one batch


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


def bits(x):
    return log2(x.numerator) - log2(x.denominator)


def short_of(need, spare):
    """The chance that more than spare of need + spare candidates, uniform on 23 bits, are q or more."""
    n, bad, whole = need + spare, 2 ** 23 - Q, 2 ** 23
    kept = sum(comb(n, j) * bad ** j * Q ** (n - j) for j in range(spare + 1))
    return F(whole ** n - kept, whole ** n)


def folds(n, chunks=16):
    """Folds of at most 16 chunks that bring n relations down to one."""
    count = 0
    while n > 1:
        n, count = -(-n // chunks), count + 1
    return count


def one_check(m, h, degree=16):
    """The sum over sets of at most h among m helpers of n / q^degree, at the cap, with 32 more for each fold."""
    return F(sum(comb(m, j) for j in range(h + 1)) * (CAP + 32 * folds(CAP)), Q ** degree)


xi, r = short_of(L, 12), short_of(K, 14)
spares = 1 - (1 - xi) * (1 - r)
print(f"spares run out: for xi {float(xi):.2e}, for R {float(r):.2e}, for a slot {float(spares):.2e}")
check("spares run out with chance about 10^-9", 5e-10 < spares < 2e-9, 5e-10 < short_of(L, 10) < 2e-9)

for m, h in ((25, 8), (25, 12), (100, 33), (128, 42), (128, 63)):
    print(f"one check, {m} helpers, at most {h} corrupt: 2^{bits(one_check(m, h)):.2f}")
check("under 2^-217 up to 128 helpers at h <= 63", one_check(128, 63) < F(1, 2 ** 217), one_check(128, 63) < F(1, 2 ** 218))
check("under 2^-229 up to 128 helpers at h <= 42", one_check(128, 42) < F(1, 2 ** 229), one_check(128, 42) < F(1, 2 ** 230))
first = next(m for m in range(128, 300) if one_check(m, (m - 1) // 2) > F(1, 2 ** 128))
print("the first count of helpers, with h = (M - 1) / 2 rounded down, at which one check passes 2^-128:", first)
print(f"coins in the extension of degree 8, 128 helpers, h = 63: 2^{ceil(bits(one_check(128, 63, 8)))}")
print("groups of a batch under the cap:", CAP // (136408 + 134872))
print("the most holders whose test of form has under 2^24 terms:", (CAP - 1) // 3124)
