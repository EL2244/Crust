"""Yedoma's key generation: the chance that a slot keeps fewer than its c coefficients (specs/yedoma.md, section 8, steps 1 and 4).

A lane is dropped with chance 61/1021 (Lemma A6 of proofs/yedoma.md), apart from all other lanes, and a slot has at least
n = 5 ceil((c + c // 16 + 3 isqrt(c) // 2 + 8) / 5) lanes. The tail is summed in exact integers.
With one slot on a circulant code, whole groups fill the 616 lines modulo q up to a multiple of the size of the code. The
figures 2^-69 and 2^-68 in lean/ExactSeeds take 630 such lines.

Run: python3 yedoma_keygen_tail.py
"""
import sys
from fractions import Fraction
from math import comb, isqrt, log2

P, DROP, TOTAL = 1021, 61, 2816


def lanes(c):
    return 5 * -(-(c + c // 16 + 3 * isqrt(c) // 2 + 8) // 5)


def tail(n, c):
    """log2 of the chance that more than n - c of n lanes are dropped."""
    term, total = comb(n, n - c + 1) * DROP ** (n - c + 1) * (P - DROP) ** (c - 1), 0
    for k in range(n - c + 1, n + 1):
        total += term
        term = term * (n - k) * DROP // ((k + 1) * (P - DROP))
    x = Fraction(total, P**n)
    return log2(x.numerator) - log2(x.denominator)


sizes = sorted({(k, TOTAL * (s + 1) // k - TOTAL * s // k) for k in range(1, 33) for s in range(k)})
rows = [(tail(lanes(c), c), k, c, lanes(c)) for k, c in sizes]
print("slots | coefficients of a slot | lanes | log2 of the chance of too few")
for t, k, c, n in rows:
    if k in (1, 2, 3, 5, 9, 32):
        print(f"{k} | {c} | {n} | {t:.1f}")
worst, short = max(rows), tail(lanes(TOTAL) - 5, TOTAL)
print(f"the worst over 1 to 32 slots: 2^{worst[0]:.1f}, at {worst[2]} coefficients")
filled = {size: -(-lanes(TOTAL) // 5 // size) * size for size in (9, 11, 13, 15, 17, 25)}
print("size of the code | lines modulo q | log2 of the chance of too few")
for size, g in filled.items():
    print(f"{size} | {g} | {tail(5 * g, TOTAL):.1f}")
checks = [("each slot fails with chance under 2^-27", worst[0] < -27),
          (f"control: with one line less, one slot has 2^{short:.1f}, which is not under 2^-27", short > -27),
          ("among nine the 621 lines fail with chance between 2^-43 and 2^-42", filled[9] == 621 and -43 < tail(5 * 621, TOTAL) < -42),
          ("630 lines fail with chance under 2^-69", tail(5 * 630, TOTAL) < -69)]
for name, ok in checks:
    print("ok  " if ok else "FAIL", name)
sys.exit(0 if all(ok for _, ok in checks) else 1)
