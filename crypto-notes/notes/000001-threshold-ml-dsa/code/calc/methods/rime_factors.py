"""The factor r_H of Rime's counted reductions to MLWE and SelfTargetMSIS at two prices g of a permutation
(proofs/counted-reductions.md, and Table 12 of security/margins.md).

Run: python3 rime_factors.py
The formulas and tables are those of lean/Rime/Counted (units and tiers; ends and chain under Kept), for SHAKE256.
"""
import sys
from math import ceil, comb


def tiers(sis, t, n):
    k = t - 1
    cm = [1617, 6200 * n + 11900, 1533, 2, 0, 2176 * n + 6528, 1088, 0]
    toss = [8 * (144 + 32 * n) + 1, 15200 * n + 11300 + 11700 * k, 0, 0, max(1, n - 2) + 2 * k, 3264, 0, 0]
    if not sis:
        return [3, 0, 1], [[0, 15812, 0, 0, 1, 3264, 0, 1], [1489, 18200, 523, 2, 1, 6528, 0, 1], [1569, 5500 * n - 2800, 0, 0, 1, 0, 0, 0], cm, toss, [6657, 34800, 8716, 2, 0, 2176, 0, 0]]
    return [8, 1, 2], [[0, 77812, 0, 0, 2, 7616, 0, 2], [1489, 5500 * n + 15300, 523, 2, 2, 6528, 0, 1], cm, toss, [6657, 32500, 8716, 2, 0, 0, 0, 0],
                       [8 * (168 + 32 * n * (n + 1) + 4416 * comb(n, k)) + 1, 2250000, 0, 0, 0, 0, 0, 0]]


def tier(x, a, g, p):
    """Control, reads of tables and calls, and then the parts of the answer after the first."""
    x = x + [0] * 7
    return x[0] + (x[1] + x[2] * a) * a + x[3] * g + (x[4] + x[5] * a + x[6] * g) * (p - 1)


def whole(sis, t, n, g, a=100):
    c, ts = tiers(sis, t, n)
    units = lambda w, p: c[0] * w + c[1] * w * w.bit_length() + c[2] * g * (w // 1088) + sum(tier(x[1:], a, g, p) for x in ts if w >= x[0])
    return max(1 + 2 * units(8 * b + 1, p) / (g * (b // 136 + p)) for b in [*range(2000), ts[-1][0] // 8, 2**28 - 1] for p in (1, 2, 1000))


def kept(sis, t, n, g, a=100):
    short = [[x[0] // 8, 356 if n == 5 else 144 + 32 * n] + x[1:] for x in tiers(sis, t, n)[1][1:4 if sis else 5]]
    first, rest = ([71560, 0, 0, 2, 7616, 0, 2], [[832, 832, 31800, 8716, 2, 0, 1088], [272, 951, 10880]]) if sis else ([22130, 0, 0, 1, 3264, 0, 1], [[832, 832, 42810, 8716, 2, 0, 3264]])
    byte, bit = (24, 55) if sis else (16, 14)
    ends = lambda m, r, p: byte * r + bit * m.bit_length() + tier(first, a, g, p) + sum(tier(x[2:], a, g, p) for x in short + rest if x[0] <= 136 * m + r <= x[1])
    return max(1 + 2 * ends(m, r, p) / (g * p) for m in [*range(8), 2**21 - 1] for r in range(136) for p in (1, 2, 1000))


# Lean's rows, in tenths at g = 148,000: MLWE and SelfTargetMSIS, and the same with kept states
LEAN = {(2, 2): (106, 132, 181, 208), (2, 3): (107, 134, 185, 212), (2, 4): (90, 115, 208, 237), (2, 5): (98, 123, 232, 260), (3, 3): (128, 155, 226, 253),
        (3, 4): (104, 129, 250, 278), (3, 5): (112, 137, 274, 302), (4, 4): (118, 143, 292, 320), (4, 5): (125, 151, 315, 344), (5, 5): (139, 165, 357, 385)}
four = lambda t, n, g, a=100: [ceil(10 * f(sis, t, n, g, a)) / 10 for f in (whole, kept) for sis in (False, True)]
meets = lambda a: all(k - 1 <= 10 * x <= k + 1e-9 for (t, n), row in LEAN.items() for x, k in zip(four(t, n, 148000, a), row))
held = meets(100) and not meets(120)
print("ok  " if held else "FAIL", "control: the ten rows of Lean return within a tenth at addresses of 100 bits, and are passed at 120 bits")
print("T of N | MLWE, SelfTargetMSIS, and both with kept states, at g = 148,000 | at g = 65,536 (2^18 gates)")
for t, n in LEAN:
    print(f"{t} of {n} |", four(t, n, 148000), "|", four(t, n, 2**16))
sys.exit(0 if held else 1)
