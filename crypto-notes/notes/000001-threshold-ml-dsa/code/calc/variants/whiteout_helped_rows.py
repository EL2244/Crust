"""Helped Whiteout: the rules of the specification for weights, bits and budget, with the sizes and lives that follow.

Run: python3 whiteout_helped_rows.py
"""
import importlib
import sys
from fractions import Fraction as Fr
from math import ceil, erfc, isqrt, log2, sqrt
from pathlib import Path

from _whiteout_helped import bits as core_svp, unit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "short-keys"))
dual_sum = importlib.import_module("_theta").dual_sum
checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)

# row: makers, widths of the sum, weights of the key, widths left, prime, bits of a value, pass rate
ROWS = {1: (range(2, 51), 28000, 18000, (1, 5), (1, 5), Fr(89, 10), Fr(6), 2**18 - 5, 18, .975),
        2: (range(51, 101), 56000, 18000, (1, 5), (1, 5), Fr(89, 10), Fr(6), 2**19 - 1, 19, .975),
        3: (range(2, 129), 117000, 18000, (1, 5), (1,), Fr(848, 100), Fr(1299, 1000), 2**20 - 3, 20, .97)}
P, UNIT = 640, Fr(4096, 25)
sq = lambda u: sum(x * x for x in u)
def weights(n):
    for chain, top in (((1, 7, 49), 122167), ((1, 7, 49, 346), 6105083), ((1, 7, 49, 346, 2446), None)):
        if top is None or n <= top: return chain + (isqrt(n - sq(chain)),)
def params(row, m):
    _, w1, w2, k1, k2, a1, a2 = ROWS[row][:7]
    d = max(d for d in range(13) if 100 * m * (4**d // 12) <= 2 * w2 * w2)
    u1 = weights((25 * w1**2 - 4096 * 49 * sq(k1)) // (4096 * m))
    u2 = weights((12 * (25 * w2**2 - 4096 * 49 * sq(k2)) - 25 * m * 4**d) // (12 * 4096 * m))
    B = min(ceil((UNIT * sq(u) - 4) * (1 / a**2 - 1 / (UNIT * sq(k)))) - 1 for u, k, a in ((u1, k1, a1), (u2, k2, a2)))
    left = [float(1 / (UNIT * sq(k)) + B / (UNIT * sq(u) - 4))**-.5 for u, k in ((u1, k1), (u2, k2))]
    return 23 - d, u1, u2, B, left
def smooth(u):
    acc = 1
    for x in u[1:]:
        if 819025 * (acc + x * x) > 40960000 * acc: return False
        acc += x * x
    return True
def life(row, m, f, K=64):
    Q = (params(row, m)[3] * (m - f) - 2 * K * P) / 49
    return Q / (1 + 2.6 / sqrt(Q)) * ROWS[row][9]
def sizes(row, N, m, T, f, K=64, open_=2):
    """kB per signature: sent by a signer, sent by a helper, received by a signer, received by a helper."""
    z, w, led = 160 * ROWS[row][8], 192 * params(row, m)[0], 1028 + 81 * open_
    s = (64 + w + 48 + z + (129 + led + 32 * (m - 1) + 577 + 32 * N) / K, w + z + (129 + led + 32 * (m - 1)) / K)
    batch = 97 + 64 * m + led + 81 + 16 + (f + 1) * 544
    r = (66 + 64 * T + w + 65 + 48 * T + (batch + 64 + 32 * (m - T) + 64) / K, batch / K)
    return [x / ROWS[row][9] / 1e3 for x in s + r]

print("row | m | bw | weights of y1 | weights of y2 | B | widths left")
for row, ms in ((1, (3, 4, 5, 7, 10, 13, 17, 19, 21, 25, 50)), (2, (64, 100)), (3, (3, 4, 5, 7, 10, 13, 17, 19, 21, 25, 50, 100, 128))):
    for m in ms:
        bw, u1, u2, B, left = params(row, m); print(f"{row} | {m} | {bw} | {u1} | {u2} | {B:,} | {left[0]:.2f}; {left[1]:.3f}")
every = [(row, m, params(row, m)) for row in ROWS for m in ROWS[row][0]]
check("each list of weights joins smoothly, with at most six and five weights, as the bound of 2^-77 on the sampler's excess asks",
      all(smooth(u1) and smooth(u2) and len(u1) <= 6 and len(u2) <= 5 for _, _, (_, u1, u2, _, _) in every) and smooth((1, 5)))
check("control: one more on the last weight of a full chain is not smooth", not smooth((1, 7, 49, 347)))
check("bw lies in 11..14, and the widths left are above those of the row", all(11 <= bw <= 14 and left[0] > ROWS[r][5] and left[1] > ROWS[r][6] for r, _, (bw, _, _, _, left) in every))
check("a ledger and a reserve fit 8 bytes, and a report of 102 places fits 4", all(m * B * 2**32 < 2**62 for _, m, (_, _, _, B, _) in every) and 102 * P * 2**16 < 2**32 <= 103 * P * 2**16)
least = {r: [12.8 * sqrt(min(sq(p[i]) for x, _, p in every if x == r)) for i in (1, 2)] for r in ROWS}  # the cost falls as widths grow
worst = max((dual_sum(*least[r]) + 1) / 2 - 1 for r in ROWS)
print(f"the deferral at the least widths of each row: 2^{worst:.0f}"); check("each deferral is under 2^-470", worst < -470)
check("the first width of a piece is above 1,700, and each prime is above 128", all(least[r][0] > 1700 and ROWS[r][7] > 128 for r in ROWS))
gap = lambda r, left: min(float(UNIT) * sq(k) - x * x for k, x in zip(ROWS[r][3:5], left))
check("the key's variance exceeds what is left by 4, and by 61 on row 3", all(gap(r, p[4]) >= (61 if r == 3 else 4) for r, _, p in every))
name = {1: "one challenge, rung 2", 2: "one challenge, rung 2, over 50 makers", 3: "one challenge, rung 3"}
ratio = [B / unit(name[r], m) for r, m, (_, _, _, B, _) in every]
print(f"B against the budget at exact widths: {min(ratio):.3f} to {max(ratio):.3f}"); check("the sampler's steps move the budget by under 2%", .98 < min(ratio) and max(ratio) < 1.02)
print(f"core-SVP at the widths left on row 3: {core_svp(8.48, 1.299):.1f}")
tot = isqrt(18000**2 + 49 * 2**26 // 12); r = (tot * 24 // 10 * 4096 + 8380417 // 2) // 8380417
print(f"steering: tot = {tot}, r = {r}"); check("the radius of steering is 29", r == 29)
for row in ROWS:
    p, b = ROWS[row][7:9]; x = 1312 * (2**b - p) / 2**b; bound = 33 * log2(x) - sum(log2(i) for i in range(1, 34))
    print(f"row {row}: 1,312 candidates hold under 1,280 values with chance under 2^{bound:.0f}; a sum wraps or passes the bound on z with chance {1280 * erfc(min(p // 2, 524092) / ROWS[row][1] / sqrt(2)):.4f}")
    check("the bound on candidates fails under 2^-256", bound < -256)
print("\nsetting | f | m | life on rows 1 or 2; on row 3 | kB per signature: signer sends, helper sends, signer receives, helper receives (rows 1 or 2; row 3) | lost batches of 64 that end the key")
for T, N, f, m in [(2, 3, 1, 3), (3, 5, 2, 5), (3, 5, 2, 4), (7, 13, 6, 13), (13, 25, 12, 25), (13, 25, 12, 19), (17, 25, 16, 25), (17, 25, 16, 21), (17, 25, 8, 25), (67, 100, 66, 100)]:
    a = 1 if m <= 50 else 2; kb = lambda x: ", ".join(f"{v:.2f}" for v in x)
    print(f"{T} of {N} | {f} | {m} | {life(a, m, f):,.0f}; {life(3, m, f):,.0f} | {kb(sizes(a, N, m, T, f))}; {kb(sizes(3, N, m, T, f))} | " + "; ".join(f"{(m - f) * params(x, m)[3] // (64 * P):,}" for x in (a, 3)))
print("\nlives at the ends of the range, with m = N: setting | f | life on rows 1 or 2; on row 3")
for T, N, f in [(2, 25, 1), (17, 17, 16), (50, 50, 49), (100, 100, 99)]:
    print(f"{T} of {N} | {f} | {life(1 if N <= 50 else 2, N, f):,.0f}; {life(3, N, f):,.0f}")
print(f"\n{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
