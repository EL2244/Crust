"""The figures of proofs/pingo-strong.md: the loop with one write, the share of attempts in reach, and the price of each reading.

Run: python3 pingo_strong.py   (about two minutes)
"""
from math import ceil, erfc, log, log1p, log2, sqrt

import numpy as np

from _adaptive import F, ROWS, slack
from _pingo import margin
from _shared_lack import CUT, DITHER, ENDS, EPS, STEP, WINDOW, add, cheater, honest as score, totals

Q, QA, GAMMA1, GAMMA2, BETA = 8380417, 2.0**72, 2**19, (8380417 - 1) // 32, 196
SMOOTH = 2.0**-109

kept = 1536 * log1p(-1 / Q) - log(65) - SMOOTH
fails = 2**15 * log1p(-np.exp(kept)) / log(2)
print(f"1. A round is kept with chance 2^{kept / log(2):.3f} or more; 2^15 rounds fail with chance 2^{fails:.0f} (control, 2^13 rounds: 2^{fails / 4:.0f})")
assert kept / log(2) > -6.03 and fails < -720 and fails / 4 > -368
calls = max(2**15 * 128, 2**18 * 127 + 64)
print(f"   calls of the solver for one attempt: 2^{log2(calls):.3f} at most; equal marks 2^{2 * (72 + 6) - 385}; discarded rounds 2^{18 + 72 - 6000}")
assert calls < 2**25
move = ENDS[-1] * (1 + 2.0**-10) * 0.17 * 2.0**-17.1 / STEP
print(f"   the rotation of step 4 in place of the Haar matrix moves an extreme score by {move:.4f} unit at most")
assert move < 1


def reach(total, v0, more):
    """A bound on the chance that coin plus total plus 'more' units is v0 or more."""
    x = v0 - more - (total[0] + np.arange(len(total[1])))
    return float((total[1] * np.minimum(1, (1 + EPS) * np.exp(-x * STEP))).sum())


print("2. Row | chain | share that passes with no cheater, at least | share in reach, at most: static; adaptive | their ratios to the first"
      " | control: no cheater, static")
SHARE, PASS = {}, {}
for name, (b, top, n, *_) in ROWS.items():
    t, a = int(name.split()[1]), int(name.split()[3])
    f, s, v0, v1 = F[t], slack(b), ceil(top / STEP), ceil((top + WINDOW) / STEP)
    sums = [u for u, _ in totals(a, min(f, a - 1), b, margin(b))]
    wide = (1 + 1e-5) * (1 + a * (CUT + SMOOTH))
    static = [wide * reach(u, v0, 2 * c) for c, u in enumerate(sums)]
    late = [wide * reach(u, v0, 2 * c + min(f - c, a - c - 1) * s) for c, u in enumerate(sums)]
    honest = (np.exp(-v0 * STEP) - np.exp(-v1 * STEP)) * (1 - 1e-4)
    print(f"   {name} | {n} | {honest:.3f} | {ceil(1000 * max(static)) / 1000:.3f}; {ceil(1000 * max(late)) / 1000:.3f} | {max(static) / honest:.3f}; {max(late) / honest:.3f} | {static[0] / honest:.4f}")
    SHARE[name], PASS[name] = max(late), honest
    assert 1 < static[0] / honest < 1.004 and max(static) <= max(late) < 1.4 * honest and 256 * n > v1



def best(b, top, a, c, size, blocks):
    """A bound on the mean number in reach in the best of 'blocks' blocks, for c cheaters who see their largest scores at the toss."""
    v0, wide = ceil(top / STEP), (1 + 1e-5) * (1 + a * (CUT + SMOOTH))
    good, bad = (0, np.ones(1)), (0, np.ones(1))
    for _ in range(a - c):
        good = add(good, score(b, DITHER))
    for _ in range(c):
        bad = add(bad, cheater(b, margin(b), 1))
    g = np.minimum(1, wide * np.array([reach(good, v0, 2 * c + bad[0] + j) for j in range(len(bad[1]))]))
    most = g.max()
    return min((log(blocks) + size * log(wide * (bad[1] * np.exp(x * (g - most))).sum())) / x + size * most for x in np.geomspace(0.1, 300, 400))


up = lambda x: ceil(100 * x) / 100
print("   Row | size of a block | mean number in reach: a block named before the toss; the best of 2^20 and of 2^60 blocks, static | control: the best of one")
for name, size in (("ramp 5 7 3", 3), ("ramp 7 10 4", 6), ("ramp 9 13 7", 6), ("ramp 13 19 13", 7), ("ramp 17 25 17", 10)):
    (b, top, *_), t, a = ROWS[name], int(name.split()[1]), int(name.split()[3])
    many = [max(best(b, top, a, c, size, m) for c in range(min(F[t], a - 1) + 1)) for m in (1, 2.0**20, 2.0**60)]
    print(f"   {name} | {size} | {up(SHARE[name] * size):.2f}; {up(many[1]):.2f}, {up(many[2]):.2f} | {up(many[0]):.2f}")
    assert SHARE[name] * size * 0.99 < many[0] < SHARE[name] * size * 1.05 < many[1] < many[2] < size

bits = lambda k: log2(2.72 * (2.0**k + 1))
print("3. Bits of the factor for releases, 2.72 (Qs + 1), at Qs = 2^17, 2^30, 2^40, 2^64: " + ", ".join(f"{bits(k):.1f}" for k in (17, 30, 40, 64)))
grown = (bits(64) + 1 + (1 - 2.0**-10) * -218.9) * (1 - 2.0**-14) * (1 - 2.0**-7) + 0.1
print(f"   classical queries: the terms with no advantage under this factor, with both factors of the bound at their largest: 2^{grown:.1f}")
assert grown < -150
ext = 6 + 2 * log2(2.0**128 + 2.0**104) + log2(4 * 8 * QA + 16) - 512
print(f"   quantum queries, f = 8, Q = 2^128: the square of the price for extractions 2^{ext:.1f}; times the factor at Qs = 2^30 and 2^64: 2^{ext + bits(30):.1f}, 2^{ext + bits(64):.1f}")

# Deviations of the whole key in its two parts (Table 2 of proofs/pingo-keys.md, rounded up) on the ramp rows, in their order.
WHOLE = ((43, 9), (76, 16), (15, 3), (107, 22), (203, 42), (43, 9), (122, 25), (65, 13), (134, 28), (247, 51))
tail = lambda x: erfc(x / sqrt(2))
print("4. Row | log2 of the chance that a shifted release misses the bound 724,481 (centre read as normal) | that a prover refuses | that 1,000 blocks"
      " have no pass | bits forced, log2 of the count times the chance of a win, at 2^17, 2^20 and 2^23 indices | control: paid at these counts")
for (name, (b, top, n, d1, d2)), (w1, w2) in zip(ROWS.items(), WHOLE):
    a = int(name.split()[3])
    cells = 4092 * (a + 2) + a + 1  # the cells of the signers, and the cell of the shift, which Steer does not centre
    v1, v2 = d1**2 + 16**2 * a + 32 * 1183**2, d2**2 - (5592406 - 16**2) * a + 1183**2
    second = lambda low: tail((724481 - low - 2 - cells) / sqrt(v2 + 49 * (w2 + 1)**2 * 4))
    miss = 1280 * tail((724481 - 1) / sqrt(v1 + 49 * (w1 + 1)**2 * 4)) + 1530 * second(GAMMA2) + 6 * second(2 * GAMMA2)
    refuse, none = a * (2.0**-51 + 2.0**-159), 1000 * log2(1 - 0.13)
    stop = miss + refuse + 2.0**none
    forced = [log2((1 - (1 - stop)**2**k) / stop) for k in (17, 20, 23)]
    print(f"   {name} | {log2(miss):.1f} | {log2(refuse):.1f} | {none:.0f} | " + ", ".join(f"{int(10 * x) / 10:.1f}" for x in forced) + " | " + ", ".join(f"{bits(k):.1f}" for k in (17, 20, 23)))
    assert miss < 2.0**-19.9 and PASS[name] > 0.131 and refuse < 2.0**-46 and none < -200
    assert forced[0] > 16.9 and forced[1] > 19.3 and 19.9 < forced[2] < 21.3 and all(x < bits(k) for x, k in zip(forced, (17, 20, 23)))

one, two = 13 * sqrt(32) * 1183, 13 * 1183
print(f"5. Thirteen deviations of the smoothing widths: {one:.0f} and {two:.0f}, under {GAMMA1 - BETA} and {GAMMA2}; mass outside 2^{log2(2 * 2816) - 13**2 / 2 / log(2):.0f}")
assert one < GAMMA1 - BETA and two < GAMMA2 - 1
