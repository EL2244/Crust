"""Yedoma on ML-DSA-44 and ML-DSA-87: chances of the stages, overflows, the factor of the theorem, small terms, and what one place shows.

Run: python3 sets_yedoma_rates.py        (under a minute)
Controls: ML-DSA-65 returns 5.14 attempts, 15.1 polynomials and delta = 2^-70.7, zones of another size move with the shift, and 128 simulated views are too few.
The loss over batches serves ideas/across/other-sets.md too.
"""
import sys
from math import exp, log, log1p, log2

import numpy as np

from _sets_profile import FIVE, TODAY, TWO
from _sets_yedoma import Par, overflow
from _sets_yedoma_costs import Cost

bad = []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds: bad.append(name)


MEANS = {65: (-395, -214, -191, 200), 87: (-506, -235, -195, 140), 44: (-315, -171, -172, 180)}      # three means (sets_yedoma_distance.py) and the cap on places in doubt
for P in (Par(65), Par(65, stages=("wF", "K")), Par(87), Par(44)):
    C, S = Cost(P), P.S; a, y, e1, e2, e3 = C.wave(1); a0, d = P.low * P.zed, sum(overflow(P, x) for x in "wKF"); c, tries, (e, ew, ek, cap) = a0 / (1 - a0), a * 2.0**64, MEANS[P.name]
    polys = (P.parts["K"][0] * y + P.parts["F"][0] * a) / 256
    print(f"ML-DSA-{P.name}, stages {P.stages}: low {P.low:.4f}, z {P.zed:.4f}, both {a0:.6f}; first stage {P.p1:.4f}; too many hints {100 * C.miss:.2f}%; attempts {a:.2f}, of which {e1:.2f}, {e2:.2f} and {e3 - 1:.3f} end at the two stages and the count;"
          f" kept parts {y:.2f}; polynomials {polys:.1f} in place of {a * S.L:.1f}")
    print(f"    near places given a pass: {', '.join(f'{x} {P.parts[x][0] * P.chance[x if x == chr(119) else chr(121)]:.2f}' for x in 'wKF')}; delta 2^{log2(d):.2f}; a0/(1 - a0) = {c:.3f}; 2^64 signatures take 2^{log2(tries):.2f} attempts;"
          f" factor {exp((1 + c) * d * tries):.3f} or {exp(c * d * tries):.3f}, and 2 at 2^{log2(0.6931 / (1 + c) / d):.1f} attempts; within 2^-70 if a pass signs with {a0 * d * 2**70:.3f}")
    print(f"    middle term 2^{log2(tries * (2.0**(e - 1) + 3 * 2.0**ew + 2 * 2.0**ek)):.1f}; guess of the first Shift 2^{-C.j1 * log2(P.p):.1f}; 460 rounds of the draw 2^{460 * log2((1 + a0) / 2):.0f};"
          f" strong form 2^{P.nw * log2(S.CELLS * (P.G + 2**P.b) / 2**P.b) + cap * P.b - P.nb * P.ny:.0f}; Band runs in {', '.join(f'{100 * C.band[f][0]:.1f}% at f = {f}' for f in (1, 4, 8, 12))}")
    if P.stages[0] == "w": check("ML-DSA-65 returns 5.14, 15.1 and -70.7", (round(a, 2), round(polys, 1), round(log2(d), 1)) == (5.14, 15.1, -70.7))
lost = lambda gamma, d, count, both=True: count * (log1p(gamma * d) - both * log1p(-d)) / log(2)      # bits lost by theta^Q
BATCH = (32, 36, 64)      # attempts in a batch: the priced sizes with no slots and on nine, and the cap of specs/yedoma.md, section 1
for name, gamma in ((44, 0.31), (65, 0.25), (87, 0.35)):      # gamma as in Theorem 1, and 1/4 in proofs/yedoma.md
    P = Par(name); a0, d, a = P.low * P.zed, sum(overflow(P, x) for x in "wKF"), Cost(P).wave(1)[0]
    over = lambda both: ", ".join("%.2f" % lost(gamma, d, b * 2.0**64, both) for b in BATCH)
    check(f"ML-DSA-{name}, gamma = {gamma}: theta^Q loses {lost(gamma, d, a * 2.0**64):.3f} bit over 2^64 signatures; over 2^64 batches of 32, 36 and 64 attempts {over(True)} with all online, and {over(False)} at theta = 1 + gamma delta;"
          f" over 2^65 batches of 36 with all online {lost(gamma, d, 36 * 2.0**65):.2f}", a0 / (1 - a0) < gamma and lost(gamma, d, a * 2.0**64) < 0.1)
    if name != 65: check(f"   160 simulated views all pass with 2^{160 * log2(a0):.1f}; control: 128 pass with 2^{128 * log2(a0):.1f}, over the 2^-301 of ML-DSA-65", 160 * log2(a0) < -301 < 128 * log2(a0))
for pr in (TODAY, FIVE, TWO):
    print(f"p = 509, profile {pr.name}: degree {pr.degree(509)}, a call 14 p^-d = 2^{log2(14) - pr.degree(509) * log2(509):.1f}; {pr.sums(509)} sums, 2^{-pr.sums(509) * log2(509):.1f}")
print(f"a string of nine bits is refused with 3/512: 33 strings 2^{33 * log2(3 / 512):.1f}, 38 strings 2^{38 * log2(3 / 512):.1f}")
law = np.ones(8192) / 8192; n = 1 << 19; f = np.fft.rfft(np.roll(np.pad(law, (0, n - 8192)), -4095)); one = np.fft.irfft(f.real**39, n)      # a sign makes each term symmetric
print(f"ML-DSA-44: the test on c t0 fails on a uniform t0 with about 2^{log2(1024 * 2 * one[95232:n // 2].sum()):.0f}")


def one_place(values, live, e, times=1, m=509):
    out = {}
    for a in values: k = ("live", times * (a + e) % m) if live(a) else ("other", a); out[k] = out.get(k, 0) + 1
    return out
same = lambda v, live, B, t=1: all(one_place(v, live, e, t) == one_place(v, live, 0, t) for e in range(-B, B + 1))
near = list(range(-256, 256))
zones = ((near, lambda a: a <= 252), ([a + 1 for a in near], lambda a: a <= 253))
check("87: the zones -256 .. 252 and -255 .. 253 show the same for each shift", all(same(v, live, 120) for v, live in zones))
check("87: they hold each place that can fail, and modulo 509 the test is the test on integers", all({a for a in v if live(a)} >= set(range(-240, 241)) for v, live in zones) and all((((a + e + 120) % 509) < 241) == (abs(a + e) <= 120) for a in range(-256, 257) for e in range(-120, 121)))
cells = [[(X // 44, X >= 2180 - 16384) for X in range(-16384, 8192) if X % 44 == w] for w in range(44)]
check("44: each cell has 558 or 559 near values in -373 .. 186, and a zone of 509 in a row that holds -156 .. 156", all(len(v) in (558, 559) and -373 <= v[0][0] and v[-1][0] <= 186 and sum(z for _, z in v) == 509 and all(z for a, z in v if abs(a) <= 156)
      and {a for a, _ in v} >= set(range(-156, 157)) for v in cells))
check("44: in each cell the zone shows the same for each shift", all(same([a for a, _ in v], dict(v).get, 78, 11) for v in cells))
check("44: modulo 509 the test is the test on integers", all((((11 * (a + e) * pow(11, -1, 509) + 78) % 509) < 157) == (abs(a + e) <= 78) for a in range(-324, 257) for e in range(-78, 79)))
check("control: all near values, on either set, do not", not same(near, lambda a: True, 120) and not same([a for a, _ in cells[0]], lambda a: True, 78, 11))
moved = lambda vals, B, m, t: max(abs(sum((t * (a + e) + x) * pow(t, -1, m) % m < 2 * B + 1 for a in vals) - sum((t * a + x) * pow(t, -1, m) % m < 2 * B + 1 for a in vals)) for e in (-B, B) for x in range(0, m, 7))
print("with no trim a lie moves the count of refused values by up to", moved(near, 120, 509, 1), "of 512 on 87 and", moved([a for a, _ in cells[0]], 78, 509, 11), "of 559 on 44")
sys.exit(1 if bad else 0)
