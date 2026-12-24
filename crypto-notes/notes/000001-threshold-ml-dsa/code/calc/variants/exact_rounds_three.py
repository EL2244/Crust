"""The form of three rounds of Yedoma in fewer rounds (proofs/exact-fewer-rounds.md, section 5), on values.

Run: python3 exact_rounds_three.py        (under a minute)
The low part opens beside Shift as T = x - w1 + U + 16 c s2, for an exact number U of 14 bits whose low four bits stand for w1 at the lone point.
"""
import sys
from collections import Counter
from math import lgamma, log, log2

import numpy as np

from _exact_group import *

done, W, inv16 = [], 1024, pow(16, -1, Q)
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)

# 1. One place. digit: the rule for w1 at the lone point.
def image(digit, alpha):
    """How often x - w1 + rho meets each residue, over all x and rho with w1 = alpha."""
    n = np.zeros(Q, np.int8); n[:16 * G] += 1
    for rho in range(16):
        if digit(rho) == alpha: n[(Q - 1 - alpha + rho) % Q] += 1
    return n
say("the digit", all((image(lambda r: r, a) == 1).all() for a in range(16)), "in each of the 16 cells x - w1 + rho meets each residue once")
n = [image(lambda r: 15, a) for a in (0, 15)]
say("  control", (n[0] == 0).sum() == 1 and (n[1] == 2).sum() == 15, "with w1 = 15 at the lone point one residue is missed in cell 0 and 15 are met twice in cell 15, and these move with the shift")
kap, sets = np.concatenate([np.arange(800), np.arange(G - 800, G)]), set()
for e in range(-196, 197):
    for alpha in (0, 1, 7, 15):
        w = ((Q - 1) // 2 - 16 * kap - alpha) * inv16 % Q; r = (w - e) % Q
        fail = np.abs(centre(r - G * high_bits(r))) >= G2 - BETA
        t = np.concatenate([centre(16 * kap[fail, None] + np.arange(16) + 16 * e).ravel(), [centre(np.array(Q - 1 + 16 * e))]])
        sets.add((int(t.min()), int(t.max()), len(set(t.tolist()))))
say("the test", len(sets) == 1, f"the values t = x - w1 + rho + 16 e on which the standard's test fails are the same for all 393 shifts: least, largest, number {sets}")
near = lambda e: np.mean([-512 <= u - e <= 511 for u in range(197, 197 + W)])
say("  control", near(196) - near(-196) > 0.3, f"whether a passing place under a window at the edge is near reads the shift: {near(-196):.2f} or {near(196):.2f}, so slots and single marks must not show beside T")

# 2. The count reads T only.
def count(T, e0, w1, wrap=True):
    some, every, live_ = np.zeros(len(T), bool), np.ones(len(T), bool), np.zeros(len(T), bool)
    for top in (T // 16, (T + Q) // 16)[:1 + wrap]:
        lo, hi = np.maximum(top - W + 1, 197), np.minimum(top, G - 197); live = lo <= hi
        a, b = hints(lo, e0, w1), hints(hi, e0, w1)
        some |= live & (a | b); every &= ~live | (a & b); live_ |= live
    return live_.all(), every & live_, some & ~every

def runs(keys, omega, wrap=True):
    res = Counter()
    for seed in range(keys):
        g = Group(3, 1, 40 + seed); rng = g.rng
        y = rng.integers(-G1 + 1, G1 + 1, (250, 5, 256))
        for i, (v, w) in enumerate(zip(y, g.mv(y))):
            x, U, msg = ((Q - 1) // 2 - 16 * w).ravel() % Q, rng.integers(0, 16 * W, 1536), b"m%d" % i
            lone = x == Q - 1; w1 = np.where(lone, U % 16, x % 16); ct = challenge(message_rep(g.pub.pk, msg), w1.reshape(6, 256)); c = sample_in_ball(ct)
            e1, e2, e0 = (centre(times(c, s, Q)) for s in (g.s1, g.s2, g.pub.t0)); T = (x - w1 + U + 16 * e2.ravel()) % Q
            t = (T - 16 * (U // 16)) % Q; verdict = (16 * 197 <= t).all() and (t < 16 * (G - 196)).all() and abs(v + e1).max() < G1 - BETA
            r = (w - e2) % Q; stock = not lone.any() and abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(v + e1).max() < G1 - BETA
            res["attempts"] += 1; res["verdicts that differ"] += verdict != stock
            if not verdict: continue
            ok, sure, doubt = count(T, e0.ravel(), w1, wrap); h = high_bits(r + e0) != high_bits(r)
            if ok and omega >= sure.sum() and (sure | doubt).sum() > omega: res["band"] += 1; ok = sure.sum() + hints(t // 16, e0.ravel(), w1)[doubt].sum() <= omega
            else: ok = ok and sure.sum() <= omega
            res["passes"] += 1; res["ends that differ"] += ok != (h.sum() <= omega)
            if ok and omega == 55: res["verify"] += g.verify(g.signature(Box(z=v + e1, ct=ct, c=c, w1=w1.reshape(6, 256))), msg)
            res["released"] += ok
    return Counter({k: int(v) for k, v in res.items()})
x = runs(5, 55); say("full size", x["verdicts that differ"] == 0 == x["ends that differ"] and x["verify"] == x["released"] > 200, dict(x))
x = runs(3, 38); say("at a bound of 38 hints", x["ends that differ"] == 0 and x["band"] > 5 and x["released"] < x["passes"], dict(x))
x = runs(3, 55, wrap=False); say("  control", x["ends that differ"] > 0, f"a count that leaves out the wrap of T ends {x['ends that differ']} of {x['passes']} passes otherwise than the standard")

rng, band, n = np.random.default_rng(7), 0, 0
for _ in range(300):
    c = np.zeros(256, np.int64); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49); e0 = centre(times(c, rng.integers(-4095, 4097, (6, 256)), Q)).ravel()
    for _ in range(60):
        _, sure, doubt = count((16 * rng.integers(197, G - 196, 1536) + rng.integers(0, 16 * W, 1536)) % Q, e0, rng.integers(0, 16, 1536)); n += 1; band += sure.sum() <= 55 < (sure | doubt).sum()
say("Band", 0.004 < band / n < 0.013, f"it runs in {100 * band / n:.1f}% of {n} passes")
chance = 1023 / (G - 393)
tail = lambda J: log2(sum(np.exp(lgamma(1537) - lgamma(k + 1) - lgamma(1537 - k) + k * log(chance) + (1536 - k) * log(1 - chance)) for k in range(J + 1, J + 60)))
say("slots for w", tail(33) < -77 < tail(32), "on a pass a near place has one of 1,023 values of u, for any shift; more than 26, 31, 32 and 33 such places have chance 2^%.1f, 2^%.1f, 2^%.1f and 2^%.1f, so 33 is the least count under 2^-77" % tuple(map(tail, (26, 31, 32, 33))))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
