"""How often 55 hints serve with graded widths, three stages, a fixed coefficient of the challenge and a pick among candidates.

Run: python3 rime_levers_rates.py [trials [offsets / 512]]
As part 1 of rime_capped_rates.py: uniform indices, a named offset, refinements drawn for the sum, and the exact chance over the hidden noise. Widths are those of the sum.
"""
import sys
from math import sqrt
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr

from _rime_capped_parts import CELL, ML, fits, times
from _rime_levers_parts import Levels, edge, nearest

ps = ML.SETS[65]
PICKS = ((4, 3), (8, 6), (16, 12), (32, 24), (10, 7), (20, 14), (3, 2), (30, 20))


def draw(pub, widths, counts, staged, rng):
    low = rng.integers(0, pub.n, 1536).astype(np.uint8); e = pub.steer(low); ties = rng.integers(0, 2**32, 1536); sets = pub.nested(low, e, ties)
    if sets is None: return None
    u, dev = low * float(pub.step) + pub.offset(e)[1], np.full(1536, float(widths[0]))
    for z in range(len(counts)):
        if staged and z: sets[z] = nearest(edge(u) * staged, sets[z - 1], counts[z], ties)      # staged = -1 takes the farthest places
        u[sets[z]] += rng.normal(size=counts[z]) * sqrt(widths[z]**2 - widths[z + 1]**2); dev[sets[z]] = widths[z + 1]
    return (u + CELL / 2) % CELL - CELL / 2, dev
def flipped(u, near, k):
    v = u.copy(); p = near[[b for b in range(len(near)) if k >> b & 1]]; v[p] -= np.sign(v[p]) * CELL
    return v
def challenge(rng, fixed):
    c = np.zeros(256, np.int64); c[fixed + rng.choice(256 - fixed, 49 - fixed, replace=False)] = rng.choice([-1, 1], 49 - fixed)
    return c      # c less its fixed coefficients, whose part of c t0 lies in the offset
def rate(a):
    widths, counts, n, outer, staged, trials, more = a; rng = np.random.default_rng(sum(widths) + sum(counts) + staged)
    pub = Levels(ML.expand_a(ps, rng.bytes(32)), widths, counts, n, outer, staged); out, extra = [], []
    for t in range(trials):
        r = draw(pub, widths, counts, staged, rng)
        if r is None: continue
        u, dev = r; t0 = rng.integers(-4095, 4097, 1536); out.append(fits(u + times(challenge(rng, 0), t0), dev))
        if not more: continue
        I = np.where(dev < widths[0])[0]; near, row = I[np.argsort(edge(u[I]))[:14]], []      # only refined places move
        for fixed, p, most in ((1, 49 / 512, 64), (2, 49 * 48 / 4 / 256 / 255, 512), (3, 49 * 48 * 47 / 8 / 256 / 255 / 254, 8192)):
            k = rng.geometric(p) - 1; row.append(fits(flipped(u, near, k) + times(challenge(rng, fixed), t0), dev) if k < most else 0.0)
        for fixed in (0, 1):
            ks = np.cumsum(rng.geometric(49 / 512, 32)) - 1 if fixed else np.arange(32); x = [flipped(u, near, k) + times(challenge(rng, fixed), t0) for k in ks]
            mu = np.array([(ndtr((v - CELL / 2) / dev) + ndtr((-v - CELL / 2) / dev)).sum() for v in x]); f = np.array([fits(v, dev) for v in x])
            row += [f[:g][np.argsort(mu[:g])[:k]].mean() for g, k in PICKS]
        extra.append(row)
    c = (1536,) + counts + (0,); width = (1536 / sum((c[z] - c[z + 1]) / s**2 for z, s in enumerate(widths))) ** 0.5
    return width, np.mean(out), np.std(out) / sqrt(len(out)), len(out) / trials, np.mean(extra, 0) if more else None


ROWS = [((34000, 16000), (168,), 31, 0), ((38000, 17000), (204,), 31, 0), ((42000, 19000), (240,), 31, 0), ((46000, 20000), (276,), 24, 0),
        ((40000, 24000, 15000), (276, 132), 31, 0), ((44000, 26000, 16000), (312, 150), 24, 0), ((46000, 28000, 17000), (348, 168), 24, 0), ((50000, 30000, 18000), (384, 192), 24, 0),
        ((44000, 24000, 14000), (300, 102), 24, 1), ((50000, 26000, 15000), (360, 120), 22, 1), ((50000, 28000, 16000), (384, 120), 22, 1), ((56000, 30000, 17000), (444, 150), 22, 1),
        ((60000, 32000, 18000), (480, 168), 16, 1), ((64000, 34000, 19000), (540, 180), 16, 1), ((70000, 42000, 26000, 16000), (660, 300, 120), 16, 1)]
if __name__ == "__main__":
    N, outer, ok = int(sys.argv[1]) if len(sys.argv) > 1 else 300, int(sys.argv[2]) if len(sys.argv) > 2 else 128, []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    with Pool(4) as pool: got = pool.map(rate, [(w, c, n, outer, s, N, i in (1, 2, 10, 12)) for i, (w, c, n, s) in enumerate(ROWS)] + [ROWS[10][:3] + (8, -1, N // 2, 0)], 1)
    print("widths; places refined; steps of a cell; %d offsets: harmonic width, rate, error, share with an offset" % (512 * outer))
    for (w, c, n, s), r in zip(ROWS, got): print("  %s %s; %s; %d: %.0f, %.2f, %.3f, %.2f" % ("stages" if s or len(c) == 1 else "graded", w, c, n, *r[:4]))
    print("rate with 1, 2, 3 fixed coefficients (64, 512, 8,192 candidates); picks of", *["%d in %d" % (k, g) for g, k in PICKS], "with none and with one fixed")
    for (w, c, n, s), r in zip(ROWS, got):
        if r[4] is not None: print("  %s: %.2f;" % (w, r[1]), *["%.2f" % x for x in r[4][:3]], ";", *["%.2f" % x for x in r[4][3:11]], ";", *["%.2f" % x for x in r[4][11:]])
    old = {8: 0.73, 128: 0.83}.get(outer)
    if old: check("control: two stages at 38,000 and 17,000 return the printed %.2f within 0.04 (%.2f)" % (old, got[1][1]), abs(got[1][1] - old) < 0.04)
    check("three stages fit as often as two at 1.08 times the width, and graded widths do not", got[11][1] > got[2][1] - 0.03 and got[11][0] > 1.08 * got[2][0] and got[6][1] < got[2][1] - 0.05)
    check("control seen to fail: a second set of the farthest places fits with chance %.2f" % got[-1][1], got[-1][1] < 0.3)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
