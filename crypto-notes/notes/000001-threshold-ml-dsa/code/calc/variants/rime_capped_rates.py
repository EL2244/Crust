"""How often 55 hints serve when the commitment opens in two stages, and how the squared shift varies over challenges and refined places.

Run: python3 rime_capped_rates.py [trials]

Part 1 draws indices on a coarse grid, names an offset, refines the places nearest an edge and computes the chance over the hidden noise exactly, for one
challenge. Widths are those of the sum over signers. Part 2 samples the squared shift over its mean, for uniform sets of places and filtered challenges.
"""
import sys
from math import sqrt

import numpy as np
from numba import njit
from scipy.stats import gamma

from _rime_capped_parts import CELL, ML, Public, fits, times

ps = ML.SETS[65]


def rate(sa, sb, count, n, outer, trials, steer=True, worst=False):
    rng, out, named = np.random.default_rng(sa + sb + count), [], 0
    pub = Public(ML.expand_a(ps, rng.bytes(32)), sa, sb, count, n, outer)
    if not steer: pub.s0 = 1 << 40
    if worst: pub.far = -pub.far
    for t in range(trials):
        low = rng.integers(0, n, 1536).astype(np.uint8); e = pub.steer(low) if steer else 0; I = pub.places(low, e, rng.integers(0, 2**32, 1536))
        if I is None: continue
        u, dev = low * float(pub.step) + pub.offset(e)[1], np.full(1536, float(sa)); u[I] += rng.normal(size=count) * sqrt(sa * sa - sb * sb); dev[I] = sb
        out.append(fits((u + CELL / 2) % CELL - CELL / 2 + times(ML.sample_in_ball(ps, rng.bytes(48)), rng.integers(-4095, 4097, 1536)), dev))
    return (1536 / ((1536 - count) / sa**2 + count / sb**2)) ** 0.5, np.mean(out), np.std(out) / sqrt(len(out)), len(out) / trials


@njit(fastmath=True)
def shifts(s, w, each, count, per, seed):
    """Samples of w0 |c s1|^2 + w1 |c s2|^2 + w2 |c s2 on I|^2. Row r of s holds -s_r and s_r."""
    np.random.seed(seed)
    out, n, v, order = np.empty(count * per, np.float32), 0, np.zeros((11, 256), np.float32), np.arange(256)
    for _ in range(count):
        for i in range(49):
            j = np.random.randint(i, 256)
            order[i], order[j] = order[j], order[i]
        sign, auto = 2 * np.random.randint(0, 2, 49) - 1, np.zeros(256, np.int64)
        for i in range(49):
            for j in range(49):
                d = order[i] - order[j]
                auto[d % 256] += sign[i] * sign[j] * (1 if d >= 0 else -1)
        if (auto[1:128] ** 2).sum() > 2048:
            continue
        v[:] = 0
        for i in range(49):
            for r in range(11):
                a, g = s[r, 256 - order[i]:512 - order[i]], np.float32(sign[i])
                for j in range(256):
                    v[r, j] += g * a[j]
        base, rest = w[0] * (v[:5] ** 2).sum() + w[1] * (v[5:] ** 2).sum(), np.arange(256)
        for _ in range(per):
            x = base
            for r in range(5, 11):
                for i in range(each):
                    j = np.random.randint(i, 256)
                    rest[i], rest[j] = rest[j], rest[i]
                    x += w[2] * v[r, rest[i]] ** 2
            out[n] = x
            n += 1
    return out[:n]


def law(share, sa, sb, count, stock, seed, draws, per=4):
    rng = np.random.default_rng(seed); s = rng.integers(-4, 5, (11, 256)) / sqrt(20 / 3) if stock else rng.normal(size=(11, 256))
    r = ((1536 - count) / sa**2 + count / sb**2) / 1536; w = np.array([share / 1280, (1 - share) / 1536 / r / sa**2, (1 - share) / 1536 / r * (1 / sb**2 - 1 / sa**2)])
    w /= 49 * (w[0] * (s[:5] ** 2).sum() + (w[1] + w[2] * count / 1536) * (s[5:] ** 2).sum())
    return shifts(np.hstack([-s, s]).astype(np.float32), w, count // 6, draws, per, seed)


if __name__ == "__main__":
    N, ok = int(sys.argv[1]) if len(sys.argv) > 1 else 250, []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    print("coarse, fine, refined places, steps of a cell, offsets: harmonic width, rate, error, share with an offset")
    got = {}
    for row in [(20000, 20000, 0, 64, 8), (22000, 22000, 0, 64, 8), (24000, 24000, 0, 64, 8), (34000, 16000, 168, 31, 8), (36000, 16000, 240, 32, 8), (38000, 17000, 204, 32, 8),
                (40000, 18000, 240, 33, 8), (42000, 19000, 240, 33, 8), (38000, 17000, 204, 44, 128), (42000, 19000, 240, 33, 128)]:
        got[row] = rate(*row, N if row[4] == 8 else N // 4); print("  %d, %d, %d, %d, %d: %.0f, %.2f, %.3f, %.2f" % (*row[:4], 512 * row[4], *got[row]), flush=True)
    plain = rate(22997, 22997, 0, 64, 1, 4 * N, steer=False)[1]
    check("with no steering, one stage at Rime's width for 3 of 5 fits with chance %.2f (printed 0.085)" % plain, abs(plain - 0.085) < 0.02)
    check("two stages fit more often at 1.28 times the width of one stage", got[38000, 17000, 204, 32, 8][1] > got[24000, 24000, 0, 64, 8][1] + 0.08 and got[36000, 16000, 240, 32, 8][1] > got[22000, 22000, 0, 64, 8][1])
    bad = rate(38000, 17000, 204, 32, 8, N // 2, worst=True)[1]
    check("control seen to fail: refining the places farthest from an edge fits with chance %.3f" % bad, bad < 0.02)
    print("share of s1, widths, refined places: deviation, and levels passed with chance 10^-1 to 10^-4 (a gamma law of skew 3.6 deviations in brackets)")
    for name, a in (("Gaussian key", (0.3, 38000, 18000, 204, 0)), ("Gaussian key", (0.45, 38000, 18000, 204, 0)), ("Gaussian key, one stage", (0.3, 22000, 22000, 0, 0)), ("stock key", (0.03, 38000, 18000, 204, 1))):
        x = [law(*a, k, 100 * N) for k in range(3)]; sd = np.mean([v.std() for v in x]); q = np.mean([np.quantile(v, 1 - 10.0 ** -np.arange(1, 5)) for v in x], 0)
        h = 4 / (3.6 * sd) ** 2; model = 1 + sd * (gamma.isf(10.0 ** -np.arange(1, 5), h) - h) / sqrt(h)
        print("  %s %s: %.4f;" % (name, a[:4], sd), *["%.3f (%.3f)" % y for y in zip(q, model)], flush=True)
        check("the mean is 1 and the gamma law lies within a fifth of a deviation", abs(np.mean([v.mean() for v in x]) - 1) < 0.002 and abs(q - model).max() < 0.2 * sd + 0.002)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
