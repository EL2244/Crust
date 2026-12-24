"""What released responses cost in bits over 2^64 sessions at 3 of 5: at each length of the shift, at the worst one, and at the proved mean.

Run: python3 release_cost.py [FILE]    (FILE takes the curve as JSON, for figures/src/data/rime-release.json)
"""
import itertools
import json
import math
import sys
from multiprocessing import Pool
import mpmath as mp
import numpy as np
from _lattice import *
from _table import control

mp.mp.dps = 60


def lengths(seed):
    """The length of the shift, in deviations of the nonce, over fresh shares and admissible challenges."""
    g, out = np.random.default_rng(seed), []
    w = [1 / len({1, 2, 3} - set(U)) for U in itertools.combinations(range(1, N + 1), T - 1) if 1 not in U]
    for _ in range(100):
        s1, s2 = sum(x * piece(g, l * n) for x in w), sum(x * piece(g, k * n) for x in w)
        for _ in range(50):
            c = sample_in_ball(g.bytes(48))
            if admissible(c):
                out.append(math.sqrt((times(c, s1)**2).sum() / (32 * V) + (times(c, s2)**2).sum() / V))
    return out


def bits_lost(nu, log_m=lnM, a=4096):
    """Bits lost if each released response is paid at length nu."""
    m, s, M = mp.mpf(nu)**2 / 2 - log_m, mp.mpf(nu) / mp.sqrt(1 - mp.mpf(1183)**2 / V), mp.e**log_m
    G = (mp.e**(-a * m + (a * s)**2 / 2) * mp.ncdf((m - a * s * s) / s) - mp.ncdf(m / s) + a * (m * mp.ncdf(m / s) + s * mp.npdf(m / s))) / M
    return float(2**64 * K * max(h * M**(1 - h) for h in range(1, T + 1)) * G / (a * mp.log(2)))


def proved(log_m=lnM, steps=8000):
    xs = np.linspace(0, xmax, steps + 1)[steps // 8:]
    return 8 * math.exp(budget + 0.01) * max(bits_lost(nu0 * math.sqrt(b), log_m) * math.exp(-tilt * a) for a, b in zip(xs, xs[1:]))


m0, nu0 = budget / tilt, math.sqrt(2 * nominal / (64 * L * L * V))
xmax = m0 + 64 / 336 * (4 - m0) + 272 / 336 * 0.01 / tilt + 2**-20
numax = nu0 * math.sqrt(xmax)
if __name__ == "__main__":
    with Pool() as pool:
        nus = sum(pool.map(lengths, range(100, 116)), [])
    mean, worst = proved(), bits_lost(numax)
    print(f"M = {math.exp(lnM):.4f}, ln M = {lnM:.4f}, ln M over the largest length {lnM / numax:.2f}")
    print(f"{len(nus)} lengths: mean {np.mean(nus):.4f}, deviation {np.std(nus):.4f}, largest {max(nus):.4f}; the key check's bound {numax:.4f}")
    print(f"bits lost: {worst:.3g} at the bound, {mean:.2f} at the proved mean, {np.mean([bits_lost(x) for x in nus[::8]]):.1g} at the sampled mean")
    print(f"worst over proved mean: 2^{math.log2(worst / mean):.1f}")
    assert max(nus) < numax and mean < 0.58
    control("ln M lower by 5% loses more than ten bits", proved(0.95 * lnM, 800) > 10)
    if len(sys.argv) > 1:
        lo, hi = 0.78 * nu0, 1.04 * numax
        json.dump({"mean": round(float(np.mean(nus)), 5), "deviation": round(float(np.std(nus)), 5), "bound": round(numax, 5), "bits_proved": round(mean, 3),
                   "bits_at_bound": round(worst), "ticks": [x / 100 for x in range(20) if lo <= x / 100 <= hi], "histogram": np.histogram(nus, 64, (lo, hi))[0].tolist(),
                   "curve": [[round(float(x), 6), float("%.4g" % bits_lost(x))] for x in np.linspace(lo, hi, 65)]}, open(sys.argv[1], "w"))
