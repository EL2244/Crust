"""The largest pointwise ratio of the distribution of one coefficient of Rime's Sample to the exact discrete Gaussian.

Run: python3 sampler_tail.py   (about two minutes on one core, and it uses all cores; or name variances, as integers or fractions top/den)

sampler.py forms the distribution in integers. For each of its variances this script prints the largest excess
mass / ideal - 1, the place where it stands, and the last place where the mass is above the ideal, both in standard
deviations. The control moves one unit of 2^-104 between two sizes near ten deviations, and must raise the excess.
"""
import sys
from multiprocessing import Pool
from mpmath import mp, mpf, exp, log, sqrt

import sampler
from sampler import BLUR, CLEAR, PIECES, REBALANCED_65, STOCK_65, STOCK_87


def tail(arg, masses=None):
    top, den = (list(map(int, arg.split("/"))) + [1])[:2]
    masses, total = masses or sampler.masses_of(top, den)
    assert masses[0] + 2 * sum(masses[1:]) == total
    V = mpf(top) / den
    Z = sqrt(2 * mp.pi * V) * (1 + 2 * sum(exp(-2 * mp.pi**2 * V * k * k) for k in range(1, 40)))
    fix = lambda x: int(x * mpf(2)**400)
    g, ratio, step, shift = fix(1 / Z), fix(exp(-1 / (2 * V))), fix(exp(-1 / V)), 400 - total.bit_length() + 1
    best, at, last = 0, 0, 0
    for x, p in enumerate(masses):
        excess = (((p << shift) - g) << 200) // g
        if excess > 0:
            last = x
        if excess > best:
            best, at = excess, x
        g, ratio = g * ratio >> 400, ratio * step >> 400
    return float(log(best, 2)) - 200, float(at / sqrt(V)), float(last / sqrt(V))


def control():
    masses, total = sampler.masses_of(13998, 256)
    masses[74], masses[73] = masses[74] + 1, masses[73] - 1  # 74 is ten deviations; a unit is 2^-105 on each side
    return tail("13998/256", (masses, total))[0], tail("13998/256")[0]


if __name__ == "__main__":
    args = sys.argv[1:] or [str(k * v * 10**5) for v in STOCK_65 + STOCK_87 + REBALANCED_65 for k in (1, 32)] + PIECES + CLEAR + BLUR
    with Pool() as pool:
        results = pool.map(tail, args, 1)
    for arg, (excess, at, last) in zip(args, results):
        print(f"variance {arg}: largest ratio 1 + 2^{excess:.1f} at {at:.2f} deviations, above the ideal up to {last:.2f}")
    worst = max(results)
    print(f"largest 1 + 2^{worst[0]:.1f}, at {worst[1]:.2f} deviations; last place above the ideal {max(r[2] for r in results):.2f}")
    spoiled, plain = control()
    print(f"control 1 + 2^{spoiled:.1f} against 1 + 2^{plain:.1f}: {'seen' if spoiled > plain + 10 else 'not seen'}")
    sys.exit(spoiled <= plain + 10)
