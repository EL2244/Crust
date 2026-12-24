"""Numbers for proofs/lower-bounds/hidden-directions.md: the bounds for periodic patterns (section 2) and the tables that match moments (section 3),
and for the comment of lean/LowerBounds/Reject/Hidden/Statement.lean.

Run:  python3 hidden-directions.py

A lower bound must lie above its printed figure by under 1%. Any other figure is rounded to the printed digits and compared.
Controls: a pattern that beats the plain cut, a period too wide for the corollary, a linear program on a grid, and tables with one end moved.
"""
import sys
from math import exp, expm1, log, log1p, log2, pi, sqrt
from multiprocessing import Pool

import numpy as np
from mpmath import mp, mpf, ncdf
from numpy.polynomial.hermite_e import hermeroots, hermeval
from scipy.optimize import linprog, minimize_scalar

from _matched_tables import B0, moments, tables

B0, EPS, SIZES = float(B0), 2.0 ** -64, (5, 9, 13, 17)
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


above = lambda xs, printed: all(p <= x < 1.01 * p for x, p in zip(xs, printed))
digits = lambda p: max(len(f"{p:g}".replace(".", "").strip("0")), 2 if p < 100 else 3)
rounds = lambda xs, printed: all(float(f"{x:.{digits(p)}g}") == p for x, p in zip(xs, printed))
row = lambda xs: " ".join(f"{x:10.5g}" for x in xs)


@mp.workdps(40)
def cut(shift, eps=EPS):
    """The edge K and ln M of the plain cut. The bisection keeps the lower end, so ln M is rounded down."""
    b, low, high = mpf(shift), mpf(0), mpf(14)
    for _ in range(50):
        k = (low + high) / 2
        deficit = ncdf(-k) - 2 * mp.exp(b * k / 2 + b * b / 8) * ncdf(-k - b / 2) + mp.exp(b * k + b * b / 2) * ncdf(-k - b)
        low, high = (k, high) if deficit > eps else (low, k)
    return float(low), float(low * b + b * b / 2)


spread = lambda period: 2 * sum(exp(-2 * pi ** 2 * k * k / period ** 2) for k in range(1, 40))


def theorem_1(t, period):
    shift, z = B0 * sqrt(t), 1 + spread(period)
    edge, ln_m = cut(shift, z * EPS)
    assert edge >= period
    return exp(t * (ln_m - shift * period - log(z)))


def theorem_2(t, period, directions=1, b0=B0):
    """Each noise width s gives a bound. We take the best s of a grid and refine it."""
    def ln_m(s):
        f = (1 - expm1(min(1, directions * log1p(spread(period / s))))) / (1 + spread(period)) ** directions
        return cut(b0 * sqrt(t * (1 - s * s)), EPS / f)[1] + log(f) if f > 0 else -9.0
    step = min(1.3 * period, 1) / 40
    s = max((step * i for i in range(8, 40)), key=ln_m)
    return exp(-t * minimize_scalar(lambda s: -ln_m(s), bounds=(s - step, s + step), method="bounded", options=dict(xatol=step / 1000)).fun)


def best_pattern(t, period, cells=100):
    """The least M^T at which a pattern has deficit eps, with pattern and deficit sampled at 100 points of a period. The deficit is convex in the pattern, so a multiplier finds it."""
    shift = B0 * sqrt(t)
    x = ((np.arange(cells) + 0.5) / cells * period)[:, None] - np.arange(int(4 / period), int(14 / period) + 2)[None, :] * period
    weight = np.exp(-x * x / 2) / sqrt(2 * pi) / EPS
    high = cut(shift)[1] + 1e-6
    low = high - shift * period - 0.01
    for _ in range(20):
        ln_m = (low + high) / 2
        root = np.exp((ln_m + shift * x - shift * shift / 2) / 2)
        a, b = -6.0, 12.0
        for _ in range(32):
            price, under, over = (a + b) / 2, np.full(cells, 1e-9), np.full(cells, 3.0)
            for _ in range(32):
                p = (under + over) / 2
                steep = (weight * np.maximum(1 - root / np.sqrt(p)[:, None], 0)).sum(1) > exp(price)
                under, over = np.where(steep, under, p), np.where(steep, p, over)
            a, b = (price, b) if under.mean() < 1 else (a, price)
        gap = np.maximum(np.sqrt(under / under.mean())[:, None] - root, 0)
        low, high = (ln_m, high) if (weight * gap * gap).sum(1).mean() * period > 1 else (low, ln_m)
    return exp(t * high)


def any_test(t, s, delta):
    """The theorem of reject-gauss.md at the weights 11/28 and 17/28, with the shift times sqrt(1 - s^2) and delta added to the root of the error."""
    curve = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
    w1, w2 = 11 / 28, 17 / 28
    b0 = min(sqrt((49 * 1280 * r1 ** 2 / 124000 ** 2 / w1) ** w1 * (49 * 1536 * r2 ** 2 / 24500 ** 2 / w2) ** w2) for r2, r1 in curve)
    discount = (1 - 98 * w1 / 5 / 256) ** w1 * (1 - 98 * w2 / 6 / 256) ** w2
    best = 0.0
    for k in (6 + i / 50 for i in range(150)):
        x = (sqrt(EPS) + delta) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))
        if x < 1:
            best = max(best, min(2, (k + k / (k * k + 2)) * b0 * sqrt(discount * t * (1 - s * s))) + 2 * log(1 - x))
    return exp(t * best)


def on_a_grid(j, shift, step=0.005):
    """M by a linear program: the largest pass rate over accept chances on a grid that match 2j - 2 moments."""
    x = np.arange(-9, 9 + step / 2, step)
    mass = np.exp(-x * x / 2) / sqrt(2 * pi) * step * np.minimum(1, np.exp(shift * x - shift * shift / 2))
    rows = np.array([mass * hermeval(x, [0] * k + [1]) for k in range(1, 2 * j - 1)])
    return -1 / linprog(-mass, A_eq=rows / np.abs(rows).max(1, keepdims=True), b_eq=np.zeros(2 * j - 2), bounds=(0, 1), method="highs-ds").fun


def dual(ends, shift):
    """The lower bound E P / E[env P+] on M, by quadrature, for the polynomial P with the given roots."""
    x = np.linspace(-14, 14, 280001)
    p = np.exp(-x * x / 2) * np.prod(x - np.array(ends)[:, None], axis=0)
    return p.sum() / (np.maximum(p, 0) * np.minimum(1, np.exp(shift * x - shift * shift / 2))).sum()


def key_check(seed, n=50000):
    """For Gaussian key parts: the bound on the squared shift under the filter, and the mean squared shift, in units of b0^2 T."""
    rng, w1, w2 = np.random.default_rng(seed), (6.3 / 124000) ** 2, (1.41 / 24500) ** 2
    h = (w1 * rng.gamma(5, 1, (n, 128)) + w2 * rng.gamma(6, 1, (n, 128))) / (5 * w1 + 6 * w2)
    return h.mean(1) + sqrt(64 ** 2 / 49 ** 2) * h.std(1), h.mean(1)


longest = lambda t: 1.2 * B0 * sqrt(t)
LWE = sqrt(2 * pi) / (2 * sqrt(2816))


def table(j):
    return tables(j, [longest(t) for t in (9, 13, 17)])


if __name__ == "__main__":
    with Pool() as pool:
        js = (14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2)
        matched = pool.map_async(table, js, chunksize=1)
        jobs = [(t, period, 1) for period in (LWE, 0.1, 0.3, 0.5, 1) for t in SIZES] + [(t, 0.1, 2816) for t in SIZES]
        two = dict(zip(jobs, pool.starmap(theorem_2, jobs)))
        periods = [(0.1, 1), (0.1, 2816), (0.3, 1), (0.3, 2816), (1, 1), (1, 2816), (2.5, 1), (2.6, 1), (1.3, 2816), (1.31, 2816)]
        lean = pool.starmap(theorem_2, [(17, *job, 0.0836 / sqrt(17)) for job in periods])
        found = pool.starmap(best_pattern, [(17, 0.3), (17, 1.0)])
        keys = pool.map(key_check, range(8))
        grid = pool.starmap(on_a_grid, [(j, longest(17)) for j in (3, 5, 7)])
        matched = dict(zip(js, matched.get()))

    print(f"1. Periodic patterns: attempts at T = 5, 9, 13, 17, b0 = {B0:.6f}")
    plain = [exp(t * cut(B0 * sqrt(t))[1]) for t in SIZES]
    print(f"   plain cut                         {row(plain)}   edges " + " ".join(f"{cut(B0 * sqrt(t))[0]:.2f}" for t in SIZES))
    check("the plain cut: 5.87, 75.0, 1,890, 83,700", above(plain, (5.87, 75.0, 1890, 83700)))
    check("the period of continuous LWE at gamma = 2 sqrt(2816) is 0.0236", rounds([LWE], [0.0236]))
    one = {period: [theorem_1(t, period) for t in SIZES] for period in (LWE, 0.1, 0.3, 0.5, 1)}
    for period in one:
        print(f"   period {period:.4f}: Theorem 1          {row(one[period])}")
        print(f"                  Theorem 2          {row(two[t, period, 1] for t in SIZES)}")
    print(f"   2,816 directions, periods to 0.1  {row(two[t, 0.1, 2816] for t in SIZES)}")
    check("one period, 0.3: 5.48, 63.6, 1,420, 54,600", above(one[0.3], (5.48, 63.6, 1420, 54600)))
    check("one period, 1: 4.68, 43.4, 730, 20,200", above(one[1], (4.68, 43.4, 730, 20200)))
    for period, printed in ((LWE, (5.86, 74.9, 1880, 83500)), (0.1, (5.84, 74.1, 1850, 81100)), (0.3, (5.65, 68.7, 1620, 67100)), (1, (4.28, 36.2, 552, 13700))):
        check(f"mixtures, periods up to {period:.3g}: {printed}", above([two[t, period, 1] for t in SIZES], printed))
    check("2,816 directions, periods up to 0.1: 5.82, 73.4, 1,820, 79,200", above([two[t, 0.1, 2816] for t in SIZES], (5.82, 73.4, 1820, 79200)))
    check("Theorem 2 is the stronger one up to 0.5, and Theorem 1 at 1",
          all((two[t, period, 1] > one[period][i]) == (period < 1) for period in one for i, t in enumerate(SIZES)))
    print(f"   the best pattern, sampled at 100 points of a period, T = 17, periods 0.3 and 1: {found[0]:.5g}, {found[1]:.5g}")
    check("the best patterns take 83,400 and 71,300", rounds(found, (83400, 71300)))
    check("control: they lie above both bounds and below the plain cut, so the theorems need their losses",
          all(max(one[p][3], two[17, p, 1]) < x < plain[3] for p, x in zip((0.3, 1), found)))
    defect = [log2((1 + spread(sqrt(1 / 1.44 + x * x / 49))) / (1 - spread(x / sqrt(0.98))) - 1) for x in (LWE, 0.8, 0.82)]  # it rises with the period x
    with_pattern, without = [any_test(t, 1.2 * LWE, 2.0 ** -39) for t in SIZES[1:]], [any_test(t, 0, 0) for t in SIZES[1:]]
    print("   the corollary: log2 of the factor's defect at s = 1.2 periods, periods 0.0236, 0.8, 0.82: " + ", ".join(f"{x:.2f}" for x in defect))
    print(f"   any test on free inputs, period 0.0236, T = 9, 13, 17: {row(with_pattern)} against {row(without)}")
    check("up to period 0.8 the image of the target is key-free within 2^-39; control: at 0.82 it is not", max(defect[:2]) < -39 < defect[2])
    check("the counts fall by under 1% and stay above 66, 1,500 and 60,000",
          all(p <= x < y < 1.01 * x for x, y, p in zip(with_pattern, without, (66, 1500, 60000))))
    cuts = [exp(17 * cut(shift, 2.0 ** -bits)[1]) for shift, bits in ((0.0812, 64), (0.0836, 61), (0.0836, 40))]
    print(f"   Theorem 2 for M^17 at B = 0.0836, 1 and 2,816 directions, periods 0.1, 0.3, 1: {row(lean[:6])}")
    print(f"   1 direction at 2.5 and 2.6, 2,816 at 1.3 and 1.31: {row(lean[6:])}; plain cut at B = 0.0812, at error 2^-61, at 2^-40: {row(cuts)}")
    check("81,000 and 79,100, 67,100 and 53,900, 13,700 and 596", above(lean, (81000, 79100, 67100, 53900, 13700, 596)))
    check("the bound falls under 1 between periods 2.5 and 2.6, and between 1.3 and 1.31", lean[7] < 1 < lean[6] and lean[9] < 1 < lean[8])
    check("the plain cut falls under 60,000 at B = 0.0812 and at 2^-61, and takes about 3,100 at 2^-40", max(cuts[:2]) < 60000 and round(cuts[2], -2) == 3100)

    print("\n2. The key check: a bound on the shift for all challenges that pass the filter")
    bound, mean = (np.concatenate(part) for part in zip(*keys))
    ratio, whole = np.percentile(np.sqrt(bound / mean), [1, 50, 99]), sqrt(np.quantile(bound, 0.98 ** (1 / 17)))
    passes = (bound <= 1.44).mean()
    print(f"   over the key's mean shift, 1%, 50%, 99%: {ratio[0]:.3f}, {ratio[1]:.3f}, {ratio[2]:.3f}; passes at 1.2: {passes:.3f}, 17 at once: {passes ** 17:.3f}; 98% of whole keys: {whole:.3f}")
    check("1.16, 1.18 and 1.21; 84%, and 5 to 6% for 17; 1.24", rounds([*ratio, passes, whole], (1.16, 1.18, 1.21, 0.84, 1.24)) and 0.05 < passes ** 17 < 0.06)

    print("\n3. Tables for shifts up to 1.2 b0 sqrt(T): j | largest root | slope at T = 17 | attempts at T = 9, 13, 17 | mass of the bands at T = 17")
    slope, attempts, over = {}, {}, []
    for j in sorted(matched):
        root = hermeroots([0] * j + [1]).max()
        slope[j], attempts[j] = log(matched[j][longest(17)]["M"]) / longest(17), [matched[j][longest(t)]["M"] ** t for t in (9, 13, 17)]
        over += [log(matched[j][longest(t)]["M"]) / longest(t) - root for t in (9, 13, 17)] if 3 <= j <= 11 else []
        print(f"   {j:2d} | {root:.3f} | {slope[j]:.3f} | {row(attempts[j])} | {matched[j][longest(17)]['bands']:.3f}")
    last = [exp(t * cut(longest(t))[1]) for t in (9, 13, 17)]
    print(f"   plain cut: slope {log(last[2]) / 17 / longest(17):.3f} | {row(last)}; slopes over the roots, j = 3 to 11: {min(over):.3f} to {max(over):.3f}")
    check("each M meets the lower bound of its polynomial within 10^-9", all(abs(dual(x["ends"], b) / x["M"] - 1) < 1e-9 for t in matched.values() for b, x in t.items()))
    check("control: the bound falls short by over 10^-5 once a root moves by 0.05",
          all(dual([x["ends"][0] - 0.05] + x["ends"][1:], b) < (1 - 1e-5) * x["M"] for t in matched.values() for b, x in t.items()))
    check("slopes at T = 17", rounds([slope[j] for j in (3, 5, 6, 7, 8, 10)] + [log(last[2]) / 17 / longest(17)], (1.84, 2.93, 3.39, 3.81, 4.21, 4.92, 8.03)))
    check("slopes lie 0.05 to 0.11 above the largest root", 0.045 <= min(over) and max(over) < 0.115)
    for i, (t, printed) in enumerate(((9, (3.3, 6.8, 9.2, 12, 16, 25, 184)), (13, (8.1, 28, 48, 77, 121, 271, 9060)), (17, (23, 148, 326, 669, 1310, 4400, 883000)))):
        check(f"attempts at T = {t}: {printed}", rounds([attempts[j][i] for j in (3, 5, 6, 7, 8, 10)] + [last[i]], printed))
    check("j = 9, 11 and 14 at T = 17: 2,440, 7,690 and 35,600", rounds([attempts[j][2] for j in (9, 11, 14)], (2440, 7690, 35600)))
    check("j = 9 and 11 at T = 9 and 13: 20, 31, 183, 394; j = 14: 56, 1,100", rounds([attempts[j][i] for i in (0, 1) for j in (9, 11)] + attempts[14][:2], (20, 31, 183, 394, 56, 1100)))
    check("the bands hold 13%, 29% and 36% at j = 3, 7 and 10", [round(100 * matched[j][longest(17)]["bands"]) for j in (3, 7, 10)] == [13, 29, 36])
    check("control: a linear program on a grid returns M^17 within 0.02% at j = 3, 5, 7", all(abs(m ** 17 / attempts[j][2] - 1) < 0.0002 for m, j in zip(grid, (3, 5, 7))))
    ends = [mpf(x) for x in matched[7][longest(17)]["ends"]]
    left = [max(abs(v) for v in moments(e, mpf(longest(17)), 12)[1:]) for e in (ends, [ends[0] - mpf("0.001")] + ends[1:])]
    check("control: the moments vanish at j = 7, and do not once an end moves by 0.001", left[0] < 1e-13 and left[1] > 1e-7)
    sys.exit(1 if failed else 0)
