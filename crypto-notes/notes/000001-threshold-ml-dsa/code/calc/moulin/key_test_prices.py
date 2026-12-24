#!/usr/bin/env python3
"""What rarer failures of the tests on the key cost Moulin (proofs/key-only.md, section 7, All keys at once).

Run: python3 key_test_prices.py   (about two minutes on four cores)
A bound B on the shift fixes the window, 9 B below and 16.8 B above (specs/moulin-signing.md, section 2), and so the rate of the test. No other
loss of an attempt reads B, so attempts grow as this rate falls. The rejection theorem needs B <= 0.06273.
Part 1, looser caps. Each inequality of the key test fails with half of the chance. The first is exact. The second is estimated by weighted
sampling: the key is drawn under exp(tau |s_2(zeta)|^2) at one random root, and the range printed is two deviations of the sample.
Part 2, no secret test. A Chernoff bound over the key holds for each challenge that passes the filters. Above 0.06273 the rule for the window is
carried on with no theorem behind it. The price of a further filter counts picks that find no challenge, and not the hints of later candidates.
Part 3, no range test. Seven claims with uniform weights modulo q each open under a quotient mask of 20 bits, by the rule of OpenKey.
"""
import copy
from fractions import Fraction
from math import ceil, exp, log, log1p, log2, pi, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.fft import fft
from scipy.optimize import linprog, minimize_scalar

import params
from _moulin import CAPS, FILTER, KEY_PASS, P, Q, SETS, STEP, TAU, TOP, UNIT, VAR, test_rate

LIMIT, VALUES, SPREAD = 0.06273, np.arange(-4, 5), 20 / 3
FILTERS = (TAU + sqrt(254 * FILTER), 300, 250, 200)             # the largest |c(zeta)|^2 that the filter leaves, and three further filters
TWIST = np.exp(1j * np.pi * np.arange(128) / 256)
ROOT = np.exp(1j * np.pi * (1 - 4 * np.arange(128)) / 256)     # the roots at which embed evaluates
embed = lambda x: fft((x[..., :128] + 1j * x[..., 128:]) * TWIST, axis=-1)
power = lambda s: (np.abs(embed(s.astype(float))) ** 2)


def window(bound):
    return ceil(9 * bound * UNIT) + 4 * STEP, TOP - ceil(16.8 * bound * UNIT)


def rate(bound):
    SETS["trial"] = dict(window=window(bound))
    return test_rate("trial")


def bound_of(square):
    """B for a bound on the squared length of g c s."""
    return sqrt(4 * square / VAR) / (1 - 1 / P)


# Part 1.
def square_sums(n):
    one, out = np.bincount(VALUES**2) / 9, np.ones(1)
    while n:
        out, one, n = (np.convolve(out, one) if n & 1 else out), (np.convolve(one, one) if n > 1 else one), n >> 1
    return out


def first_cap(chance, s1, s2):
    above = np.append(np.cumsum(s1[::-1])[::-1], 0)
    tail = lambda cap: float((s2 * above[np.clip(cap + 1 - 16 * np.arange(len(s2)), 0, len(s1))]).sum())
    lo, hi = 0, len(s1) + 16 * len(s2)
    while hi - lo > 1:
        lo, hi = ((lo + hi) // 2, hi) if tail((lo + hi) // 2) > chance else (lo, (lo + hi) // 2)
    return hi, tail


class Tilt:
    """exp(tau |e|^2) is the mean of exp(Re(conj(eta) e)) over a normal eta, so the tilted law draws eta and then independent coefficients."""
    grid = np.linspace(0, 1.1, 4001) ** 2         # values of |eta|^2; the mean below reads eta through its size alone
    log_mgf = np.array([np.log(np.cosh(np.outer(sqrt(u) * np.cos(np.pi * np.arange(256) / 256), VALUES)).mean(1)).sum() for u in grid])

    def __init__(self, share):
        self.tau = share / (256 * SPREAD)
        density = np.exp(self.log_mgf - self.grid / (4 * self.tau))
        mass = np.append(0, np.cumsum((density[1:] + density[:-1]) / 2 * np.diff(self.grid)))
        assert density[-1] < 1e-12 * density.max()
        self.log_norm, self.cdf = 6 * log(mass[-1] / (4 * self.tau)), mass / mass[-1]

    def draw(self, rng, roots):
        size = np.sqrt(np.interp(rng.random((len(roots), 6)), self.cdf, self.grid))
        eta = size * np.exp(2j * np.pi * rng.random(size.shape))
        t = (np.conj(eta)[..., None] * ROOT[roots][:, None, None] ** np.arange(256)).real
        cdf = np.cumsum(np.exp(t[..., None] * VALUES), -1)
        return (cdf < rng.random(t.shape)[..., None] * cdf[..., -1:]).sum(-1) - 4


def keys(job):
    """Powers of s_1 and s_2 at the 128 roots with the weight of each key. shares = () samples directly; root fixes the tilted root."""
    seed, count, shares, root = job
    rng, tilts = np.random.default_rng(seed), [Tilt(a) for a in shares]
    s2 = rng.integers(-4, 5, (count, 6, 256))
    part = count // (len(tilts) + 1)
    for i, tilt in enumerate(tilts):
        s2[i * part:(i + 1) * part] = tilt.draw(rng, rng.integers(0, 128, part) if root is None else np.full(part, root))
    one, two = power(rng.integers(-4, 5, (count, 5, 256))).sum(1), power(s2).sum(1)
    at = two if root is None else two[:, [root]]
    ratio = sum((np.exp(t.tau * at - t.log_norm).mean(1) for t in tilts), np.zeros(count)) * part / count + 1 - len(tilts) * part / count
    return one, two, 1 / ratio


def second_test(job):
    one, two, weight = keys(job)
    return (one + 16 * two).var(1) / 2, weight


def quantile(x, weight, chance):
    """The value passed with this chance, and the relative error of the chance there."""
    order = np.argsort(-x)
    i = np.searchsorted(np.cumsum(weight[order]) / len(x), chance)
    top = weight[order][:i + 1]
    return x[order][i], sqrt((top**2).sum()) / top.sum()


def gather(pool, f, jobs):
    return [np.concatenate(x) for x in zip(*pool.map(f, jobs, 1))]


# Part 2.
def tilted(a):
    """ln E exp(a s^2), and a v with E s^2k <= (2k - 1)!! v^k under the tilted law. From k = 30 on, 16^k is below (2k - 1)!!."""
    w = np.exp(a * VALUES**2)
    odd = np.cumprod(2.0 * np.arange(1, 30) - 1)
    return log(w.mean()), max(((w / w.sum() * VALUES ** (2.0 * k)).sum() / odd[k - 1]) ** (1 / k) for k in range(1, 30))


def worst(f, most, step=0.25):
    """A bound on the sum of the convex f over the 128 values |c(zeta)|^2 <= most, whose mean is 49 and whose variance the filter bounds."""
    a = np.append(np.arange(0, most, step), most)
    y, d = f(a), a - TAU
    r = linprog(-y, A_ub=[d * d], b_ub=[2 * FILTER], A_eq=[np.ones_like(a), d], b_eq=[1, 0])
    mu, nu = -r.eqlin.marginals[1], max(0.0, -r.ineqlin.marginals[0])
    return 128 * ((y - mu * d - nu * (d * d - 2 * FILTER)).max() + nu * step**2 / 4)


def chernoff(job):
    """A length that |g c s|^2 passes with chance under 2^-bits. The part m of each |c(zeta)|^2 goes to the norm of s, the rest to a normal bound."""
    (g1, g2), bits, most, values, shrink, part = job           # shrink and part are 1 but in plants

    def length(x, m):
        theta = exp(x)
        (z1, v1), (z2, v2) = tilted(theta * m * g1 * g1), tilted(theta * m * g2 * g2)
        k1, k2 = 2 * theta * shrink * v1 * g1 * g1, 2 * theta * shrink * v2 * g2 * g2
        if k2 * (most - m) >= 1:
            return 1e30
        f = lambda a: -5 * np.log1p(-k1 * np.maximum(a - m, 0)) - 6 * np.log1p(-k2 * np.maximum(a - m, 0))
        return (shrink * (1280 * z1 + 1536 * z2) + (part * worst(f, most) if values is None else f(values).sum()) + bits * log(2)) / theta

    def best(m):
        top = -log(2 * SPREAD * g2 * g2 * (most - m))
        return minimize_scalar(length, args=(m,), bounds=(top - 4, top), method="bounded", options=dict(xatol=1e-3)).fun

    return minimize_scalar(best, bounds=(0, 70), method="bounded", options=dict(xatol=0.5)).fun


def challenges(seed, count=50000):
    rng, c = np.random.default_rng(seed), np.zeros((count, 256))
    np.put_along_axis(c, rng.random((count, 256)).argpartition(TAU, axis=1)[:, :TAU], 2.0 * rng.integers(0, 2, (count, TAU)) - 1, 1)
    a = power(c)
    a = a[a.var(1) / 2 <= FILTER + 0.5]
    peak = a.max(1)
    return np.array([len(a)]), peak, a[[np.where(peak <= most, peak, 0).argmax() for most in FILTERS]]


def shift(job):
    *rest, (g1, g2), a = job
    one, two, weight = keys(rest)
    return ((g1 * g1 * one + g2 * g2 * two) * a).mean(1), weight


# Part 3.
def claims(seed, count=4000):
    rng = np.random.default_rng(seed)
    value = (rng.integers(0, Q, (count, 2816)) - Q // 2) * rng.integers(-4, 5, (count, 2816))
    return (np.abs(value.sum(1) // Q),)


def break_even(failure):
    """The largest G at which (1 - failure)^-G stays under G."""
    lo, hi = 3, 2**60
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if -mid * log1p(-failure) < log(mid) else (lo, mid)
    return lo


if __name__ == "__main__":
    rows = {n: (SETS[n]["g"], test_rate(n)) for n in ("small", "large")}
    caps_bound = lambda g, c0, c1: bound_of(g[0] ** 2 * (TAU * c0 + 2 * sqrt(FILTER * c1)))
    for n in rows:
        assert abs(rate(float(SETS[n]["bound"])) - rows[n][1]) < 1e-6 < abs(rate(1.001 * float(SETS[n]["bound"])) - rows[n][1]), "control"
    print("control: the rule for the window returns the rates", ", ".join(f"{r:.4f}" for _, r in rows.values()), "at the printed B, and misses them at 1.001 B")
    s = np.random.default_rng(0).integers(-4, 5, 256)
    full = np.correlate(s, s, "full")[255:]
    assert np.allclose(power(s), np.abs(np.polyval(s[::-1], ROOT)) ** 2) and abs(power(s).var() / 2 - ((full[1:128] - full[255:128:-1]) ** 2).sum()) < 1e-3, "control"
    s1, s2 = square_sums(1280), square_sums(1536)
    with Pool(4) as pool:
        direct, _ = gather(pool, second_test, [(i, 5000, (), None) for i in range(60)])
        runs = [gather(pool, second_test, [(seed + i, 5000, shares, None) for i in range(40)])
                for seed, shares in ((100, (0.5, 0.7, 0.8, 0.88)), (200, (0.6, 0.75, 0.84, 0.9)))]
        print(f"Part 1. The printed caps fail with {first_cap(0.5, s1, s2)[1](CAPS[0]):.5f} (exact) and {(direct > CAPS[1]).mean():.5f} ({len(direct):,} keys)")
        for bits in (7, 10, 13):
            d, both = np.quantile(direct, 1 - 2.0**-bits), [quantile(*r, 2.0**-bits)[0] for r in runs]
            plant = quantile(runs[0][0], np.ones(len(runs[0][0])), 2.0**-bits)[0]
            assert all(abs(b / d - 1) < 0.015 for b in both) and plant > 1.5 * d, "control"
            print(f"control at 2^-{bits}: direct {d:.4g}, weighted {both[0]:.4g} and {both[1]:.4g}; with no weights {plant:.4g}")
        x, weight = (np.concatenate(v) for v in zip(*runs))
        for bits in (15, 20, 25, 30, 40):
            c0, (c1, error) = first_cap(2.0 ** -(bits + 1), s1, s2)[0], quantile(x, weight, 2.0 ** -(bits + 1))
            ends = [quantile(x, weight, 2.0 ** -(bits + 1) * (1 + k * error))[0] for k in (2, -2)]
            cells = [f"{n} B {caps_bound(g, c0, c1):.5f}, attempts x {r / rate(caps_bound(g, c0, c1)):.4f} "
                     f"({r / rate(caps_bound(g, c0, ends[0])):.4f} to {r / rate(caps_bound(g, c0, ends[1])):.4f})" for n, (g, r) in rows.items()]
            print(f"failure 2^-{bits}: caps {c0:,} and {c1:.4g} (chance to {error:.0%}, {len(x):,} weighted keys); " + "; ".join(cells))
            if bits == 25:
                loose = c0, ceil(ends[1] / 10**7) * 10**7
        trial = copy.deepcopy(params.BASE)
        trial.update(cap0=loose[0], cap1=loose[1])
        for n, (g, _) in rows.items():
            b = Fraction(ceil(caps_bound(g, *loose) * 10**8) + 1, 10**8)
            trial["sets"][n].update(bound=b, lo=window(b)[0], hi=window(b)[1])
        failed = [name for name, ok, _ in params.conditions(trial) if not ok]
        print(f"caps {loose[0]:,} and {loose[1]:,} in the conditions of params.py: B = {float(trial['sets']['small']['bound']):.8f}, "
              f"window {window(trial['sets']['small']['bound'])} and attempts x {rows['small'][1] / rate(trial['sets']['small']['bound']):.4f} for the small set; "
              f"conditions that do not hold: {failed}")

        passed, peak, tops = gather(pool, challenges, range(300, 320))
        first, a = passed.sum() / 10**6, tops[tops.max(1).argmax()]
        found = lambda p: 1 - (1 - p) ** 16
        print(f"Part 2. {first:.4f} of 10^6 challenges pass the filter; among them the largest |c(zeta)|^2 is {a.max():.1f}")
        jobs = [(g, bits, most, None, 1, 1) for most in FILTERS for g, _ in rows.values() for bits in (128, 200)]
        lengths = pool.map(chernoff, jobs, 1)
        out = iter(lengths)
        for most in FILTERS:
            share = (peak <= most).mean()
            picks = found(first) / found(first * share)
            cells = [f"{n} at 2^-{bits}: B {b:.4f}, x {picks * r / rate(b):.4f}" for n, (_, r) in rows.items() for bits in (128, 200) for b in [bound_of(next(out))]]
            print((f"the filter alone, so |c(zeta)|^2 <= {most:.1f}" if most > 300 else
                   f"also |c(zeta)|^2 <= {most} ({share:.3f} of these pass, picks x {picks:.4f})") + "; " + "; ".join(cells) + f"; limit {LIMIT}")
        g, root = rows["small"][0], int(a.argmax())
        sampled = [tops[np.where(tops.max(1) <= most, tops.max(1), 0).argmax()] for most in FILTERS]
        met = pool.map(chernoff, [(g, 200, v.max(), v, 1, 1) for v in sampled] + [(g, 200, most, None, 1, 0.5) for most in FILTERS], 1)
        assert all(met[4 + i] < met[i] < lengths[4 * i + 1] for i in range(4)), "control"
        print("control, small set at 2^-200: the same bound at the sampled challenge with the largest value under each filter gives B = "
              + ", ".join(f"{bound_of(x):.4f}" for x in met[:4]) + "; with half of the worst case planted the rows fall to " + ", ".join(f"{bound_of(x):.4f}" for x in met[4:]))
        plain, _ = gather(pool, shift, [(400 + i, 5000, (), None, g, a) for i in range(20)])
        (near, plant), far = pool.map(chernoff, [(g, 10, a.max(), a, 1, 1), (g, 10, a.max(), a, 0.9, 1)]), met[0]
        seen = np.quantile(plain, 1 - 2.0**-10)
        assert plant < seen < near, "control"
        print(f"control at this challenge, small set, 2^-10: B {bound_of(seen):.4f} on {len(plain):,} keys, {bound_of(near):.4f} by the bound, {bound_of(plant):.4f} with 0.9 of the variance")
        y, w = gather(pool, shift, [(500 + i, 5000, (0.95, 1.0, 1.05, 1.1), root, g, a) for i in range(20)])
        deep, error = quantile(y, w, 2.0**-200)
        over = w[4 * y > VAR * (LIMIT * (1 - 1 / P)) ** 2]
        print(f"at this challenge and 2^-200: B {bound_of(far):.4f} by the bound, {bound_of(deep):.4f} by weighted sampling (chance to {error:.0%}, {len(y):,} keys); "
              f"a key passes the limit with 2^{log2(over.sum() / len(y)):.0f} (chance to {sqrt((over**2).sum()) / over.sum():.0%})")

        (k,) = gather(pool, claims, range(600, 625))
    normal = sqrt(2816 * SPREAD / 12 * 2 / pi)
    assert abs(k.mean() - normal) < 4 * k.std() / sqrt(len(k)) < abs(k.mean() - normal * sqrt(1280 / 2816)), "control"
    failure = 7 * normal / 2**20
    print(f"Part 3. Mean quotient of a claim {normal:.1f} (sampled {k.mean():.2f}, one deviation {k.std() / sqrt(len(k)):.2f}, {len(k):,} claims; control, weights on s_1 alone: "
          f"{normal * sqrt(1280 / 2816):.1f}); seven claims fail with 2^{log2(failure):.2f} and err with q^-7 = 2^{-7 * log2(Q):.0f}")
    both = 1 - KEY_PASS["standard"][0] * KEY_PASS["standard"][1]
    for label, d in (("0.04", 0.04), (f"{both:.4f}, the tests as specified", both), ("seven claims and caps at 2^-25", failure + 2.0**-25),
                     ("seven claims and the printed caps", failure + 1 - KEY_PASS["standard"][0])):
        print(f"planting in all keys beats the guess up to G = {break_even(d):,} (2^{log2(break_even(d)):.1f}) at a failure chance of {label}")
