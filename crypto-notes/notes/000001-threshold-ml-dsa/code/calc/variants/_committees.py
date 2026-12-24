"""The joint test on a grid for groups of signers: the law of a rounded score, the level, the ranges and the loss."""
from math import exp, log, log2, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import logsumexp, ndtri

from _few import PS, _keycheck, widths

STEP, MOD, V0 = log(2) / 32, 512, 1183**2          # the grid of scores, the modulus of the opened number, the reserve
LOG_QA, CUT, BUDGET = 70, 200, 0.4                 # prepared attempts, bits of each tail that is cut, nats for the clip
CELL_RATIO = (8185 * 1024 / 8380417) ** 1536       # the largest mass of a vector of cells over the uniform one


def law(B, level, sub=32):
    """log masses of n = floor(t + dither) for t = (level - score) / STEP and a score N(-B^2/2, B^2)."""
    mean, dev = (level + B * B / 2) / STEP, B / STEP
    n = np.arange(int(mean - 19 * dev) - 2, int(mean + 19 * dev) + 2)
    f = (np.arange(sub) + 0.5) / sub
    density = -(n[:, None] + f - mean) ** 2 / (2 * dev * dev) - log(dev * sqrt(2 * np.pi) * sub)
    stay = (np.exp(-STEP * f) - exp(-STEP)) / -np.expm1(-STEP)
    out, up = logsumexp(density + np.log(stay), axis=1), logsumexp(density + np.log1p(-stay), axis=1)
    out[1:] = np.logaddexp(out[1:], up[:-1])
    return n, out


def add(a, b):
    out = np.full(len(a[0]) + len(b[0]) - 1, -np.inf)
    for i, x in enumerate(a[1]):
        out[i:i + len(b[0])] = np.logaddexp(out[i:i + len(b[0])], x + b[1])
    return np.arange(a[0][0] + b[0][0], a[0][-1] + b[0][-1] + 1), out


def lack(B, level, groups):
    """The law of the known groups' total n', ln delta(n') for delta = E(rho^(n' + n) - 1)+, and the law of the whole sum."""
    one = known = law(B, level / groups)
    for _ in range(groups - 2):
        known = add(known, one)
    total = one[0][None, :] + known[0][:, None]
    gain = np.log(np.expm1(np.clip(-STEP * total, 1e-300, 600)))
    return known, logsumexp(np.where(total < 0, one[1] + gain, -np.inf), axis=1), add(known, one)


def clip(B, level, groups, alpha=1):
    """Nats lost over all prepared attempts: Q_a CELL_RATIO E(w^alpha - 1) / alpha, with the low tail of n' cut if alpha > 1."""
    (_, mass), delta, _ = lack(B, level, groups)
    keep = np.logaddexp.accumulate(mass) > -CUT * log(2) if alpha > 1 else mass > -np.inf
    power = alpha * np.log1p(np.exp(np.minimum(delta, 50)))
    term = np.where(power > 1e-9, np.log(np.expm1(np.clip(power, 1e-300, 700))), delta + log(alpha))
    return exp(min(logsumexp((mass + term)[keep]) + LOG_QA * log(2), 700)) * CELL_RATIO / alpha


def level_for(B, groups):
    spread = sqrt(groups) * B
    return brentq(lambda x: log(clip(B, x, groups) / BUDGET), 8 * spread, 14 * spread, xtol=2e-4)


def ranges(B, level, groups, mod=MOD):
    """(n_min, n_max, chain, W): the sum lies in [n_min, n_max] but for 2^-CUT on each side."""
    n, mass = lack(B, level, groups)[2]
    lo = n[np.logaddexp.accumulate(mass) > -CUT * log(2)][0]
    hi = n[np.logaddexp.accumulate(mass[::-1])[::-1] > -CUT * log(2)][-1]
    chain = min((mod - 32 + min(lo, 0)) // 32, mod // 32 - 1, (hi + 287) // 32)
    return int(lo), int(hi), int(chain), int(min(32 * chain - hi, 256))


def best_order(B, level, groups):
    """(order, bits lost) for the bound by Hoelder's inequality, at the level 2^-204 of a stock key in gates. The factor 1.012
    takes 1.207 to 1.21 and exact scores to the streams; 0.033 pays the masses of E, the samplers and the power 2^-14."""
    loss = lambda a: 204 / a + 1.012 * clip(B, level, groups, a) / log(2) + 0.033
    return min(((a, loss(a)) for a in range(16, 257, 8)), key=lambda x: x[1])


def shares(dist, outside, count, rng, part=3):
    """count shares s + o / part, for the sum o of 'outside' further pieces. A dist of two variances means a normal share."""
    if dist is None:
        x = rng.integers(-4, 5, (count, 11, 256)).astype(float)
        if outside >= 7:
            return x + rng.normal(0, sqrt(outside * 20 / 3) / part, x.shape)
        return x + sum(rng.integers(-4, 5, x.shape) for _ in range(outside)) / part
    return rng.standard_normal((count, 11, 256)) * np.sqrt(np.repeat(dist, (5, 6)) * (1 + outside / part**2))[:, None]


def statistic(x, rms=50.0):
    """49 a_0 + 2 sqrt(1250 sum a_d^2), and 49 a_0, for the autocorrelation a of each share (second part times 32)."""
    f = np.fft.ifft(x * _keycheck.TWIST, axis=2)[:, :, :128] * 256
    p = f.real**2 + f.imag**2
    xi = p[:, :5].sum(axis=1) + 32 * p[:, 5:].sum(axis=1)
    return 49 * xi.mean(axis=1) + rms * xi.std(axis=1), 49 * xi.mean(axis=1)


def bound(dist, outside, number, count=30000, rms=50.0, part=3):
    """The value of the statistic that all 'number' shares of a key stay under but for 1.3% (a union bound, on a
    quadratic fit against the normal quantile), and the mean energy."""
    rng = np.random.default_rng(1)
    x, mean = map(np.concatenate, zip(*[statistic(shares(dist, outside, 500, rng, part), rms) for _ in range(count // 500)]))
    rank = (np.arange(count) + 0.5) / count
    fit = np.polyfit(ndtri(rank[rank > 0.5]), np.sort(x)[rank > 0.5], 2)
    return float(np.polyval(fit, -ndtri(0.013 / number))), float(mean.mean())


def filter_loss(hidden):
    """What the filter's bound 1,250 takes from the rate of combining at 2,048 (committees_filter.py)."""
    return float(np.polyval(np.polyfit([20, 21, 22, 23], [.0059, .0102, .0158, .0227], 2), hidden / 1000))


def rows(top, groups, roundings, mod=MOD):
    """(hidden, V, B, level, c less the filter's loss) for each width, with B rounded up to four places."""
    slope = {B: level_for(B, groups) / B for B in (0.04, 0.06, 0.08, 0.11, 0.15)}
    for hidden, v, c in widths(groups, roundings):
        B = np.ceil(sqrt(top / (32 * (v - V0))) * 1e4) / 1e4
        level = B * float(np.interp(B, list(slope), list(slope.values())))
        yield hidden, v, B, level, c - filter_loss(hidden)
