"""Tests of the nonce audit in proofs/pingo-robust.md, their thresholds, and the bound on what passes them."""
import json
import sys
from itertools import combinations
from math import ceil, comb, exp, log, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr, ndtr, ndtri
from scipy.stats import gamma

from _few import PS, ROUNDING, rime

_steer, _mldsa = rime("_steer"), rime("_mldsa")
_rows = json.loads((Path(__file__).absolute().parent / "_pingo_rows.json").read_text())
ROWS = {(t, n): _rows[f"ramp {t} {n} {t}"] for t, n in ((7, 10), (13, 19), (17, 25))}  # B, level, chain, deviations
HALF = (_mldsa.Q - 1) / 2048  # half the width of a cell
EDGE, SLACK, SLACK2 = PS.gamma1 - PS.beta, 2500, 600  # the verifier's bound on z, a margin on it in the calm rate of disputes, and room on e for c times the key less the honest signers' rests
CLIP, TILTS, UNDER, OVER = 3.5, (0.8, 1.2), (0, 0.5, 1, 1.5, 2, 2.5, 3), (0, 0.5, 1, 1.5, 2, 3)  # bulk up to CLIP, tail above it
TESTS = 5 * (len(TILTS) + len(UNDER)) + len(TILTS) + len(OVER) + 1 + 3  # a party's level is split evenly over its tests
STEP, WIDER = 1 / 64, 0.85  # WIDER times HALF^2 is a normal variance that lies over the cell error in convex order


def widths(t, n):
    """Deviations of one signer's y, of its e (noise and cell error), and of the noise alone."""
    *_, first, second = ROWS[t, n]
    return first / sqrt(t), second / sqrt(t), sqrt(second**2 / t - ROUNDING)


def law():
    """Masses of |x| on steps of STEP, for a standard normal x."""
    tail = 2 * ndtr(-np.arange(0, 16 / STEP + 1) * STEP)
    return np.append(-np.diff(tail), tail[-1])


def fold(mass, count, top):
    """The masses of a sum of 'count' copies, with all from 'top' on in one place."""
    total, power, cut = np.array([1.0]), mass, lambda v: np.append(v[:top], v[top:].sum())
    while count:
        if count & 1:
            total = cut(np.convolve(total, power))
        count >>= 1
        if count:
            power = cut(np.convolve(power, power))
    return total


def tail_point(mass, count, bits, top):
    """The least h with Pr[sum > h] <= 2^-bits, for masses on 0, 1, 2, ..."""
    over = np.cumsum(fold(mass, count, top)[::-1])[::-1]
    assert over[-1] <= 2.0**-bits
    return int(np.argmax(over <= 2.0**-bits)) - 1


def part(bits, polys=5, clip=CLIP):
    """Thresholds for one part: mean cosh of clipped values in a polynomial and in the part, count and excess above the clip."""
    m = law()
    up, n = (np.arange(len(m)) + 1) * STEP, 256 * polys  # each step is read at its upper end
    out = dict(one=[], all=[], clip=clip)
    for lam in TILTS:
        v = np.cosh(lam * np.minimum(up, clip))
        for name, count in (("one", 256), ("all", n)):
            f = lambda s: np.log((m * np.exp(s * (v - v.max()))).sum()) / s + v.max() + bits * log(2) / count / s
            out[name].append(min(f(s) for s in np.geomspace(1e-3, 30, 300)))
    out["loss"] = []
    for t in UNDER:
        v = np.maximum(np.minimum(up - STEP / 2, clip) - t, 0)  # midpoints, with Hoeffding's term for the step
        out["loss"].append(min(np.log((m * np.exp(s * (v - clip))).sum()) / s + clip + s * STEP**2 / 8 + 1e-4 + bits * log(2) / 256 / s for s in np.geomspace(1e-2, 30, 300)))
    k = int(clip / STEP)
    out["count"] = tail_point(np.array([m[:k].sum(), m[k:].sum()]), n, bits, 300)
    out["excess"] = [STEP * tail_point(np.append(m[:k + int(t / STEP)].sum(), m[k + int(t / STEP):]), n, bits, 4000) for t in OVER]
    return out


def above(points, total):
    """Places and masses of a measure of this total mass that lies, in increasing convex order, over each measure whose
    sums of (x - t)+ are at most v at the points (t, v), the last of which has v = 0."""
    hull = []
    for p in points:
        while len(hull) > 1 and (hull[-1][1] - hull[-2][1]) * (p[0] - hull[-2][0]) >= (p[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(p)
    while len(hull) > 2 and hull[0][1] - hull[1][1] > total * (hull[1][0] - hull[0][0]):  # no slope is steeper than the mass
        hull = [(hull[0][0], hull[1][1] + total * (hull[1][0] - hull[0][0]))] + hull[1:]
        break
    slope = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in zip(hull, hull[1:])] + [0.0]
    return np.array([t for t, _ in hull]), np.diff([min(-total, slope[0])] + slope)


def signed(places, masses):
    size = int(places[-1] / STEP) + 2
    out = np.zeros(2 * size + 1)
    for x, p in zip(places, masses):
        k = ceil(x / STEP - 1e-9)
        out[size + k] += p / 2
        out[size - k] += p / 2
    return out


def sums(hs):
    """Masses of the sum at one place: with all cheaters clipped, and with one or more of them above the clip."""
    low, both = np.array([1.0]), np.array([1.0])
    for h in hs:
        end = min(t + v for t, v in zip(OVER, h["excess"]))
        places, counts = above([(t, v) for t, v in zip(OVER, h["excess"]) if t < end] + [(end, 0.0)], h["count"])
        a, b = signed(CLIP + places, counts / 256), signed(*above(list(zip(UNDER, h["loss"])) + [(CLIP, 0.0)], 1.0))
        b = np.pad(b, (len(a) - len(b)) // 2)
        low, both = np.convolve(low, b), np.convolve(both, a + b)
    return (np.arange(len(low)) - len(low) // 2) * STEP, low, np.maximum(both - low, 0)


def convex(u, edge, s):
    """A convex function above Q((edge - u)/s)."""
    return np.where(u <= edge, ndtr((u - edge) / s), 0.5 + (u - edge) / (s * sqrt(2 * pi)))


def moved(u, edge, s, by):
    """A function above the largest mean of convex(u + d) and convex(u - d) over lists d of mean square by[0] and size at most by[1]."""
    square, most = by
    d = np.linspace(most / 200, most, 200)[:, None]
    plain = convex(u, edge, s)
    rise = (convex(u + d, edge, s) + convex(u - d, edge, s)) / 2 - plain  # nondecreasing in d, so each step is read at its upper end
    first = square * np.where(u - d[0] <= edge, np.exp(-((np.minimum(u + d[0], edge) - edge) / s)**2 / 2) * (edge - u + d[0]) / (s**3 * sqrt(2 * pi)), 0) / 2
    return plain + np.maximum(first, square * (rise[1:] / d[:-1]**2).max(axis=0))


def beyond(hs, honest, edge, by=None):
    """A bound on Pr[some |u + d + N| > edge] as (bulk, tails). N is normal of variance 'honest', and by bounds d as in moved."""
    s, w, bulk = sqrt(honest), np.arange(-40, 40, 0.01), np.inf
    for n, lam in enumerate(TILTS):
        peak, mean = float((log_ndtr(w / s) - lam * w).max()) + 1e-4, 0  # Q((edge - u)/s) <= exp(peak + lam (u - edge))
        peak += log(1 + by[0] * (np.cosh(lam * by[1]) - 1) / by[1]**2) if by else 0
        for h in hs:
            one, whole = h["one"][n], h["all"][n]
            full = min(5, int(5 * (whole - 1) // (one - 1)))
            c = [one] * full + ([1 + 5 * (whole - 1) - full * (one - 1)] + [1] * (4 - full)) * (full < 5)
            mean += sum(x**len(hs) for x in c) / len(hs)
        bulk = min(bulk, 512 * exp(peak - lam * edge) * mean)
    u, low, high = sums(hs)
    g = moved(u, edge, s, by) if by else convex(u, edge, s)
    return min(bulk, 2560 * float(low @ g)), 512 * float(high @ g)


# Table 2 of specs/pingo.md: the size of groups, the variances of a piece and of a noise in two parts, and the weights
RAMP = {7: (3, (9143046, 383717), (29940486, 1256545), (231703, 112519, 77815)), 13: (3, (376105, 15785), (254287566, 10671960), (33002, 14348, 9865)),
        17: (3, (31224, 1311), (607724451, 25505026), (14840, 5904, 4183)), 5: (2, (6914361, 290183), (228847938, 9604308), (75614, 47349))}


def left(t, n):
    """The deviations, in both parts, of the key less the rests of t - f signers, with four squared steps more for each draw."""
    f, (size, piece, noise, beta) = (n - 1) // 3, RAMP[t]
    g, h, out = f + 1, t - f, [0.0, 0.0]
    weight = lambda k: sum(b * comb(k - 1, a) * comb(g - k, size - 1 - a) for a, b in enumerate(beta) if a < k and size - 1 - a <= g - k) / 2**20
    for count, var, coef in ((g, piece, lambda a, k: 1 - a / k + a * weight(k)), (size, noise, lambda a, k: a * beta[k - 1] / 2**20)):
        for a in range(count + 1):  # members among the h signers, among the other f, and outside the set
            for c in range(count - a + 1):
                if a + c and (sets := comb(h, a) * comb(f, c) * comb(n - t, count - a - c)):
                    out = [x + sets * coef(a, a + c)**2 * (v + 4) / 4**10 for x, v in zip(out, var)]
    return [sqrt(x) for x in out]


def spread(t, n, bits=64):
    """(mean square, largest size) of c v in a polynomial over admissible c, for v normal of deviation 1, but for 2^-bits over all sets."""
    far = sqrt(2 * log(2.0**bits * 22 * comb(n, t)))  # two bounds on each of eleven polynomials
    x = np.linspace(0, 4, 4001)
    top = (49 * x + 512 * (np.exp(-x * x / 2) / sqrt(2 * pi) - x * ndtr(-x))).min()  # the mean sum of the 49 largest sizes
    norm = sqrt(49 * 256 + 44.76 * sqrt(254 * 256)) + far * sqrt(49 + 44.76 * sqrt(127))
    return norm**2 / 256, top + 7 * far


def norm_point(bits, count=1536):
    """Chernoff's bound for a sum of squares of values whose moment generating function lies under a normal one."""
    return brentq(lambda x: (count / 2) * (x - 1 - log(x)) - bits * log(2), 1, 9) * count


def spectrum_point(bits, polys=6, unit=4.0):
    """h for the sum over 128 roots of G^2, G the squared length at a root over 256, for normal values of deviation 1."""
    top = int(40000 / unit)
    total = fold(np.append(0, -np.diff(gamma.sf(np.sqrt(np.arange(top) * unit), polys))), 128, top)
    over = np.cumsum(total[::-1])[::-1]
    loss = np.cumsum(over[::-1])[::-1] * unit  # E (S - h0)+, which convex order carries over to values with a cell error
    return min(h0 * unit + loss[h0] * 2.0**bits for h0 in range(1000, top - 800))


def thresholds(t, n, bits):
    """All thresholds of one party, in units of its deviations."""
    each, (_, two, noise) = bits + log(TESTS, 2), widths(t, n)
    wide, most = (noise**2 + WIDER * HALF**2) / two**2, (HALF + 1 - noise * ndtri(2.0**-each / 3072)) / two
    return dict(part(each), norm=norm_point(each + 1), spectrum=spectrum_point(each) * wide**2 + 1, most=most)


TWIST = np.exp(-1j * np.pi * np.arange(256) / 256)
power = lambda v: (abs(np.fft.fft(v * TWIST))**2).sum(axis=0)[:128] / 256


def passes(y, e, h, without=()):
    """The audit's tests on y (5 x 256) and e (6 x 256), each over its deviation."""
    low, ok = np.minimum(abs(y), CLIP), (e**2).sum() <= h["norm"]
    for lam, one, whole in zip(TILTS, h["one"], h["all"]):
        ok = ok and np.cosh(lam * low).mean(axis=1).max() <= one and np.cosh(lam * low).mean() <= whole
    ok = ok and all(np.maximum(low - t, 0).mean(axis=1).max() <= x for t, x in zip(UNDER, h["loss"]))
    if "spikes" not in without:
        ok = ok and (abs(y) > CLIP).sum() <= h["count"] and abs(e).max() <= h["most"]
        ok = ok and all(np.maximum(abs(y) - CLIP - t, 0).sum() <= x for t, x in zip(OVER, h["excess"]))
    return bool(ok and ("spectrum" in without or (power(e)**2).sum() <= h["spectrum"]))


def second_sum(h, cheats):
    """Places and masses that lie over the cheaters' turned sum of second parts at one place, from the norm and the largest value."""
    m2, most = h["norm"] / 256, h["most"]
    ts = np.arange(0, most, 0.25)
    one = signed(*above([(t, min(sqrt(m2), m2 / (4 * max(t, 1e-9))) if t <= most / 2 else (most - t) * m2 / most**2) for t in ts] + [(most, 0.0)], 1.0))
    total = np.array([1.0])
    for _ in range(cheats):
        total = np.convolve(total, one)
    return (np.arange(len(total)) - len(total) // 2) * STEP, total


def hints_bound(u, hs, honest, two, seed=1):
    """(hints, far): the largest mean failure over squared lengths with the mean and variance that the tests allow, for errors of
    one size in all places; and a bound on an error beyond the reach of a hint."""
    from scipy.optimize import linprog
    cheats, h, rng = len(hs), max(hs, key=lambda g: g["norm"]), np.random.default_rng(seed)
    mean, var = sum(g["norm"] for g in hs), 8 * sum(sqrt(a["spectrum"] * b["spectrum"]) for a, b in combinations(hs, 2))
    x = np.linspace(0, min(cheats * mean, mean + 12 * sqrt(var)), 41)
    signs = rng.choice([-1.0, 1.0], u.shape)
    F = np.maximum.accumulate([np.mean([hints_fail(a, b * (two * sqrt(v / 1536) + SLACK2), two * sqrt(honest)) for a, b in zip(u, signs)]) for v in x])
    top, F = x, np.append(F[1:], 1.0 if x[-1] < cheats * mean else F[-1])  # each step is read at its upper end
    fit = linprog(-F, A_ub=[top, np.maximum(top - mean, 0)**2], b_ub=[mean, var], A_eq=[np.ones(len(F))], b_eq=[1])
    (place, total), s = second_sum(h, cheats), sqrt(honest)
    room = np.floor((2 * PS.gamma2 - SLACK2 - abs(u).ravel()) / two)
    values, counts = np.unique(room, return_counts=True)
    return -fit.fun, 2 * sum(c * float(total @ convex(place, e, s)) for e, c in zip(values, counts)) / len(u)


def steered(hidden, count, seed, up=0.0):
    """Public offsets of steered attempts from the centres of their cells, c t0 included, under Glaze's steering.
    up raises the squared length of t0 by this many of its deviations over keys."""
    _steer.FILTER[65] = 1001
    rng, out = np.random.default_rng(seed), []
    while len(out) < count:
        if len(out) % 16 == 0:
            ahat = rng.integers(0, _mldsa.Q, (PS.k, PS.l, 256))
            key = _steer.Key(PS, ahat, np.rint(rng.integers(-4095, 4097, PS.n2) * sqrt(1 + 0.0228 * up)).astype(np.int64), hidden, 8, 6)
        w = rng.integers(0, _mldsa.Q, PS.n2)
        pick = _steer.steer(key, rng.bytes(64), w)
        if pick:
            shift, w1, _, c = pick
            out.append(_mldsa.centred(w + _mldsa.mat_vec(ahat, shift, _mldsa.ZETAS) + _mldsa.times(c, key.t0) - 2 * PS.gamma2 * w1).astype(float))
    return np.array(out)


def hints_fail(u, error, noise):
    """The chance over normal noise that the hints do not fit, for offsets u and a fixed error."""
    x, g = u + error, PS.gamma2
    p = ndtr((x - g) / noise) + ndtr((-g - x) / noise)
    far = ndtr((x - 2 * g) / noise) + ndtr((-2 * g - x) / noise)
    return 1 - _steer.at_most(p, PS.omega) * np.prod(1 - far)


def turn(v, a):
    """Each polynomial of v times X^a."""
    return np.concatenate([v, -v], axis=1)[:, (np.arange(256) - a) % 512]


def best_lists(h, polys, cheats, honest, edge, rounds=6, step=0.125, seed=0):
    """A search by best replies for distributions of |x|, one for each polynomial and alike for all cheaters at the end,
    that pass the tests h and make the mean number of places beyond the edge large. Returns that number and the masses."""
    from scipy.optimize import linprog
    x = np.arange(0, h["clip"] + min(t + v for t, v in zip(OVER, h["excess"])) + 1e-9, step)
    n, s, rows, bound = len(x), sqrt(honest), [], []
    for lam, one, whole in zip(TILTS, h["one"], h["all"]):
        v = np.cosh(lam * np.minimum(x, h["clip"]))
        for l in range(polys):
            rows.append(np.concatenate([v * (j == l) for j in range(polys)])), bound.append(one)
        rows.append(np.tile(v, polys)), bound.append(polys * whole)
    for t, v in zip(UNDER, h["loss"]):
        for l in range(polys):
            rows.append(np.concatenate([np.maximum(np.minimum(x, h["clip"]) - t, 0) * (j == l) for j in range(polys)])), bound.append(v)
    rows.append(np.tile(256.0 * (x > h["clip"]), polys)), bound.append(h["count"])
    for t, v in zip(OVER, h["excess"]):
        rows.append(np.tile(256 * np.maximum(x - h["clip"] - t, 0), polys)), bound.append(v)
    same = [np.concatenate([np.ones(n) * (j == l) for j in range(polys)]) for l in range(polys)]
    both = lambda m: np.concatenate([m[:0:-1] / 2, m[:1], m[1:] / 2])
    rng = np.random.default_rng(seed)
    start = np.exp(-x**2 / 2) * (1 + 0.1 * rng.random((polys, n)) + 0.1 * np.arange(polys)[::-1, None] * x)
    mu = [start / start.sum(axis=1, keepdims=True) for _ in range(cheats)]
    for r in range(rounds * cheats):
        i, gain = r % cheats, []
        for l in range(polys):
            total = np.array([1.0])
            for j in range(cheats):
                if j != i:
                    total = np.convolve(total, both(mu[j][l]))
            u = (np.arange(len(total)) - len(total) // 2) * step
            gain.append([total @ (ndtr((u + a - edge) / s) + ndtr((u - a - edge) / s)) for a in x])
        fit = linprog(-256 * np.concatenate(gain), A_ub=np.array(rows), b_ub=bound, A_eq=np.array(same), b_eq=np.ones(polys), method="highs")
        mu[i] = fit.x.reshape(polys, n)
    return -fit.fun, x, mu
