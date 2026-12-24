"""The check of a key of the pooled pick (Design, specs/glaze-pooled-pick.md, section 3) on a rest with normal coefficients, for pooled_pick_keys.py.

Values are in units of mbar. At a root the target is the larger of the floor and X, a sum of three gamma variables, and the 128 roots are independent.
The sum and the top are computed on a grid, the deviation after the fill by importance sampling and by multilevel splitting, and the sizes of kappa by Chernoff's bound."""
from math import ceil, log, sqrt

import numba
import numpy as np
from scipy import optimize, stats
from scipy.special import logsumexp

import _glaze_key_check as kc
from _block_keys_model import Line, gr, variances

STEP, REACH = 1 / 1000, 14


class Design:
    def __init__(s, fmt, widths, t, n, dev1, dev2, var, v=None, phi=None, floor=0.031):
        """v: the variance of a score, so that mbar is v / (T tau) in whole steps of 2^-27; or phi: mbar over the mean of X."""
        s.row = gr.Row(fmt, widths, t, n, t, dev1, dev2, 0, 0, 0, 11)
        s.reserve = ceil(1e4 * s.row.omega2)
        s.vv, shape = variances(Line(s.row, 45000))
        dev = kc.deviations(s.row, var)
        w = np.array([256 * dev[min(j, 1)] ** 2 / float(x) for j, x in enumerate(s.vv)]) / (1 - s.reserve / 1e4)
        s.shape, s.raw = np.array(shape, float), w
        s.steps = int(v * 2 ** 27 / (t * fmt.tau) + 1e-9) if v else round(phi * (w @ s.shape) * 2 ** 27)
        s.w = w * 2 ** 27 / s.steps
        s.phi, s.v = 1 / (s.w @ s.shape), t * fmt.tau * s.steps / 2 ** 27
        s.goal, s.floor = 1 - 82 / s.steps, max(25600 * 8 / s.reserve / s.steps, floor)
        x = (np.arange(round(REACH / STEP)) + 0.5) * STEP
        cell = lambda a, w: np.diff(stats.gamma.cdf(np.arange(len(x) + 1) * STEP, a, scale=w)) if a * w < 0.2 else stats.gamma.pdf(x, a, scale=w) * STEP
        p = cell(s.shape[0], s.w[0])
        for a, w in zip(s.shape[1:], s.w[1:]):
            p = np.convolve(p, cell(a, w))[:len(x)]
        s.x, s.p = x + STEP, p / p.sum()      # three cells add their centres

    def mean_fails(s, floor=None):
        """The chance that the targets sum to over the goal: a tilt to the goal, and then a convolution by FFT."""
        y = np.maximum(s.x, s.floor if floor is None else floor)
        tilt = lambda a: s.p * np.exp(a * (y - 1))
        if s.p @ y >= s.goal:
            return 1.0
        a = optimize.brentq(lambda a: tilt(a) @ y / tilt(a).sum() - s.goal, 0, 0.95 / s.w.max())
        q = np.bincount(np.rint(y / STEP * 2).astype(int), tilt(a))      # half steps
        z, n = q.sum(), 1 << 20
        f = np.fft.irfft(np.fft.rfft(q / z, n) ** 128, n)
        k = np.arange(n) * STEP / 2
        on = (k > 128 * s.goal) & (k < 128 * s.goal + 40)
        return float(np.maximum(f[on], 0) @ np.exp(128 * log(z) - a * (k[on] - 128)))

    def top_fails(s, top):
        return float(128 * s.p[s.x + 163 / s.steps > top].sum())      # a value is its target plus 82 steps, within 81

    def sizes_fail(s):
        """|kappa|_1 <= kappa_0 + sqrt(254) d for the deviation d of kappa over the roots, and fill and lift only lower d. Returns log2 of Chernoff's bound on d passing its bar."""
        bar = optimize.brentq(lambda d: sqrt(1 - d * d) + sqrt(254) * d - 4.999, 0, 0.5) - 8 / s.steps / sqrt(s.floor)
        f = lambda z: 128 * (np.log(s.p @ np.exp(z[1] * (np.sqrt(s.x) - z[0]) ** 2)) - z[1] * bar * bar)
        return min(optimize.minimize_scalar(lambda c: f((c, e)), bounds=(0.7, 1.2), method="bounded").fun for e in np.linspace(0.5, 0.9 / s.w.max(), 40)) / log(2)

    def spread(s, grid, depth, seed, count=2000, moves=4, top=5.4):
        """The chance, given that sum and top pass, that the deviation after the fill is over each point of the grid, down to about 10^-depth."""
        return split(s.shape, s.w, s.goal, s.floor, top - 163 / s.steps, np.array(grid, float), depth, seed, count, moves)

    def weighed(s, bar, seed, count=40000, top=5.4):
        """The chance that sum and top pass and the deviation is over bar, with its standard error, by importance sampling with exact weights.
        The proposals tilt each root by exp(a y + b y^2) for y = max(x, level), fitted to the goal and to bar or to a lower deviation at five levels, and the same with one root uniform over 1.5."""
        on = s.x < top - 163 / s.steps
        x, base, rng, tilts = s.x[on], np.log(s.p[on]), np.random.default_rng(seed), []
        for level in (0.2, 0.5, 0.7, 0.85, 0.95):
            y = np.maximum(x, max(level, s.floor)) - s.goal
            for b in (bar, 0.85 * bar, 0.65 * bar):
                z = optimize.minimize(lambda z: logsumexp(base + z[0] * y + z[1] * (y * y - b * b)), [0, 1], method="Nelder-Mead", options=dict(xatol=1e-6, fatol=1e-12)).x
                tilts.append(z[0] * y + z[1] * y * y - logsumexp(base + z[0] * y + z[1] * y * y))
        first = np.searchsorted(x, 1.5)
        heavy, out = np.where(x >= x[first], -log(len(x) - first), -np.inf) - base, []
        for t in tilts:
            cdf = np.cumsum(np.exp(base + t))
            for one in (0, 1):
                i = np.minimum(np.searchsorted(cdf, rng.random((count, 128)) * cdf[-1]), len(x) - 1)
                if one:
                    i[np.arange(count), rng.integers(0, 128, count)] = rng.integers(first, len(x), count)
                hit = scores(x[i] + STEP * (rng.random(i.shape) - 0.5), s.goal, s.floor) > bar
                w, j = np.zeros(count), i[hit]
                w[hit] = np.exp(log(2 * len(tilts)) - logsumexp([u[j].sum(1) + np.log1p(np.exp(heavy[j] - u[j]).mean(1)) for u in tilts], axis=0))
                out.append(w)
        out = np.array(out)
        return out.mean(), sqrt(out.var(1).sum() / count) / len(out)


@numba.njit(cache=False)
def scores(x, goal, floor):
    return np.array([score(y, goal, floor, 99.0) for y in x])


@numba.njit(cache=False)
def score(x, goal, floor, top):
    """The deviation of max(x, level) at the level that meets the goal, or -1 if the sum or the top fails."""
    total = 0.0
    for j in range(128):
        total += max(x[j], floor)
    if total > 128 * goal or x.max() > top:
        return -1.0
    level = goal      # Newton's method from above on a convex function with linear pieces
    while True:
        under, over = 0, 0.0
        for j in range(128):
            if x[j] <= level:
                under += 1
            else:
                over += x[j]
        new = (128 * goal - over) / max(under, 1)
        if under == 0 or new >= level - 1e-14:
            break
        level = new
    level = max(level, floor)
    q = 0.0
    for j in range(128):
        q += (max(x[j], level) - goal) ** 2
    return sqrt(q / 128)


@numba.njit(cache=False)
def split(shape, w, goal, floor, top, grid, depth, seed, count, moves):
    np.random.seed(seed)
    g, x, val = np.empty((count, 3, 128)), np.empty((count, 128)), np.empty(count)
    for i in range(count):
        val[i] = -1.0
        while val[i] < 0:
            for a in range(3):
                for j in range(128):
                    g[i, a, j] = np.random.gamma(shape[a], 1.0)
            x[i] = w[0] * g[i, 0] + w[1] * g[i, 1] + w[2] * g[i, 2]
            val[i] = score(x[i], goal, floor, top)
    out, done, mass, step, keep = np.zeros(len(grid)), np.zeros(len(grid), np.bool_), 1.0, 0.5, count // 5
    h, y = np.empty((3, 128)), np.empty(128)
    while mass > 10.0 ** -depth:
        level = np.sort(val)[count - keep - 1]
        for k in range(len(grid)):
            if not done[k] and grid[k] <= level:
                out[k], done[k] = mass * np.mean(val > grid[k]), True
        if done.all():
            break
        alive = np.flatnonzero(val > level)
        mass *= len(alive) / count
        for i in range(count):
            if val[i] <= level:
                k = alive[np.random.randint(len(alive))]
                g[i], x[i], val[i] = g[k], x[k], val[k]
        took = 0
        for i in range(count):
            for m in range(moves * 9):
                whole = m % 9 == 0      # one move of all roots, then eight of one uniform root, by turns a fresh draw and a short step
                j0, b = np.random.randint(128), step if whole else (1.0 if m % 2 else 0.35)
                h[:] = g[i]
                for j in range(128) if whole else range(j0, j0 + 1):
                    for a in range(3):
                        z = sqrt(2 * (1 - b * b) * h[a, j]) + b * np.random.standard_normal()
                        h[a, j] = z * z / 2 + b * b * np.random.gamma(shape[a] - 0.5, 1.0)
                y[:] = w[0] * h[0] + w[1] * h[1] + w[2] * h[2]
                t = score(y, goal, floor, top)
                if t > level:
                    g[i], x[i], val[i] = h, y, t
                    took += whole
        step = min(0.9, step * np.exp(took / (count * moves) - 0.4))
    for k in range(len(grid)):
        if not done[k]:
            out[k] = mass * np.mean(val > grid[k])
    return out
