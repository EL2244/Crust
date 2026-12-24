"""KeyCheck of specs/glaze.md on the values of Gamma, two estimates of its rate of failure, and whole keys."""
from itertools import combinations
from math import ceil, comb, log, sqrt

import numba
import numpy as np
from scipy import fft, optimize, stats

import _glaze_key_rows as keys

BITS, D0, CUT, WIDTH = 30, 0.016, 364, 64
COS = np.cos(np.pi * np.outer(4 * np.arange(128) + 1, np.arange(128)) / 256)  # one root of each conjugate pair
BACK = COS * np.where(np.arange(128) > 0, 2.0, 1.0)
TWIST = np.exp(1j * np.pi * np.arange(128) / 256)


def weights(row, with_u0):
    """The least-squares weights in units of 2^-30, by group size and further signers, with (0, 0) for u_0."""
    _, kinds, w = keys.fit(row.t, row.n, *keys.read(keys.ROWS[row.t, row.n]), with_u0, row.signers)
    return {k: round(x * 2 ** BITS) for k, x in zip(kinds, w)}


def left(row, beta):
    """For a piece with k holders in the set: 2^30 D times the weight that the rest leaves on it, up to its sign."""
    m, d = row.m, row.scale
    omega = lambda k: sum(b * comb(k - 1, a) * comb(m - k, g - 1 - a) for (g, a), b in beta.items() if g)
    return {k: d * omega(k) - 2 ** BITS * (d // k) for k in range(1, min(m, row.signers) + 1)}


def variance(row, with_u0=None):
    """The variance of a rest in units of rho^2, at the rounded weights."""
    if row.n == row.t:
        return 1.0
    with_u0 = keys.recentred(row.t, row.n) if with_u0 is None else with_u0
    alpha, noise = keys.read(keys.ROWS[row.t, row.n])
    beta, s, n, m, unit = weights(row, with_u0), row.signers, row.n, row.m, 2 ** BITS
    b0 = beta.get((0, 0), 0)
    out = sum(comb(s - 1, k - 1) * comb(n - s, m - k) * alpha * (x + row.scale * b0) ** 2 for k, x in left(row, beta).items()) / row.scale ** 2
    out += sum(comb(s - 1, a) * comb(n - s, g - 1 - a) * noise[g - 1] * b * b for (g, a), b in beta.items() if g)
    out += b0 * b0 * (keys.ALPHA_0 + alpha * comb(n - 1, m))
    return float(out / unit ** 2)


def deviations(row, var):
    """The deviation of a rest's coefficient on each part, with the rounding of the estimates on the scale D."""
    rounding = 1 / (12 * row.scale ** 2) if row.n > row.t else 0
    return [sqrt(var * (w / 1000) ** 2 + rounding) for w in row.widths]


def check(gamma, row):
    """For each line of 128 values of Gamma: the squares of B that (K3) and (K4) need, and the largest coefficient of
    kappa before the cut. With the cut and the lift, (K2) and the range of the small coefficients hold by design, and
    (K3) keeps the constant coefficient under b / 7."""
    scale = row.derived[1] / 2 ** 64
    target = scale * np.sqrt(np.maximum(gamma / (1 - float(row.omega2)), 2.0 ** -20))
    real = target @ COS / 128
    kappa = np.rint(real)
    kappa[:, 1:] = np.clip(kappa[:, 1:], -CUT, CUT)
    values = kappa @ BACK.T
    lift = np.ceil(np.maximum((target * (1 + 1e-9) - values).max(1), 0)) + 1
    square = (values + lift[:, None]) ** 2
    bound = lambda x: row.fmt.tau * x.mean(1) + row.fmt.spread * x.std(1)
    return bound(square) / scale ** 2, bound(gamma) + D0 ** 2, np.abs(real[:, 1:]).max(1)


class Model:
    """A rest with independent normal coefficients. Gamma at a root is a sum of two gamma variables, one for each part."""

    def __init__(self, row, var, score):
        self.row, self.score = row, score
        self.shape = np.array([row.fmt.l, row.fmt.k], float)[:, None, None]
        self.weight = np.array([256 * d * d / float(v) for d, v in zip(deviations(row, var), row.draw_variances)])[:, None, None]

    def draw(self, rng, count):
        return rng.standard_gamma(self.shape, (2, count, 128))

    def parts(self, g):
        return check((self.weight * g).sum(0), self.row)

    def move(self, rng, g, step):
        """A step z -> sqrt(1 - s^2) z + s w on the normal values behind each gamma variable. It keeps their distribution."""
        along = np.sqrt(2 * (1 - step * step) * g) + step * rng.standard_normal(g.shape)
        return along * along / 2 + step * step * rng.standard_gamma(self.shape - 0.5, g.shape)

    def walk(self, rng, g, value, level, step):
        new = self.move(rng, g, step)
        trial = self.score(self.parts(new))
        keep = trial > level
        g[:, keep], value[keep] = new[:, keep], trial[keep]
        return keep.mean()

    def ladder(self, seed, count, moves, top, floor):
        """Levels at which a tenth of the particles survive, with a step for each, up to the value top or the chance floor."""
        rng = np.random.default_rng(seed)
        g = self.draw(rng, count)
        value, out, step = self.score(self.parts(g)), [], 0.6
        while 0.1 ** (len(out) + 1) > floor:
            level = float(np.quantile(value, 0.9))
            if level > top:
                break
            pick = rng.choice(np.flatnonzero(value > level), count)
            g, value = g[:, pick], value[pick]
            for _ in range(moves):
                step = min(0.9, step * np.exp(self.walk(rng, g, value, level, step) - 0.4))
            out.append((level, step))
        return out

    def run(self, seed, count, moves, ladder, grid):
        """An unbiased estimate of the chance that the score passes each point of the grid, and of the chance that the
        second part alone passes it."""
        rng = np.random.default_rng(seed)
        g = self.draw(rng, count)
        value, mass = self.score(self.parts(g)), 1.0
        stage = np.searchsorted([x for x, _ in ladder], grid, side="right")
        tail = lambda v, at: (v[:, None] > grid[at]).mean(0)
        out, second = np.zeros(len(grid)), np.zeros(len(grid))
        out[stage == 0], second[stage == 0] = tail(value, stage == 0), tail(self.parts(g)[1], stage == 0)
        for j, (level, step) in enumerate(ladder, start=1):
            alive = np.flatnonzero(value > level)
            if not len(alive):
                break
            mass *= len(alive) / count
            pick = rng.choice(alive, count)
            g, value = g[:, pick], value[pick]
            at = stage == j
            for k in range(moves):
                self.walk(rng, g, value, level, step)
                if at.any() and k >= moves // 2:
                    out[at] += mass * tail(value, at) / (moves - moves // 2)
            if at.any():
                second[at] = mass * tail(self.parts(g)[1], at)
        return out, second


def both(parts):
    return np.maximum(parts[0], parts[1])


def weighed(row, var, count=100000, seed=1, step=1 / 2048, cap=3.2, events=None):
    """The chance that a rest fails at the row's B, or of each line of events(Gamma) near this edge, and its standard error, by importance sampling with exact weights.
    The values of Gamma over their mean lie on a fine grid. They are drawn from a mixture: the density times
    exp(a x + b x^2) with (a, b) fitted by cross-entropy, two milder tilts, and these with one value from a heavy tail."""
    w = Model(row, var, both).weight.ravel()
    mean = row.fmt.l * w[0] + row.fmt.k * w[1]
    x = (np.arange(round(14 / step)) + 0.5) * step
    density = np.convolve(stats.gamma.pdf(x - step / 2, row.fmt.l, scale=w[0] / mean), stats.gamma.pdf(x, row.fmt.k, scale=w[1] / mean))[:len(x)]
    base = np.log(np.maximum(density / density.sum(), 1e-300))
    tilt = lambda a, b: np.where(x < cap, a * x + b * x * x, a * cap + b * cap * cap + min(a + 2 * b * cap, 0.8 * mean / w.max()) * (x - cap))
    rng = np.random.default_rng(seed)

    def table(shift):
        """The distribution function of a proposal, and the logarithm of its masses over the true ones."""
        mass = np.exp(base + shift - (base + shift).max())
        cdf = np.cumsum(mass / mass.sum())
        cdf[-1] = 2.0
        return cdf, shift - (base + shift).max() - log(mass.sum())

    draw = lambda t, shape: np.searchsorted(t[0], rng.random(shape), side="right")
    score = lambda i: both(check((i + rng.random(i.shape)) * step * mean, row)) / row.big_b ** 2
    a = b = 0.0
    for turn in range(40):
        t = table(tilt(a, b))
        i = draw(t, (10000, 128))
        value = score(i)
        level = min(np.quantile(value, 0.9), 1.0)
        top = i[value >= level]
        weight = -t[1][top].sum(1)
        weight = np.exp(weight - weight.max())
        first, second = (weight @ (np.minimum(x[top], cap) ** j).mean(1) / weight.sum() for j in (1, 2))
        cost = lambda p: -table(tilt(*p))[1][0] + tilt(*p)[0] - p[0] * first - p[1] * second
        best = optimize.minimize(cost, [a, b], method="Nelder-Mead", options=dict(xatol=1e-5, fatol=1e-10)).x
        a, b = 0.7 * best[0] + 0.3 * a, 0.7 * best[1] + 0.3 * b
        if level == 1.0 and turn > 12:
            break
    tilts = [table(tilt(f * a, f * b)) for f in (1, 0.8, 0.6)]
    heavy = table(np.where((x > 1.5) & (x < 9), -0.35 * x, -60.0) - base)
    shares, total, squares = np.array([0.5, 0.1, 0.1, 0.15, 0.15]), 0.0, 0.0
    for _ in range(count // 20000):
        kind, i = rng.choice(5, 20000, p=shares), np.empty((20000, 128), np.int64)
        for k, j in enumerate((0, 1, 2, 1, 2)):
            mine = np.flatnonzero(kind == k)
            i[mine] = draw(tilts[j], (len(mine), 128))
            if k > 2:
                i[mine, rng.integers(0, 128, len(mine))] = draw(heavy, len(mine))
        ratio = [t[1][i].sum(1) for t in tilts]
        ratio += [ratio[j] + np.log(np.exp(heavy[1][i] - tilts[j][1][i]).mean(1)) for j in (1, 2)]
        weight = np.exp(-np.logaddexp.reduce(np.log(shares)[:, None] + np.array(ratio)))
        weight = weight * (events((i + rng.random(i.shape)) * step * mean) if events else score(i) > 1)
        total, squares = total + weight.sum(-1), squares + (weight * weight).sum(-1)
    return total / count, np.sqrt(np.maximum(squares / count - (total / count) ** 2, 0) / count)


def subsets(n, top):
    """The subsets of at most top among n elements as masks, by size; for each element the pairs of places of a set with
    and without it, by size; and how many pairs have a set of at most j elements."""
    masks = [sum(1 << x for x in c) for j in range(top + 1) for c in combinations(range(n), j)]
    place = {x: k for k, x in enumerate(masks)}
    pairs = np.array([[(k, place[x ^ 1 << e]) for k, x in enumerate(masks) if x >> e & 1] for e in range(n)], np.int32).reshape(n, -1, 2)
    start = np.cumsum([0] + [comb(n, j) for j in range(top + 1)])
    count = np.cumsum([0] + [comb(n - 1, j - 1) for j in range(1, top + 1)])
    return np.array(masks, np.int64), pairs, start, count


@numba.njit(inline="always")
def add(to, source):
    for c in range(WIDTH):
        to[c] += source[c]


@numba.njit
def all_rests(values, rows, pairs, start, count, diff, out_size, shift):
    """values[rows[k]] is the vector of the set at place k: a noise below the top size, a piece at the top size. Sums over
    supersets, size by size, then one sum over subsets give the scaled rest for each complement of out_size elements."""
    top, first = len(start) - 2, start[out_size]
    rest = np.empty((start[out_size + 1] - first, values.shape[1]), np.int64)
    x = np.empty((start[top + 1], WIDTH), np.uint64)
    y = np.empty((start[out_size + 1], WIDTH), np.uint64)
    for c0 in range(0, values.shape[1], WIDTH):
        y[:] = 0
        for j in range(top + 1):
            x[:start[j]] = 0
            for k in range(start[j], start[j + 1]):
                for c in range(WIDTH):
                    x[k, c] = np.uint64(np.int64(values[rows[k], c0 + c]))
            for e in range(pairs.shape[0]):
                for p in range(count[j]):
                    add(x[pairs[e, p, 1]], x[pairs[e, p, 0]])
            for size in range(min(j, out_size) + 1):
                for k in range(start[size], start[size + 1]):
                    for c in range(WIDTH):
                        y[k, c] += diff[j, size] * x[k, c]
        for e in range(pairs.shape[0]):
            for p in range(count[out_size]):
                add(y[pairs[e, p, 0]], y[pairs[e, p, 1]])
        for k in range(rest.shape[0]):
            for c in range(WIDTH):
                rest[k, c0 + c] = -(np.int64(y[first + k, c] + shift[c0 + c]) >> BITS)
    return rest


def differences(row, beta):
    """diff[j, b]: the finite differences at 0 of the weight of a set of j other parties, as a function of how many of
    them lie outside the signer set, modulo 2^64."""
    m, on_piece = row.m, left(row, beta)
    out = np.zeros((m, m), np.uint64)
    for j in range(m):
        h = [on_piece.get(m - x, 0) if j == m - 1 else row.scale * beta.get((j + 1, j - x), 0) for x in range(j + 1)]
        for b in range(j + 1):
            out[j, b] = sum((-1) ** (b - x) * comb(b, x) * h[x] for x in range(b + 1)) % 2 ** 64
    return out


@numba.njit
def invert(u, cdf, guide, reach):
    out = np.empty(u.shape, np.int16)
    for i in range(u.shape[0]):
        for j in range(u.shape[1]):
            k = guide[int(u[i, j] * len(guide))]
            while cdf[k] <= u[i, j]:
                k += 1
            out[i, j] = k - reach
    return out


def gaussian(rng, var, count):
    """Discrete Gaussians on the integers, by inversion of 53 bits."""
    reach = ceil(9 * sqrt(var))
    mass = np.exp(-np.arange(-reach, reach + 1) ** 2 / (2 * var))
    cdf = np.cumsum(mass / mass.sum())
    cdf[-1] = 2.0
    return invert(rng.random((count, 256)), cdf, np.searchsorted(cdf, np.arange(4096) / 4096, side="right"), reach)


class Key:
    """A whole key: integer pieces and noises for all sets, u_0, and the rests of all parties in all sets of one size."""

    def __init__(self, row, with_u0):
        self.row, self.with_u0, n, m = row, with_u0, row.n, row.m
        self.beta = weights(row, with_u0)
        self.diff = differences(row, self.beta)
        self.masks, self.pairs, self.start, self.count = subsets(n - 1, m - 1)
        self.sets = [sum(1 << x for x in c) for j in range(1, m + 1) for c in combinations(range(n), j)]
        place = {x: k for k, x in enumerate(self.sets)}
        self.rows = [np.array([place[x & (1 << i) - 1 | 1 << i | x >> i << i + 1] for x in self.masks.tolist()], np.int32) for i in range(n)]

    def polynomial(self, rng, width):
        """One polynomial of each noise and piece, in the order of the sets, and of u_0."""
        n, m, rho2 = self.row.n, self.row.m, (width / 1000) ** 2
        alpha, noise = keys.read(keys.ROWS[self.row.t, n])
        values = np.vstack([gaussian(rng, float(v) * rho2, comb(n, g)) for g, v in enumerate(noise + [alpha], start=1)])
        u0 = values[-comb(n, m):].sum(0, dtype=np.int64) + gaussian(rng, float(keys.ALPHA_0) * rho2, 1)[0]
        return values, u0

    def rests(self, i, values, u0):
        shift = (self.row.scale * self.beta.get((0, 0), 0) * u0 + 2 ** (BITS - 1)).astype(np.uint64)
        return all_rests(values, self.rows[i], self.pairs, self.start, self.count, self.diff, self.row.n - self.row.signers, shift)

    def direct(self, i, signers, values, u0):
        """The scaled rest as the crate forms it: the share less the rounded sum of whole estimates."""
        m, d, first = self.row.m, self.row.scale, len(self.sets) - comb(self.row.n, self.row.m)
        big = values.astype(object)
        share = sum(d // (u & signers).bit_count() * big[k] for k, u in enumerate(self.sets) if k >= first and u >> i & 1)
        total = self.beta.get((0, 0), 0) * u0.astype(object)
        for k, g in enumerate(self.sets[:first]):
            if g >> i & 1:
                estimate = big[k] + sum(big[j] for j, u in enumerate(self.sets) if j >= first and u & g == g)
                total = total + self.beta[g.bit_count(), (g & signers).bit_count() - 1] * estimate
        return share - ((d * total + 2 ** (BITS - 1)) >> BITS)

    def gammas(self, seed):
        """The values of Gamma for every rest of one key, and the mean square of a rest's coefficient over rho^2."""
        row, rng = self.row, np.random.default_rng(seed)
        each = comb(row.n - 1, row.signers - 1)
        out, square = np.zeros((row.n * each, 128)), 0.0
        for j in range(row.fmt.l + row.fmt.k):
            part = int(j >= row.fmt.l)
            values, u0 = self.polynomial(rng, row.widths[part])
            for i in range(row.n):
                x = self.rests(i, values, u0) / row.scale
                z = fft.ifft((x[:, :128] + 1j * x[:, 128:]) * TWIST, norm="forward", overwrite_x=True)
                out[i * each:(i + 1) * each] += (z.real ** 2 + z.imag ** 2) / float(row.draw_variances[part])
                square += (x * x).mean() / (row.widths[part] / 1000) ** 2
        return out, square / (row.n * (row.fmt.l + row.fmt.k))
