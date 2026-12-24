"""The rate at which fresh keys pass the key check of proofs/pingo-keys.md, on every row.

Run: python3 shared_keys_check.py   (about ten minutes on two cores)

1. A key is drawn whole: integer pieces and noises at the row's variances (rounded normals stand for Sample), every rest of
   every party in every set that can be active, and kappa by the rule. On a ramp the rests come from sums over subsets, and
   at 17 of 25 one party checks all its rests. Controls: these sums against direct sums, and the same keys at 0.95 B.
2. On a ramp a rest has independent normal coefficients, so its energy at the 128 pairs of roots has independent values
   G5 + b G6, for gamma variables of shapes 5 and 6. Importance sampling within 12 deviations and a Chernoff bound beyond
   give the chance that one rest fails, and a union bound covers all rests. The rule for kappa is taken to add 0.2%, which
   part 1 tests. Control: the share of the rests of part 1 that pass a lower level, against this model and one 1% wider.
"""
from math import factorial, sqrt
from multiprocessing import Pool

import numba
from scipy import optimize, stats

from _shared_keys import *

KEYS = (1000, 500, 500, 300, 200, 200, 60, 100, 10, 1, 1000, 1000, 1000, 1000, 300, 100)


def levels(n, m):
    """The subsets of n points by size up to m, as masks, and for each the places of its subsets with one point fewer."""
    place, masks, below = np.zeros(1 << n, np.int32), [np.array([0])], [None]
    for a in range(1, m + 1):
        rows = 1 << np.array(list(combinations(range(n), a)), np.int64)
        masks.append(rows.sum(axis=1))
        below.append(place[masks[a][:, None] ^ rows])
        place[masks[a]] = np.arange(len(rows))
    return masks, below


@numba.njit
def move(high, low, below, up):
    for r in range(len(high)):
        for c in below[r]:
            for k in range(high.shape[1]):
                if up:
                    high[r, k] += low[c, k]
                else:
                    low[c, k] += high[r, k]


def terms(x, weight, below, m):
    """Terms on the subsets B whose sums along all chains up to a set D of size m give the sum over J of weight(|J & D|) x_J."""
    top, out = len(weight) - 1, [x]
    for a in range(top, 0, -1):
        out.insert(0, np.zeros((len(below[a - 1]) if a > 1 else 1, x.shape[1]), x.dtype))
        move(out[1], out[0], below[a], False)
    for a, y in enumerate(out):
        y *= np.float32(sum((-1)**(a - j) * comb(a, j) * weight[j] for j in range(a + 1)) / factorial(m - a) / factorial(top - a))
    return out


def ramp(row, rng, parties, tables, direct):
    """The energies of all rests of these parties, for one fresh key."""
    n, active, (masks, below) = row[2], row[4], tables
    g, (s, v, z, beta), keep, (var, omega, _) = n - active + 1, RAMP[n, active], left(n, active), widths(row)
    weight = [keep.get(g - j, 0) for j in range(g)], [-Fraction(beta[s - 1 - j], 2**20) for j in range(s)]
    own, count, gamma = {}, {}, np.zeros((parties, len(masks[g - 1]), 128), np.float32)
    for size in (g, s):  # the places, among all sets of this size, of those that hold party i
        full = [masks[size - 1] & (1 << i) - 1 | masks[size - 1] >> i << i + 1 | 1 << i for i in range(parties)]
        every = np.unique(np.concatenate(full))
        own[size], count[size] = [np.searchsorted(every, x) for x in full], len(every)
    for poly in range(11):
        part = int(poly >= 5)
        draw = lambda rows, w: fft(np.rint(rng.standard_normal((rows, 256), np.float32) * np.float32(w**0.5)))[:, :128].copy().view(np.float32)
        pieces, noises = (np.concatenate([draw(min(50000, count[size] - at), w) for at in range(0, count[size], 50000)]) for size, w in ((g, steps(v)[part]), (s, steps(z)[part])))
        for i in range(parties):
            for at in range(0, 256, 32):
                p, e = pieces[own[g][i], at:at + 32], noises[own[s][i], at:at + 32]
                if direct and i == at == 0:
                    meet = lambda size: np.bitwise_count(masks[size - 1] & masks[g - 1][-1])
                    plain = np.array(weight[0], float)[meet(g)] @ p + np.array(weight[1], float)[meet(s)] @ e
                sums = terms(p, weight[0], below, g - 1)
                for a, y in enumerate(terms(e, weight[1], below, g - 1)):
                    sums[a] += y
                for a in range(1, g):
                    move(sums[a], sums[a - 1], below[a], True)
                assert not (direct and i == at == 0) or abs(plain - sums[-1][-1]).max() < 1e-3 * abs(plain).max()
                gamma[i, :, at // 2:at // 2 + 16] += (sums[-1][:, ::2]**2 + sums[-1][:, 1::2]**2) / np.float32(2**20 * var[part] * (1 - omega))
    return gamma.reshape(-1, 128)


@numba.njit
def on_cover(lack, values, share, groups):
    out = np.zeros((*groups.shape, 2816), np.float32)
    for a in range(len(groups)):
        mask = (1 << groups[a]).sum()
        for k in range(2816):
            for j in range(lack.shape[1]):
                x = values[k, j] * share[mask & ~lack[k, j]]
                for r in range(groups.shape[1]):
                    out[a, r, k] += x * (1 - (lack[k, j] >> groups[a, r] & 1))
    return out


def keys(k):
    """For fresh keys of row k: the largest statistic, what the rule for kappa adds to it, and the share of rests over a low level."""
    row, rng, out = ROWS[k], np.random.default_rng(k), []
    kind, _, n, f, active, *_ = row
    if kind == "ramp":
        tables = levels(n - 1, n - active)
        fresh = lambda first: ramp(row, rng, n if n < 25 else 1, tables, first)
    elif kind == "cover":
        lack, groups = covering(n, active), np.array(list(combinations(range(n), active)))
        share = 1 / np.maximum(np.bitwise_count(np.arange(1 << n)), 1).astype(np.float32)
        fresh = lambda first: energy(on_cover(lack, rng.integers(-4, 5, lack.shape), share, groups).reshape(-1, 11, 256), row)
    else:
        blocks, sets = workers(n, f) if kind == "family" else [[set(x) for x in combinations(range(n), j)] for j in (f, f + 1)]
        w = np.array([[0 if i in b else 1 / len(a - b) for b in blocks] for a in sets for i in a])
        fresh = lambda first: energy((w @ rng.integers(-4, 5, (len(blocks), 2816))).reshape(-1, 11, 256).astype(np.float32), row)
    for j in range(KEYS[k]):
        gamma = fresh(j == 0)
        plain = statistic(gamma) * (SCALE / widths(row)[2])**2
        top = statistic(kappa(gamma[plain >= 0.99 * plain.max()].astype(float))[1]**2).max() / widths(row)[2]**2
        out.append((top, top / plain.max(), (plain > 0.9).mean()))
    return np.array(out)


class Tail:
    """The chance that 49 mean(s) + 44.76 sd(s) passes q, for 128 values s = G5 + b G6."""

    def __init__(self, b, step=0.005):
        x = (np.arange(int(150 / step)) + 0.5) * step
        f = np.convolve(stats.gamma.pdf(x, 5), stats.gamma.pdf(x, 6, scale=b))[:len(x)]
        self.step, self.mean, self.dev, self.f = step, 5 + 6 * b, sqrt(5 + 6 * b * b), f / f.sum()
        self.u = (x + step / 2 - self.mean) / self.dev
        self.x, self.log = (x + step / 2)[self.u < 12], np.log(np.maximum(self.f, 1e-320))[self.u < 12]

    def tilt(self, t1, t2):
        lift = t1 * self.u[:len(self.x)] + t2 * self.u[:len(self.x)]**2
        p = np.exp(self.log + lift)
        z, p = p.sum(), p / p.sum()
        return p, lift, log(z), 49 * (p @ self.x) + FILTER * sqrt((p @ self.x**2 - (p @ self.x)**2) * 127 / 128)

    def within(self, q):
        aims = [self.tilt(optimize.brentq(lambda t: self.tilt(t, t2)[3] - q, -1, 1.5), t2) for t2 in np.linspace(0, 0.12, 13) if self.tilt(-1, t2)[3] < q < self.tilt(1.5, t2)[3]]
        p, lift, z, _ = min(aims, key=lambda a: a[0] @ a[1] - a[2])
        rng = np.random.default_rng(0)
        k = np.searchsorted(np.cumsum(p), rng.random((40000, 128)) * (1 - 1e-12))
        s = self.x[k] + (rng.random(k.shape) - 0.5) * self.step
        return np.exp(128 * z - lift[k].sum(axis=1))[statistic(s) > q].sum() / len(k)

    def beyond(self, q):
        """Some value lies past 12 deviations. The deviation is at most (mean((s - c)^2) + d^2) / 2d for all c and d > 0."""
        total, outer = self.f[self.u >= 24].sum(), self.f[self.u >= 12].sum()
        for low in np.arange(12, 24, 0.5):
            def bound(y):
                c, d, t = self.mean * (1 + y[0]), self.dev * np.exp(y[1]), np.exp(y[2]) / 100
                phi = lambda s: 49 * s + FILTER / 2 * ((s - c)**2 + d * d) / d
                w = self.log + t * phi(self.x)
                return 127 * (w.max() + log(np.exp(w - w.max()).sum())) - t * (128 * q - phi(self.mean + (low + 0.5) * self.dev))
            best = optimize.minimize(bound, [0.05, 0.5, -1.0], method="Nelder-Mead", options=dict(xatol=1e-2, fatol=1e-1)).fun
            total += self.f[(self.u >= low) & (self.u < low + 0.5)].sum() * (min(1.0, np.exp(best)) + 127 * outer)
        return 128 * total


def model(k):
    """The union bound, and the share of rests over the low level in the model and in one that is 1% wider."""
    row = ROWS[k]
    (v1, v2), omega, bound = widths(row)
    r1, r2 = (float(x) / 2**20 for x in rest_variance(row[2], row[4]))
    tail, q = Tail(r2 / v2 * v1 / r1), (bound / SCALE)**2 * v1 * (1 - omega) / (256 * r1)
    return row[2] * comb(row[2] - 1, row[4] - 1) * (tail.within(q / 1.002) + tail.beyond(q / 1.002)), tail.within(0.9 * q), tail.within(0.9 * q / 1.01)


if __name__ == "__main__":
    order = sorted(range(len(ROWS)), key=lambda k: -ROWS[k][2])
    with Pool(2) as pool:
        found, bounds = dict(zip(order, pool.map(keys, order, 1))), pool.map(model, range(10), 1)
    print("row | variances | omega^2 | B | keys that pass; at 0.95 B | the rule adds | union bound | share of rests over 0.9 B^2: seen, model, wider model")
    for k, row in enumerate(ROWS):
        (top, adds, share), (v, omega, _) = found[k].T, widths(row)
        print(f"{name(row)} | {v[0]:,}; {v[1]:,} | {omega:.4f} | {row[7] / 1e4} | {(top <= 1).sum()} of {len(top)}; {(top <= 0.95**2).sum()} | {100 * (adds.max() - 1):.2f}%"
              + (f" | {bounds[k][0]:.4f} | {share.mean():.3f}, {bounds[k][1]:.3f}, {bounds[k][2]:.3f}" if k < 10 else ""))
        assert (top <= 1).mean() >= 0.97 and adds.max() < 1.002 and (len(top) == 1 or (top <= 0.95**2).mean() < 0.2)
        assert k >= 10 or bounds[k][0] < 0.006 and (len(top) < 200 or abs(share.mean() / bounds[k][1] - 1) < 0.06 < 0.2 < bounds[k][2] / share.mean() - 1)
    print("controls seen: at 0.95 B under a fifth of the keys pass, and the wider model misses the rests that were drawn")
