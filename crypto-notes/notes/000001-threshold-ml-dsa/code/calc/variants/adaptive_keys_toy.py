"""The sampler by increments of proofs/pingo-adaptive-keys.md against the true conditional law, on one coefficient.

Run: python3 adaptive_keys_toy.py   (about two minutes)

Four parties, six pieces (one for each pair of holders), one estimate for each party and two falls. The true masses of the
hidden sum and of the pieces that two falls show come from a sum over all pieces within six deviations, which must meet
the normal integral. The masses of the sampler, which draws one noisy copy of the summed increments before it knows who falls,
come from a sum over a fine grid of this value. The script prints the largest ratio of true to sampled mass over all orders of
falls, each on 60 drawn histories and 20 of mass near 1e-12. It then plays an adversary that picks its victims from the sum and
from the sum that the first fall shows, and compares nine moments of the total and of the sums of the two falls, with no single piece. True histories are drawn among pieces up to 7 in size.
Controls: a soft width tau (chi in the text) near zero, pieces of unequal width, increments that are left out, a total that stops at pieces of
size 7, and sums that ignore the copy.
"""
import sys
from itertools import combinations, permutations

import numpy as np

N, L, ROUND = 4, 7, 1.0
HELD = list(combinations(range(N), 2))
P = np.array([[j in b for b in HELD] for j in range(N)], float)
phi = lambda x, var: np.exp(-x * x / (2 * var)) / np.sqrt(2 * np.pi * var)
GRID, rng, GAPS = np.arange(-L, L + 1), np.random.default_rng(5), []


def weigh(v, w, y, ranges):
    x = np.meshgrid(*ranges, indexing="ij", sparse=True)
    return np.exp(-sum(a * a / (2 * b) for a, b in zip(x, v)) - sum((y[j] - sum(x[k] for k in range(6) if P[j, k]))**2 for j in range(N)) / (2 * w))


def truth(v, w, y):
    """The masses of all six pieces given the estimates y, among pieces up to L in size."""
    m = weigh(v, w, y, [GRID] * 6)
    return m / m.sum()


def inside(v, w, y):
    """The share of the total weight that lies on pieces up to L in size."""
    far, (_, mean, cov) = [np.arange(-r, r + 1) for r in (6 * v**0.5).astype(int)], normal(v, w, y, {})
    whole, cut = sum(weigh(v, w, y, [[a], [b]] + far[2:]).sum() for a in far[0] for b in far[1]), weigh(v, w, y, [GRID] * 6).sum()
    integral = (2 * np.pi)**3 * np.linalg.det(cov)**0.5 * np.exp(mean @ np.linalg.solve(cov, mean) / 2 - y @ y / (2 * w))
    GAPS.append((abs(whole / integral - 1), 1 - cut / integral))
    return cut / whole


def normal(v, w, y, known):
    """Mean and covariance of the pieces that are not known, in the continuous model."""
    hid = [k for k in range(6) if k not in known]
    cov = np.linalg.inv(np.diag(1 / v[hid]) + P[:, hid].T @ P[:, hid] / w)
    return hid, cov @ P[:, hid].T @ (y - sum(P[:, k] * x for k, x in known.items())) / w, cov


def step(v, w, y, known, new, values):
    """For a fall that shows the pieces new: the increment, its variance, weight and centre, and the mass of the values given their sum."""
    hid, mean, cov = normal(v, w, y, known)
    at = [hid.index(k) for k in new]
    one, tot = np.isin(np.arange(len(hid)), at) * 1.0, np.ones(len(hid))
    ell = one @ cov @ tot / (one @ cov @ one)
    mass, rows, seen = 1.0, [one], [sum(values)]
    for a, x in list(zip(at, values))[:-1]:
        R = np.array(rows)
        gain = cov[a] @ R.T @ np.linalg.inv(R @ cov @ R.T)
        c, var = mean[a] + gain @ (np.array(seen) - R @ mean), cov[a, a] - gain @ R @ cov[a]
        mass *= phi(x - c, var) / phi(np.arange(-60, 61) - c, var).sum()
        rows.append(np.eye(len(hid))[a]), seen.append(x)
    return ell, one @ mean, ell * ell * (one @ cov @ one), mass


def sampled(v, w, y, order, pieces, total, tau, drawn):
    """The mass that the sampler gives to the sum and to the pieces shown; drawn holds the variances fixed ahead."""
    D, u, known, moved = np.arange(-40, 40, min(0.05, tau**0.5 / 4)), list(drawn[:2]), {}, 0
    weight = phi(D, sum(u) + tau) * (D[1] - D[0])
    for k, i in enumerate(order):
        new = [n for n, b in enumerate(HELD) if i in b and n not in known]
        ell, a, var, mass = step(v, w, y, known, new, [pieces[n] for n in new])
        s, sigma = np.arange(-45, 46), sum(pieces[n] for n in new)
        kernel = phi(ell * (s[:, None] - a), var) * phi(D - moved - ell * (s[:, None] - a), sum(u[k + 1:]) + tau)
        weight = weight * mass * kernel[sigma + 45] / np.maximum(kernel.sum(axis=0), 1e-300)
        moved += ell * (sigma - a)
        known.update({n: pieces[n] for n in new})
    return weight @ phi(total - normal(v, w, y, {})[1].sum() - D, drawn[2] - tau)  # a real normal, then a rounding of variance 1, whose factor is 1 + 6e-9


def shown(m, order):
    """The true masses of the five pieces that the two falls show and of the last piece."""
    last = next(k for k, b in enumerate(HELD) if not set(b) & set(order))
    return last, np.moveaxis(m, last, -1)


def worst(v, w, tau, skip=False, orders=None):
    y = np.round(P @ (rng.standard_normal(6) * v**0.5) + rng.standard_normal(N) * w**0.5)
    m, out, share = truth(v, w, y), 0, inside(v, w, y)
    sums = [normal(v, w, y, dict.fromkeys(k, 0))[2].sum() for k in ([], [0, 1, 2], [0, 1, 2, 3, 4])]
    drawn = (0, 0, sums[0]) if skip else (sums[0] - sums[1], sums[1] - sums[2], sums[2])
    flat = m.ravel()
    picks = np.concatenate([rng.choice(flat.size, 60, p=flat), rng.choice(np.flatnonzero((flat > 1e-13) & (flat < 1e-11)), 20)])
    for order in orders or permutations(range(N), 2):
        for p in picks:
            x = np.array(np.unravel_index(p, m.shape)) - L
            out = max(out, share * flat[p] / sampled(v, w, y, order, x, x.sum(), tau, drawn))
    return out


def adaptive(v, w, tau, runs=20000, blind=False):
    """Views of an adversary that picks its first victim from the sum and its second from the pieces seen, true and sampled."""
    y = np.array([2.0, -1.0, 0.0, 1.0])
    m = truth(v, w, y).ravel()
    pick1, pick2 = (lambda t: int(t) % N), (lambda i, x: [j for j in range(N) if j != i][int(x) % 3])
    sums = [normal(v, w, y, dict.fromkeys(k, 0))[2].sum() for k in ([], [0, 1, 2], [0, 1, 2, 3, 4])]
    real, fake = [], []
    for x in np.array(np.unravel_index(rng.choice(m.size, runs, p=m), [2 * L + 1] * 6)).T - L:
        i = pick1(x.sum())
        a = sum(x[k] for k, b in enumerate(HELD) if i in b)
        j = pick2(i, a)
        real.append((x.sum(), a, sum(x[k] for k, b in enumerate(HELD) if j in b and i not in b)))
    for _ in range(runs):
        D = rng.standard_normal() * (sums[0] - sums[2] + tau)**0.5
        c = normal(v, w, y, {})[1].sum() + D + rng.standard_normal() * (sums[2] - tau - ROUND)**0.5
        s = np.arange(-60, 61)
        draw = lambda q: rng.choice(s, p=q / q.sum())
        total, known, view = draw(phi(s - c, ROUND)), {}, []
        for k in (0, 1):
            i = pick1(total) if k == 0 else pick2(i, view[0])
            new = [n for n, b in enumerate(HELD) if i in b and n not in known]
            ell, a, var, _ = step(v, w, y, known, new, [0] * len(new))
            sigma = draw(phi(ell * (s - a), var) * (1 if blind else phi(D - ell * (s - a), sums[k + 1] - sums[2] + tau)))
            D -= ell * (sigma - a)
            hid, mean, cov = normal(v, w, y, known)
            rows, seen = [np.isin(hid, new) * 1.0], [sigma]
            for n in new[:-1]:
                R, at = np.array(rows), hid.index(n)
                gain = cov[at] @ R.T @ np.linalg.inv(R @ cov @ R.T)
                seen.append(draw(phi(s - mean[at] - gain @ (np.array(seen) - R @ mean), cov[at, at] - gain @ R @ cov[at])))
                rows.append(np.eye(len(hid))[at])
            known.update(zip(new, seen[1:] + [2 * sigma - sum(seen)]))
            view.append(sigma)
        fake.append((total, *view))
    real, fake = np.array(real, float), np.array(fake, float)
    moments = lambda z: np.concatenate([z.mean(axis=0), np.cov(z.T)[np.triu_indices(3)]])
    half = lambda z: np.array([moments(b) for b in np.array_split(z, 40)]).std(axis=0) / 40**0.5
    return abs(moments(real) - moments(fake)) / np.hypot(half(real), half(fake))


if __name__ == "__main__":
    v, w = np.full(6, 3.0), 30.0
    L0 = worst(v, w, 0.5)
    c1, c2, c3 = worst(v, w, 0.002, orders=[(0, 1)]), worst(v * [1, 1, 1, 1, 1, 3], w, 0.5, orders=[(0, 1), (3, 2)]), worst(v, w, 0.5, skip=True, orders=[(0, 1)])
    z, c4 = adaptive(v, w, 0.5), adaptive(v, w, 0.5, runs=4000, blind=True)
    wide, narrow = np.array(GAPS).T
    print(f"total weight against the normal integral, four runs: largest gap {wide.max():.0e}; control, pieces up to 7: gaps {narrow.min():.1e} to {narrow.max():.1e}")
    print(f"largest ratio of true to sampled mass over 12 orders, tau^2 = 0.5: {L0:.5f}")
    print(f"controls: tau^2 = 0.002: {c1:.3f}; one piece with three times the variance: {c2:.1f}; no increments: {c3:.1e}")
    print(f"adaptive victims, nine moments of the view: largest gap {z.max():.1f} standard errors; control, sums that ignore the copy: {c4.max():.0f}")
    good = wide.max() < 1e-8 < narrow.min() and abs(L0 - 1) < 1e-5 and c1 > 1.01 and min(c2, c3) > 1.5 and z.max() < 4 < c4.max()
    print("all checks and controls hold" if good else "failed")
    sys.exit(not good)
