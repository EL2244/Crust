"""The rate at which fresh keys pass the key check on the rows of proofs/glaze-helpers-whole.md.

Run: python3 helped_keys_check.py   (about twenty minutes on two cores)

Keys are drawn whole, as in shared_keys_check.py: integer pieces and noises at the row's variances (rounded normals stand for
Sample), every rest of every party in every set that can be active, and kappa by the rule. On Gaussian keys a union bound on
normal rests stands beside the count. Controls: sums over subsets against direct sums, and the same keys at 0.95 B.
"""
from math import sqrt
from multiprocessing import Pool

from shared_keys_check import Tail, levels, move, terms

from _helped_rows import *


def ramp(row, rng, tables, direct):
    """The energies of all rests of all parties, for one fresh key with estimates of several sizes."""
    n, active, (masks, below) = row[2], row[4], tables
    g, (v, sizes, _), keep, (var, omega, _) = n - active + 1, RAMP[n, active], left(n, active), widths(row)
    parts = [(g, v, [keep.get(g - j, 0) for j in range(g)])] + [(s, w, [-Fraction(beta[s - 1 - j], 2**20) for j in range(s)]) for s, (w, beta) in sizes.items()]
    own, count, gamma = {}, {}, np.zeros((n, len(masks[g - 1]), 128), np.float32)
    for size, *_ in parts:  # the places, among all sets of this size, of those that hold party i
        full = [masks[size - 1] & (1 << i) - 1 | masks[size - 1] >> i << i + 1 | 1 << i for i in range(n)]
        every = np.unique(np.concatenate(full))
        own[size], count[size] = [np.searchsorted(every, x) for x in full], len(every)
    for poly in range(11):
        part = int(poly >= 5)
        drawn = [fft(np.rint(rng.standard_normal((count[s], 256), np.float32) * np.float32(steps(w)[part]**0.5)))[:, :128].copy().view(np.float32) for s, w, _ in parts]
        for i in range(n):
            for at in range(0, 256, 64):
                mine = [x[own[s][i], at:at + 64] for x, (s, *_) in zip(drawn, parts)]
                if direct and i == at == 0:
                    plain = sum(np.array(weight, float)[np.bitwise_count(masks[s - 1] & masks[g - 1][-1])] @ x for x, (s, _, weight) in zip(mine, parts))
                sums = terms(mine[0], parts[0][2], below, g - 1)
                for x, (_, _, weight) in zip(mine[1:], parts[1:]):
                    for a, y in enumerate(terms(x, weight, below, g - 1)):
                        sums[a] += y
                for a in range(1, g):
                    move(sums[a], sums[a - 1], below[a], True)
                assert not (direct and i == at == 0) or abs(plain - sums[-1][-1]).max() < 2e-3 * abs(plain).max()
                gamma[i, :, at // 2:at // 2 + 32] += (sums[-1][:, ::2]**2 + sums[-1][:, 1::2]**2) / np.float32(2**20 * var[part] * (1 - omega))
    return gamma.reshape(-1, 128)


many = lambda row: 2000 if key(row)[7] < 50 else max(8, min(1000, 600000 // key(row)[7]))


def keys(k):
    """For fresh keys of row k: the largest statistic over its bound, and what the rule for kappa adds to it."""
    row, rng, out = ROWS[k], np.random.default_rng(k), []
    if row[0] == "ramp" and row[4] < row[2]:
        tables = levels(row[2] - 1, row[2] - row[4])
        fresh = lambda first: ramp(row, rng, tables, first)
    else:
        w, v = family(row), key(row)[0]
        scale = None if v is None else np.sqrt(np.repeat(np.array(steps(v), float), [1280, 1536]))
        piece = lambda: rng.integers(-4, 5, (w.shape[1], 2816)) if v is None else np.rint(rng.standard_normal((w.shape[1], 2816)) * scale) / 2**10
        fresh = lambda first: energy((w @ piece()).reshape(-1, 11, 256).astype(np.float32), row)
    for j in range(many(row)):
        gamma = fresh(j == 0)
        plain = statistic(gamma) * (SCALE / widths(row)[2])**2
        top = statistic(kappa(gamma[plain >= 0.99 * plain.max()].astype(float))[1]**2).max() / widths(row)[2]**2
        out.append((top, top / plain.max()))
    return np.array(out)


def union(k):
    """The union bound over all rests, each at the variance of its own kind."""
    row = ROWS[k]
    if row[0] == "stock":
        return None
    (v1, v2), omega, bound = widths(row)
    r1, r2 = (float(x) / 2**20 for x in rest_variance(row))
    tail, q = Tail(r2 / v2 * v1 / r1), (bound / SCALE)**2 * v1 * (1 - omega) / (256 * r1) / 1.002
    fails = lambda x: tail.within(x) + tail.beyond(x)
    return 6 * fails(q) + (row[3] - 1) * fails(1.25 * q) if row[0] == "triangle" else key(row)[7] * fails(q)


if __name__ == "__main__":
    order = sorted(range(len(ROWS)), key=lambda k: -key(ROWS[k])[7])
    with Pool(2) as pool:
        found, bounds = dict(zip(order, pool.map(keys, order, 1))), pool.map(union, range(len(ROWS)), 1)
    print("row | variances | omega^2 | B | keys that pass; at 0.95 B | the rule adds | union bound")
    for k, row in enumerate(ROWS):
        (top, adds), (v, omega, _) = found[k].T, widths(row)
        print(f"{name(row)} | {v[0]:,}; {v[1]:,} | {omega:.4f} | {row[7] / 1e4} | {(top <= 1).sum()} of {len(top)}; {(top <= 0.95**2).sum()} | {100 * (adds.max() - 1):.2f}%"
              + ("" if bounds[k] is None else f" | {bounds[k]:.4f}"))
        assert (top <= 1).mean() >= (0.97 if len(top) >= 100 else 0.85) and adds.max() < 1.002 and (top <= 0.95**2).mean() < 0.2 and (bounds[k] or 0) < 0.016
    print("controls seen: at 0.95 B under a fifth of the keys pass")
