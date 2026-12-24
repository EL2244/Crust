#!/usr/bin/env python3
"""How many epochs does a reader need against short replicated pieces? For proofs/refresh-short-shares.md.

Run:  python3 adaptive-refresh.py      (needs numpy; some minutes on one core)
The sizes are those of ML-DSA-65. Each epoch deals fresh pieces with the same sum, and the reader sees all pieces but h.
Only averaging, exact posteriors and linear algebra mod q are used. It prints Table 1, then four whole runs that find
the key, each with a control on too few epochs that must fail, and ends with "all checks pass".
"""
import math
from math import comb
from statistics import NormalDist

import numpy as np

Q, D1, D2 = 8380417, 1280, 1536
ROWS = {"2of3": (2, 3, 13998 / 256, 552 / 256), "3of5": (3, 5, 16377 / 256, 599 / 256), "5of5": (5, 5, 14306 / 256, 581 / 256)}


def gauss(var):
    b = int(13 * math.sqrt(var)) + 1
    x = np.arange(-b, b + 1)
    p = np.exp(-x * x / (2 * var))
    return p / p.sum()


def power(p, m):
    r = np.array([1.0])
    for _ in range(m):
        r = np.convolve(r, p)
    return r


def variance(p):
    return float((np.arange(len(p)) - len(p) // 2) ** 2 @ p)


class Part:
    """One block of d coordinates. The key is a sum of independent pieces with masses p, and h of them stay hidden."""

    def __init__(self, p, pieces, h, d, rng):
        self.rng, self.d, self.kappa = rng, d, (pieces - h) / pieces
        hidden, known, total = power(p, h), power(p, pieces - h), power(p, pieces)
        self.bh, bk, bt = len(hidden) // 2, len(known) // 2, len(total) // 2
        self.s = rng.choice(len(total), size=d, p=total / total.sum()) - bt
        self.low = self.s.min()
        k = np.arange(self.low, self.s.max() + 1)[:, None] - np.arange(-self.bh, self.bh + 1)[None, :] + bk
        w = np.where((k >= 0) & (k < len(known)), known[np.clip(k, 0, len(known) - 1)], 0) * hidden[None, :]
        self.cdf = np.cumsum(w / w.sum(1, keepdims=True), 1)
        span = min(bt, int(7 * math.sqrt(variance(total))) + 1)
        self.values = np.arange(-span, span + 1)
        with np.errstate(divide="ignore"):
            self.log_total = np.log(total[self.values + bt])
            self.log_hidden = np.log(np.concatenate([[0], hidden, [0]]))
        self.log_post, self.sum, self.epochs = np.tile(self.log_total, (d, 1)), np.zeros(d), 0

    def epoch(self, posterior=True):
        r = (self.cdf[self.s - self.low] < self.rng.random(self.d)[:, None]).sum(1) - self.bh
        seen = self.s - np.clip(r, -self.bh, self.bh)
        self.sum += seen
        self.epochs += 1
        if not posterior:
            return
        k = np.clip(self.values[None, :] - seen[:, None] + self.bh + 1, 0, len(self.log_hidden) - 1)
        self.log_post += self.log_hidden[k] - self.log_total[None, :]

    def average(self):
        return np.rint(self.sum / (self.epochs * self.kappa)).astype(np.int64)

    def best(self):
        """The likeliest value of each coordinate, and the chance that it is wrong."""
        w = np.exp(self.log_post - self.log_post.max(1, keepdims=True))
        return self.values[self.log_post.argmax(1)], 1 - 1 / w.sum(1)


def setting(row, kind, f):
    t, n, v1, v2 = ROWS[row]
    p1, p2 = (gauss(v1), gauss(v2)) if kind == "gauss" else (np.ones(9) / 9, np.ones(9) / 9)
    return p1, p2, comb(n, t - 1), comb(n - f, t - 1 - f)


def surest(a, b):
    (g1, e1), (g2, e2) = a.best(), b.best()
    return g1, g2, np.argsort(np.concatenate([e1, e2]), kind="stable")[:D1]


def run(p1, p2, pieces, h, most, seed, step):
    rng = np.random.default_rng(seed)
    a, b = Part(p1, pieces, h, D1, rng), Part(p2, pieces, h, D2, rng)
    by_average = by_best = None
    for e in range(1, most + 1):
        a.epoch(by_best is None)
        b.epoch(by_best is None)
        if e % step:
            continue
        if by_average is None and ((b.average() == b.s).all() or (a.average() == a.s).all()):
            by_average = e
        if by_best is None:
            g1, g2, o = surest(a, b)
            if (np.concatenate([g1, g2])[o] == np.concatenate([a.s, b.s])[o]).all():
                by_best = e
        if by_average and by_best:
            break
    return by_average or 10 ** 9, by_best or 10 ** 9


def times(m, x):
    x = x % Q
    return ((m @ (x & 4095)) % Q + ((m @ (x >> 12)) % Q) * 4096) % Q


def solve(p1, p2, pieces, h, epochs, seed):
    """A whole run: take the 1,280 surest coordinates, solve A s1 + s2 = t mod q, and compare with the key."""
    rng = np.random.default_rng(seed)
    a, b = Part(p1, pieces, h, D1, rng), Part(p2, pieces, h, D2, rng)
    polys, gap = rng.integers(0, Q, size=(6, 5, 256)), np.arange(256)[:, None] - np.arange(256)[None, :]
    mat = np.block([[np.where(gap >= 0, p[gap % 256], (Q - p[gap % 256]) % Q) for p in row] for row in polys])
    t = (times(mat, a.s) + b.s) % Q
    for _ in range(epochs):
        a.epoch()
        b.epoch()
    g1, g2, o = surest(a, b)
    k1, k2 = np.sort(o[o < D1]), np.sort(o[o >= D1] - D1)
    unknown, s1 = np.setdiff1d(np.arange(D1), k1), np.zeros(D1, dtype=np.int64)
    s1[k1] = g1[k1]
    m = np.concatenate([mat[np.ix_(k2, unknown)], ((t - times(mat, s1))[k2] - g2[k2])[:, None] % Q], 1)
    for i in range(len(unknown)):
        p = i + np.nonzero(m[i:, i])[0][0]
        m[[i, p]] = m[[p, i]]
        m[i, i:] = m[i, i:] * pow(int(m[i, i]), Q - 2, Q) % Q
        col = m[:, i].copy()
        col[i] = 0
        m[:, i:] = (m[:, i:] - np.outer(col, m[i, i:])) % Q
    s1[unknown] = (m[:, -1] + Q // 2) % Q - Q // 2
    return bool((s1 == a.s).all())


def bounds(row, kind, f):
    p1, p2, pieces, h = setting(row, kind, f)
    p, d = (p2, D2) if kind == "gauss" else (p1, D1)
    v, b, kappa = variance(p), len(p) // 2, (pieces - h) / pieces
    z = -NormalDist().inv_cdf((1 - 0.5 ** (1 / d)) / 2)
    g = min(h, pieces - h)
    return {"a": math.ceil(8 * d * g * g * v / kappa ** 2 - 1e-6),
            "b": math.ceil((8 * g * g * v + 8 * g * b * kappa / 3) * math.log(4 * d) / kappa ** 2),
            "c": math.ceil(2 * (2 * g * b) ** 2 * math.log(4 * d) / kappa ** 2),
            "normal estimate": round(4 * z * z * v * h * (pieces - h) / pieces / kappa ** 2, 1)}


if __name__ == "__main__":
    print("pieces, row, f: columns (a), (b), (c); medians by averaging and by the 1,280 surest coordinates")
    print("for uniform pieces at f = T - 1 the second median takes 41 runs at grid 1")
    for kind in ("uniform", "gauss"):
        for row, f, runs in (("2of3", 1, 21), ("3of5", 2, 21), ("5of5", 4, 21), ("3of5", 1, 9), ("5of5", 1, 9)):
            x, play = bounds(row, kind, f), setting(row, kind, f)
            step = max(1, int(x["normal estimate"] / 100))
            r = [run(*play, int(2.5 * x["normal estimate"]) + 20, 1000 + i, step) for i in range(runs)]
            average, best = (int(np.median([y[k] for y in r])) for k in (0, 1))
            if kind == "uniform" and play[3] == 1:
                best = int(np.median([run(*play, 40, 5000 + i, 1)[1] for i in range(41)]))
            print(f"  {kind} {row} {f}: {x['a']} {x['b']} {x['c']}; {average} {best} ({runs} runs, grid {step})", flush=True)
    good = True
    for kind, f, many, few, seed in (("uniform", 2, 13, 8, 2), ("uniform", 2, 14, 5, 1), ("gauss", 2, 80, 25, 3), ("gauss", 1, 450, 100, 4)):
        found, control = (solve(*setting("3of5", kind, f), e, seed) for e in (many, few))
        print(f"  3of5 {kind} {f}: key found at {many} epochs {found}; control at {few} epochs {control}")
        good = good and found and not control
    print("all checks pass" if good else "a check failed")
