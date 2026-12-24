"""The rests and the hidden sum of Rime on a ramp, from explicit matrices (proofs/rime-wider.md, sections 4.1 and 4.5).

Run: python3 rime_wider_ramp_matrices.py   (under a minute)

This is a second count of the variance e that rime_wider_ramp.py prints for all holder sets. It shares the model of
section 4.1 with that script, and no code. That script counts pieces by type, gives all groups of a type one weight
and takes the hidden sum's precision from Lemma 3. This one lists each piece and each group, gives each group a weight
of its own, and conditions the hidden sum on the estimates by linear algebra.

A piece has variance 1 and an estimate of a group of s parties noise of precision t_s. Party 0 signs in the set of
parties 0 to T - 1. The ratio e is the least variance of its rest over the variance of the hidden sum given all
estimates, and it is minimised over the t_s. At 5 of 7 a triple holds one piece and e does not depend on t_3, so the
checks also run with both sizes at the best precision of pairs. Controls: one hidden piece left out, and a share that
divides each piece among all its holders, must change the result, and pairs in and outside the signer set must get
unequal weights.
"""
from itertools import chain, combinations
from math import comb, exp

import numpy as np
from scipy.optimize import minimize_scalar

bad = 0


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text, flush=True)


def holders(pool, size, width):
    """One row of zeros and ones for each set of this size from the pool."""
    sets = np.fromiter(chain.from_iterable(combinations(pool, size)), np.int8).reshape(comb(len(pool), size), size)
    out = np.zeros((len(sets), width), np.uint8)
    out[np.arange(len(sets))[:, None], sets] = 1
    return out


def inside(rows, groups):
    """1 where all parties of a group hold the piece."""
    out = np.ones((len(rows), len(groups)), np.float32)
    for k, group in enumerate(groups):
        for party in group:
            out[:, k] *= rows[:, party]
    return out


def moments(rows, groups, x):
    """For the sum of x times the pieces: its variance, its covariances with the bare estimates, and theirs."""
    gram, cross = np.zeros((len(groups), len(groups))), np.zeros(len(groups))
    for at in range(0, len(rows), 1 << 15):
        part = inside(rows[at:at + (1 << 15)], groups)
        gram += part.T @ part           # counts below 2^24 are exact in single precision
        cross += x[at:at + (1 << 15)] @ part.astype(float)
    return float(x @ x), cross, gram, np.array([len(group) for group in groups])


def left(m, t, own=0):
    """The variance that is left after the best linear function of the estimates, and its weights."""
    total, cross, gram, size = m
    root = np.sqrt([t.get(s + own, 0.0) for s in size])
    y = np.linalg.solve(np.eye(len(size)) + gram * root * root[:, None], root * cross)
    return total - (root * cross) @ y, root * y


class Row:
    def __init__(self, T, N, f, sizes, split="signers", drop=0):
        self.T, self.N, self.f, g = T, N, f, N - T + 1
        mine = holders(range(1, N), g - 1, N)       # the other holders of each piece of party 0
        count = 1.0 + (mine[:, :T].sum(1) if split == "signers" else mine.sum(1))
        self.groups = [c for s in sizes for c in combinations(range(1, N), s - 1)]
        self.rest = moments(mine, self.groups, 1 / count)
        self.pieces = holders(range(N - f), g, N - f)[drop:]
        self.honest = [c for s in sizes for c in combinations(range(N - f), s)]
        self.hidden = moments(self.pieces, self.honest, np.ones(len(self.pieces)))

    def e(self, t):
        return left(self.rest, t, 1)[0] / left(self.hidden, t)[0]

    def best(self, s, fixed={}):
        """The least e over t_s, and the precisions."""
        f = lambda y: self.e({**fixed, s: exp(y)})
        start = min(range(-16, 6, 2), key=f)
        r = minimize_scalar(f, bounds=(start - 2, start + 2), method="bounded", options=dict(xatol=1e-5))
        return r.fun, {**fixed, s: exp(r.x)}

    def lemma3(self, t):
        g, n = self.N - self.T + 1, self.N - self.f
        return 1 / (1 / comb(n, g) + sum(comb(g, s) ** 2 / comb(n, s) * v for s, v in t.items()))

    def by_precision(self, t):
        """1^T Theta^-1 1, with Theta over all hidden pieces."""
        P = inside(self.pieces, self.honest).astype(float)
        theta = np.eye(len(P)) + (P * [t.get(len(c), 0.0) for c in self.honest]) @ P.T
        return np.linalg.solve(theta, np.ones(len(P))).sum()

    def spread(self, t, signers=True):
        """The largest relative gap between the weights of two groups of one size (with as many signers)."""
        w, kind = left(self.rest, t, 1)[1], {}
        for c, v in zip(self.groups, w):
            if t.get(len(c) + 1):
                kind.setdefault((len(c), signers and sum(j < self.T for j in c)), []).append(v)
        return max(max(v) / min(v) - 1 for v in kind.values())


print("T of N, f | pieces of a party, hidden pieces | e: even split, pairs, triples")
found = {}
for T, N, f in ((5, 7, 2), (7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8)):
    r = Row(T, N, f, (2, 3))
    (e2, t2), (e3, t3) = r.best(2), r.best(3)
    found[T] = r.e({}), e2, e3
    print("%d of %d, f = %d | %d, %d | %.4f, %.4f, %.4f" % (T, N, f, comb(N - 1, N - T), len(r.pieces), *found[T]))
    tried = t2, t3, {2: t2[2], 3: t2[2]}
    forms = [(left(r.hidden, t)[0], r.lemma3(t)) + ((r.by_precision(t),) if N < 20 else ()) for t in tried]
    check("  the hidden sum's variance from the covariances%s equals Lemma 3 within 1e-9, for pairs, triples and both"
          % (" and from the precision of all hidden pieces" if N < 20 else ""), all(max(v) / min(v) - 1 < 1e-9 for v in forms))
    check("  free weights are equal within each type, within 1e-6", max(map(r.spread, tried)) < 1e-6)
    if T > 5:
        both = [r.best(3, {2: t2[2] * x})[0] - e3 for x in (0.001, 0.01, 0.1, 1, 10)]
        check("  pairs beside triples, at 0.001, 0.01, 0.1, 1 and 10 times their own best precision, raise e by " + ", ".join("%.1e" % v for v in both),
              0 < both[0] < both[1] < both[2] < both[3] < both[4])
check("17 of 25 returns the printed 0.84, 0.165 and 0.139", [round(v, d) for v, d in zip(found[17], (2, 3, 3))] == [0.84, 0.165, 0.139])

print("f = T - 1, one hidden piece: e with pairs")
rime = [Row(T, N, T - 1, (2,)).best(2)[0] for T, N in ((3, 5), (4, 7), (5, 9), (7, 10))]
r = Row(7, 10, 6, (1, 2))
single = min(r.best(2, {1: exp(y / 4)})[0] for y in range(-24, 1))
print("3 of 5, 4 of 7, 5 of 9, 7 of 10: " + ", ".join("%.4f" % v for v in rime) + "; 7 of 10 with estimates of single parties too: %.3f" % single)
check("these return 1.50, 1.71, 1.96 and, with single parties, 1.94 (proofs/rime-variants.md, Table 2)",
      [round(v, 2) for v in rime[:3] + [single]] == [1.50, 1.71, 1.96, 1.94])

r, t = Row(7, 10, 3, (2,), drop=1), {2: 0.03}
check("control: with one hidden piece left out the variance is %.3f, where Lemma 3 gives %.3f" % (left(r.hidden, t)[0], r.lemma3(t)),
      abs(left(r.hidden, t)[0] / r.lemma3(t) - 1) > 0.01)
x = Row(7, 10, 3, (2,), split="all").best(2)[0]
check("control: a share split among all holders gives %.4f at 7 of 10 with pairs" % x, abs(x - found[7][1]) > 0.01)
x = Row(7, 10, 3, (2,)).spread(t, signers=False)
check("control: the weights of pairs in and outside the signer set differ by the factor %.2f at 7 of 10" % (1 + x), x > 0.01)
raise SystemExit(bad > 0)
