"""Freshet: views that false lots spoil, and sessions that they retire, under an honest coordinator.

Run: python3 attacks-freshet-false-lots.py
Models: the sorting of lots in the specification. A dealer has ceil(views (f + 1) / N) kept nonce lots and 48 spares,
and 16 lots for a key, of which one is kept. The digest of the deal, an ideal hash on a fresh salt, picks the spares
and the order in which kept lots serve. A dealer with a false lot among its spares fails and is named: on a false body
by decoded values, and on a moved slot by the showings that P5 asks on short dealers. The first parts take it as left
out for good. The last part drops these showings, so a moved slot names nobody and its dealer deals again. The
coordinator shuffles the passing dealers, and a nonce takes f + 1 of them in a row. Leaders go in turn, corrupt leaders
let their views fail, and a session is retired once N views in a row hold m spoiled views of honest leaders.
Cheaters that do not act in a session stay out of it, which names nobody. Counts and shares of retired sessions of 1,024
views come from sampling, and are good to about 0.02.
Control: dealers place their false lots, so that any m of them that pass retire the session. This is a bound, which one
dealer reaches at N = 25, and not at N = 4.
"""
from math import ceil, comb

import numpy as np

SPARES = 48
rng = np.random.default_rng(3)
margin = lambda f: min(f + 1, max(4, ceil(f / 2)))
binomial = lambda a, p: [comb(a, j) * p**j * (1 - p) ** (a - j) for j in range(a + 1)]


class Setting:
    def __init__(self, n, views):
        self.n, self.f, self.views = n, (n - 1) // 3, views
        self.kept = ceil(views * (self.f + 1) / n)
        self.honest_leader = np.ones(views, bool)
        for place in np.arange(self.f) * n // self.f:
            self.honest_leader[place::n] = False

    def passes(self, k):
        return comb(self.kept + SPARES - k, SPARES) / comb(self.kept + SPARES, SPARES)

    def spoiled(self, j, ks, trials, passing):
        """For each count k of false lots at each of j passing cheaters, the views that they spoil, by trial."""
        seat = rng.random((trials, passing)).argsort(1)[:, :j]
        place = rng.random((trials, j, self.kept)).argsort(2)[:, :, : max(ks)]
        view = (seat[:, :, None] + passing * place) // (self.f + 1)
        marks, done = np.zeros((trials, self.views + self.n), bool), 0
        for k in ks:
            marks[np.arange(trials)[:, None, None], np.minimum(view[:, :, done:k], self.views)] = True
            done = k
            yield marks[:, : self.views]

    def retired(self, marks):
        sums = np.cumsum(np.pad(marks & self.honest_leader, ((0, 0), (1, 0))), axis=1)
        return (sums[:, self.n :] - sums[:, : -self.n]).max(1) >= margin(self.f)

    def plan(self, ks, table):
        """The move that gives the most until all are caught, for each number of cheaters that are left, and its value.
        table[j][x] is the gain if j dealers pass with ks[x] false lots each."""
        value, move = {0: 0.0}, {}
        for left in range(1, self.f + 1):
            options = []
            for a in range(1, left + 1):
                for x, k in enumerate(ks):
                    odds = binomial(a, self.passes(k))
                    now = sum(odds[j] * table[j][x] for j in range(1, a + 1))
                    later = sum(odds[j] * value[left - a + j] for j in range(a))
                    options.append(((now + later) / (1 - odds[a]), a, k))
            value[left], *move[left] = max(options)
        return move, value[self.f]

    def table(self, ks, trials):
        return {j: [self.retired(m).mean() for m in self.spoiled(j, ks, trials, self.n - self.f + j)] for j in range(1, self.f + 1)}

    def play(self, move, runs, gain):
        """The mean gain over runs of sessions, each until all cheaters are caught."""
        total = 0
        for _ in range(runs):
            left = self.f
            while left:
                a, k = move[left]
                j = sum((rng.permutation(self.kept + SPARES)[:SPARES] >= k).all() for _ in range(a))
                left -= a - j
                if j:
                    total += gain(next(self.spoiled(j, [k], 1, self.n - self.f + j)))[0]
        return total / runs


print("False bodies. N: chance that a nonce lot is caught | spoiled views in a first session, best count of lots | until all are caught")
for n in (4, 25, 100):
    s = Setting(n, 1024)
    once = lambda k: np.mean([next(s.spoiled(j, [k], 1, n - s.f + j)).sum() if j else 0 for j in rng.binomial(s.f, s.passes(k), 300)])
    best = max((once(k), k) for k in (4, 6, 8, 10, 12))
    ever = s.play({left: (left, 1) for left in range(1, s.f + 1)}, 500, lambda marks: marks.sum(1))
    print(f"{n}: {1 - s.passes(1):.3f} | {best[0]:.0f}, {best[1]} | {ever:.0f}")

print("False bodies. N, views: sessions retired by nonce lots until all are caught: as specified | if placed, at most | f / (p m)")
unnamed = []
for n, views, ks, trials, runs in (
    (4, 1024, range(2, 41, 2), 4000, 4000),
    (10, 1024, range(2, 41, 2), 2000, 3000),
    (25, 1024, range(4, 20), 2000, 3000),
    (27, 1024, range(4, 20), 2000, 3000),
    (37, 1024, range(4, 20), 1000, 1500),
    (100, 1024, range(4, 18), 300, 1500),
    (128, 1024, range(4, 18), 300, 2000),
    (25, 4096, range(12, 80, 4), 400, 400),
    (25, 16384, range(48, 320, 16), 100, 100),
):
    s = Setting(n, views)
    table = s.table(ks, trials)
    shuffled = s.play(s.plan(ks, table)[0], runs, s.retired)
    few = range(1, margin(s.f) + 1)
    placed = s.plan(few, {j: [j * k >= margin(s.f) for k in few] for j in range(1, s.f + 1)})[1]
    bound = s.f / ((1 - s.passes(1)) * margin(s.f))
    assert shuffled < placed < bound
    print(f"{n}, {views}: {shuffled:.2f} | {placed:.1f} | {bound:.1f}")
    share = lambda x, k: sum(p * table[j][x] for j, p in enumerate(binomial(s.f, s.passes(k))) if j)
    best = max(range(len(ks)), key=lambda x: share(x, ks[x]))
    again = s.table([ks[best]], trials)
    by_nonces = sum(p * again[j][0] for j, p in enumerate(binomial(s.f, s.passes(ks[best]))) if j)
    # All cheaters move a lot of one key. The key is spoiled if one that passes is among the f + 1 makers.
    by_keys = sum(p * (1 - comb(n - s.f, s.f + 1) / comb(n - s.f + j, s.f + 1)) for j, p in enumerate(binomial(s.f, 1 / 16)))
    unnamed.append(f"{n}, {views}: {by_nonces:.2f}, {ks[best]} | {by_keys:.2f}")

print("False bodies. N: chance that a key lot passes | that it also makes the key | sessions so spoiled until all are caught")
for n in (4, 25, 100):
    f, runs, passed, used, tries = (n - 1) // 3, 200000 // n, 0, 0, 0
    for _ in range(runs):
        left = f
        while left:  # one cheater deals in each session
            ok = rng.integers(16) == 0
            maker = ok and rng.integers(n - f + 1) <= f
            tries, passed, used, left = tries + 1, passed + ok, used + maker, left - (not ok)
    print(f"{n}: {passed / tries:.3f} | {used / tries:.3f} | {used / runs:.2f}")

print("Moved slots, with no showings on short dealers. N, views: share of sessions retired, with no end: by nonce lots, best count of lots | by key lots")
print("\n".join(unnamed))
