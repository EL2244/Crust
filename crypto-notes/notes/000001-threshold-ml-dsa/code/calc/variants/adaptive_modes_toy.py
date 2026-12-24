"""One attempt of proofs/pingo-adaptive.md on small discrete laws: on each history, real mass <= Z times simulated mass.

Run: python3 adaptive_modes_toy.py   (about three minutes)

Part 1 lists all histories of one attempt: falls before the toss, before the challenge shows, before the total shows, before a release,
at a view that only a fall can close, and after the end. The real mass is a product. The simulator is run as a program on its hidden state, and it reads the rest of a party
only when that party falls. Part 2 does the same for images and cells.
"""
from collections import defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import prod

# Scores are -1, 0, 1 with E 2^n = 1, in a unit of ln 2. Nonce and rest lie in Z_3, and the challenge is 1 or -1.
PI, PHI = {-1: 2 / 6, 0: 3 / 6, 1: 1 / 6}, [5 / 13, 4 / 13, 4 / 13]
GIVEN = {(s, y, n): PI[n] * (1 + (PHI[(y + s) % 3] / PHI[y] - 1) * 4 * (2.0**n - 1)) for s in range(3) for y in range(3) for n in PI}
for s in range(3):  # the score has one law for all rests, and the weight 2^n centres the response
    assert all(abs(sum(PHI[y] * GIVEN[s, y, n] for y in range(3)) - PI[n]) < 1e-15 for n in PI) and min(GIVEN.values()) > 0
    assert all(abs(PHI[y] * sum(GIVEN[s, y, n] * 2.0**n for n in PI) - PHI[(y + s) % 3]) < 1e-15 for y in range(3))
LATENTS, FAR, S0 = list(product(range(3), PI, PI)), 1000, 1
latent = lambda x, y, p, m: PHI[y] * GIVEN[x % 3, y, p] * GIVEN[-x % 3, y, m]  # the nonce and the scores under both challenges
at = lambda l, c: l[1] if c == 1 else l[2]


@lru_cache(None)
def summed(h):
    out = [1.0, 0, 0]
    for _ in range(h):
        out = [sum(out[(z - y) % 3] * PHI[y] for y in range(3)) for z in range(3)]
    return out


class Game:
    def __init__(self, x, f, v0, v1, chain, widen=S0, bound=True, forget=True, gates=True, lack=True, pending=True, apart=True):
        self.__dict__.update(x=x, f=f, v0=v0, v1=v1, chain=chain, widen=widen, bound=bound, forget=forget, gates=gates, lack=lack, pending=pending, apart=apart, worst=0.0, count=0)
        self.masses = [sum(self.toss(c).values()) * 2 for c in range(min(f, len(x) - 1) + 1)]  # one for each number of falls before the toss
        self.Z = max(self.masses)

    def true(self, e): return 2.0**-(e + 1) if 0 <= e < self.chain else 2.0**-self.chain if e == FAR else 0.0

    @lru_cache(None)
    def rest(self, left, c):
        """The real mass of (coin plus scores, sum of responses) over the parties that have not fallen."""
        out = {(e, 0): self.true(e) for e in [*range(self.chain), FAR]}
        for x in left:
            new = defaultdict(float)
            for (v, z), w in out.items():
                for y, n in product(range(3), PI):
                    new[v + n, (z + y + c * x) % 3] += w * PHI[y] * GIVEN[c * x % 3, y, n]
            out = new
        return out

    def toss(self, cheats, strings=None):
        """The hidden state (c, mode, pool, rest of the total, sum of responses), times Z; with no strings, its mean over them at c = 1."""
        h, state = len(self.x) - cheats, defaultdict(float)
        k = min(self.f - cheats, h - 1)
        for c in (1, -1) if strings is not None else (1,):
            for forced in [tuple(at((0, *s), c) for s in strings)] if strings is not None else product(PI, repeat=cheats):
                chance = 1.0
                if strings is None:
                    for n in forced:
                        chance *= PI[n]
                lo, hi = self.v0 - sum(forced) - cheats * S0 - k * self.widen, self.v1 - sum(forced) + cheats * S0 + k * self.widen
                for scores in product(PI, repeat=h):
                    w = chance / 2
                    for n in scores:
                        w *= PI[n]
                    for e in [*range(lo - h, hi + h), *range(self.chain), FAR]:
                        mode = "T" if lo <= e + sum(scores) < hi else "U"
                        key = (c, mode, scores[:k], e + sum(scores[k:]), scores, e, forced if self.apart else None)
                        state[key] = w * (2.0**-(e + 1) if mode == "T" and self.lack else self.true(e))
        out = defaultdict(float)
        for key, w in state.items():
            if w:
                out[key[:4] + (None,)] += w
        return out

    def fall(self, state, x, l, open_, h):
        """The simulator shows the latent l for a party with the rest x. It takes a score from the pool, or a response given their sum."""
        out = defaultdict(float)
        for (c, mode, pool, v, z), w in state.items():
            n, y = at(l, c), l[0]
            if mode == "T" and open_ and pool is not None and self.forget:
                pool, v = None, v + sum(pool)
            if pool is None:
                zi = (y + c * x) % 3
                share = PHI[zi] * summed(h - 1)[(z - zi) % 3] / summed(h)[z]
                tilt = latent(x, *l) * 2.0**n / PHI[zi]
                out[c, mode, None, v - n, (z - zi) % 3] += w * share * tilt
            elif pool[0] == n:
                out[c, mode, pool[1:], v, z if z is None else (z - y - c * x) % 3] += w * latent(x, *l) / PI[n]
        return out

    def check(self, real, state):
        self.count += 1
        if real > 1e-300:
            sim = sum(state.values()) / self.Z
            self.worst = max(self.worst, real / sim if sim > 0 else float("inf"))
            return True

    def real(self, w, left, c, v, z):
        if c is None:
            return w
        table = self.rest(left, c)
        return w / 2 * (1 if v is None else sum(table.get((v, b), 0) for b in (range(3) if z is None else (z,))))

    def walk(self, stage, w, state, left, budget, ranges, c=None, v=None, z=None):
        """Stages: 0 before the challenge, 1 before the total, 2 before the end, 3 after a release, 4 after an end with none,
        5 all blocks are used up and one answer is missing, 6 the fall of that signer has closed the view."""
        if not self.check(self.real(w, left, c, v, z), state):
            return
        if budget and len(left) > 1:
            for x in set(left):
                others = list(left)
                others.remove(x)
                for l in LATENTS:
                    nxt = self.fall(state, x, l, stage in (1, 2, 3) or stage == 5 and self.pending, len(left))
                    span = lambda n: (n - S0, n + S0) if self.bound else (min(n, 0) - S0, max(n, 0) + S0)
                    less = lambda: (None if v is None else v - at(l, c), None if z is None else (z - l[0] - c * x) % 3)
                    self.walk(6 if stage == 5 else stage, w * latent(x, *l), nxt, tuple(others), budget - 1, ranges + [{e: span(at(l, e)) for e in (1, -1)}], c, *less())
        if stage == 0:
            for c in (1, -1):
                shown = {(c, m, p, r, zz): a * summed(len(left))[zz] for (d, m, p, r, _), a in state.items() if d == c for zz in range(3)}
                self.walk(1, w, shown, left, budget, ranges, c)
                if not self.gates and budget and len(left) > 1:
                    self.split(w, shown, left, budget, ranges, c)
        if stage == 1:
            by = defaultdict(dict)
            for k, a in state.items():
                by[k[3] + sum(k[2] or ())][k] = a
            for v in {a for a, _ in self.rest(left, c)}:
                self.walk(2, w, by[v], left, budget, ranges, c, v)
        if stage == 2:
            self.walk(4, w, state, left, budget, ranges, c, v)
            self.walk(5, w, state, left, budget, ranges, c, v)
        if stage in (2, 6):
            if v + sum(r[c][1] for r in ranges) >= self.v0 and v + sum(r[c][0] for r in ranges) < self.v1:
                for z in range(3):
                    self.walk(3, w, {k: a for k, a in state.items() if k[1] == "T" and k[4] == z}, left, budget, ranges, c, v, z)

    def split(self, w, state, left, budget, ranges, c):
        """With no gates: one signer scores under the other challenge, the total shows, and then it falls."""
        for x in set(left):
            others = list(left)
            others.remove(x)
            for l in LATENTS:
                for v in {a for a, _ in self.rest(tuple(others), c)}:
                    kept = {k: a * PI[at(l, -c)] for k, a in state.items() if k[3] + sum(k[2][1:]) == v and k[2][0] == at(l, c)}
                    both = sum(latent(x, y, *l[1:]) for y in range(3))  # the simulator drew the second score with no rest in hand
                    self.check(self.real(w * latent(x, *l), tuple(others), c, v, None), {k: a * latent(x, *l) / both for k, a in kept.items()})

    def run(self):
        for cheats in range(min(self.f, len(self.x) - 1) + 1):
            for left in {tuple(sorted(s)) for s in combinations(self.x, len(self.x) - cheats)}:
                for strings in product(product(PI, PI), repeat=cheats):
                    w = 1.0
                    for p, m in strings:
                        w *= PI[p] * PI[m]
                    state = {k: a * w for k, a in self.toss(cheats, strings).items()}
                    self.walk(0, w, state, left, self.f - cheats, [{1: (p - S0, p + S0), -1: (m - S0, m + S0)} for p, m in strings])
        return self


print("1. Active signers' rests, f | histories | Z | the largest ratio of real to simulated mass")
for x, f, v0 in (((0, 1, 2), 1, 3), ((1, 1, 2), 2, 4), ((1, 1, 1, 2), 2, 4), ((1, 1, 1, 1, 1), 2, 5)):
    g = Game(x, f, v0, v0 + 1, v0 + 4).run()
    print(f"   {x}, {f} | {g.count} | {g.Z:.4f} | {g.worst:.4f}", flush=True)
    assert g.worst <= g.Z * (1 + 1e-9) and g.Z > 1 and min(g.masses) > 1 - 1e-9
print("   controls at (0, 1, 2), f = 1:")
for what, change in (("the lack is not added", dict(lack=False)), ("the window is not widened", dict(widen=0)), ("the radius is chosen late", dict(bound=False)),
                     ("the pool of scores is kept after the challenge shows", dict(forget=False)), ("no gates among the active signers", dict(gates=False)),
                     ("a view that waits for a fall does not count as open", dict(pending=False))):
    g = Game((0, 1, 2), 1, 3, 4, 7, **change).run()
    print(f"   {what}: Z {g.Z:.4f}, ratio {g.worst:.4f}")
    assert g.worst > g.Z * 1.01
g = Game((0, 1, 2), 1, 3, 4, 7, bound=False, widen=S0 + 1).run()
print(f"   a late radius under a window widened by all that it can add: Z {g.Z:.4f}, ratio {g.worst:.4f}")
assert g.worst <= g.Z * (1 + 1e-9)
whole, lost = (Game((1, 1, 2), 2, 4, 5, 8, lack=False, apart=a).masses for a in (True, False))
print("   the mass of the toss with no lack, after 0, 1 and 2 early falls:", *(f"{m:.4f}" for m in whole), "| control, their scores are not kept apart:", *(f"{m:.4f}" for m in lost))
assert max(abs(m - 1) for m in whole) < 1e-9 < 1 - min(lost)

# Part 2. Images lie in Z_q, cut into cells of two values, and the value q - 1 is drawn again. A nonce is (u, a), its image u + a.
W = {-1: 1, 0: 2, 1: 1}


def views(x, q, where, cell=False):
    """The largest ratio of the masses of (cells, summed response, state of party 0) in the real game and for the simulator.
    The simulator sends under pads r0. At the fall it draws the nonce freely and sets the shown pads r to fit. With cell, it keeps r0 and fits the nonce to its cell."""
    h, real, sim = len(x), defaultdict(int), defaultdict(Fr)
    pairs, group = list(combinations(range(h), 2)), {"before": q, "after": q // 2, "none": 1}[where]
    pad = lambda r, i: sum(v if a == i else -v if b == i else 0 for (a, b), v in zip(pairs, r))
    show = lambda w, r: tuple(w[i] // 2 if where != "after" else (w[i] // 2 + pad(r, i)) % group for i in range(h))
    total = lambda k, t: sum(prod(map(W.get, z)) for z in product(W, repeat=k) if sum(z) == t)
    pads = list(product(range(group), repeat=len(pairs)))
    for r, z, a in product(pads, product(W, repeat=h), product(range(q), repeat=h)):
        w = [(z[i] - x[i] + a[i] + (pad(r, i) if where == "before" else 0)) % q for i in range(h)]
        if q - 1 not in w:
            real[show(w, r), sum(z), sum(a) % q, (z[0], a[0], r[:h - 1])] += prod(map(W.get, z))
    for t, z0 in product(range(-h, h + 1), W):
        m = W[z0] * total(h - 1, t - z0)  # the weight of the sum, times that of one response given the sum
        for a, first in product(range(q), product(range(q - 1), repeat=h - 1)):
            w = [*first, (t - sum(x) + a - sum(first)) % q]  # the simulator splits the summed image with no rest in hand
            for r0, r, a0 in product(pads if where == "after" and not cell else [None], pads, range(q)) if m and w[-1] != q - 1 else ():
                own, sent = (z0 - x[0] + a0) % q, show(w, r0 or r)
                if {"before": (own + pad(r, 0)) % q == w[0], "after": own != q - 1 and (own // 2 + pad(r, 0)) % group == sent[0], "none": own != q - 1 and (not cell or own // 2 == sent[0])}[where]:
                    sim[sent, t, a, (z0, a0, r[:h - 1])] += m
    a, b = sum(real.values()), sum(sim.values())
    return max(real[k] * b / (sim[k] * a) for k in real)


print("2. Images and cells: the largest ratio of real to simulated mass after a release and a fall")
for x, q in (((1, -1), 7), ((0, 1), 7), ((0, 1, 1), 5)):
    found, fitted = {where: views(x, q, where) for where in ("before", "after", "none")}, [views(x, q, where, True) for where in ("after", "none")]
    print(f"   rests {x}, q = {q}: pads before the cut {found['before']}; controls: pads after the cut {float(found['after']):.3f}, no pads {float(found['none']):.3f};"
          f" with the nonce fitted to its cell {float(fitted[0]):.3f}, {float(fitted[1]):.3f}")
    assert found["before"] == 1 < min(found["after"], found["none"], *fitted)
