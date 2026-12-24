#!/usr/bin/env python3
"""The attack on salted shares by a committer that chooses its randomness (Section D)."""
import random
from itertools import count
from math import comb, log2, pi, sqrt


def cells(lam):
    """The least D with C(2D, D) >= 2^(lam + 2)."""
    return next(d for d in count(1) if comb(2 * d, d) >= 2 ** (lam + 2))


def cost(lam, j):
    """Expected queries with j collisions, if each try makes a new partner and closes once."""
    D = cells(lam)
    return j * sqrt(pi * 2 ** (lam + 2)) + (2 * D + 1) * comb(2 * D, D) / comb(D + j, D)


def best(lam):
    return min(range(cells(lam) + 1), key=lambda j: cost(lam, j))


class Oracle:
    """A random function, sampled lazily, that counts the distinct points asked."""
    queries = 0

    def __init__(self, draw):
        self.draw, self.table = draw, {}

    def __call__(self, *point):
        if point not in self.table:
            self.table[point] = self.draw()
            Oracle.queries += 1
        return self.table[point]


class Scheme:
    """Salted shares. A polynomial is the tuple of its values at 0, ..., 2D."""

    def __init__(self, lam, W, prime, rng):
        self.lam, self.W, self.p, self.rng, self.D = lam, W, prime, rng, cells(lam)
        self.places = range(1, 2 * self.D + 1)

    def cell_oracle(self):
        return Oracle(lambda: self.rng.getrandbits(self.lam + 2))

    def session_oracle(self):
        return Oracle(lambda: tuple(sorted(self.rng.sample(self.places, self.D))))

    def through(self, points):
        """The polynomial of least degree through the pairs (x, y)."""
        def at(x):
            total = 0
            for a, y in points:
                num = den = 1
                for b, _ in points:
                    if b != a:
                        num, den = num * (x - b) % self.p, den * (a - b) % self.p
                total += y * num * pow(den, -1, self.p)
            return total % self.p
        return tuple(at(x) for x in range(2 * self.D + 1))

    def polynomial(self, v):
        coefficients = [v] + [self.rng.randrange(self.p) for _ in range(self.D)]
        return tuple(sum(c * x**i for i, c in enumerate(coefficients)) % self.p for x in range(2 * self.D + 1))

    def salt(self):
        return self.rng.getrandbits(self.lam)

    def commit(self, h, f, salts):
        return {l: h(l, salts[l], f[l]) for l in self.places}

    def bind(self, g, views):
        A = g(tuple(sum(column) % self.p for column in zip(*(f for f, _ in views))))
        return A, [{l: (salts[l], f[l]) for l in A} for f, salts in views]

    def verify(self, hs, g, cvs, v_bal, A, openings):
        if not 0 <= v_bal <= len(cvs) * self.W or len(A) != self.D or not len(hs) == len(cvs) == len(openings):
            return False
        if any(h(l, *o[l]) != cv[l] for h, cv, o in zip(hs, cvs, openings) for l in A):
            return False
        sums = [(l, sum(o[l][1] for o in openings) % self.p) for l in A]
        return g(self.through([(0, v_bal)] + sums)) == A


def attack(s, j):
    """Commits to 0 and closes as if to 1. Returns the number of queries made."""
    start, D, h = Oracle.queries, s.D, s.cell_oracle()
    f = s.polynomial(0)
    other = s.through([(0, 1)] + [(l, f[l]) for l in range(1, D + 1)])  # agrees with f on the first D cells
    salts = {l: s.salt() for l in s.places}
    other_salts = dict(salts)
    for l in range(D + 1, D + j + 1):  # a birthday search with two lists
        seen, seen_other = {}, {}
        while True:
            a, b = s.salt(), s.salt()
            y, y_other = h(l, a, f[l]), h(l, b, other[l])
            seen[y], seen_other[y_other] = a, b
            hit = y if y in seen_other else y_other if y_other in seen else None
            if hit is not None:
                salts[l], other_salts[l] = seen[hit], seen_other[hit]
                break
    cv = s.commit(h, f, salts)  # admitted with the view (f, salts), whose value is 0
    while True:
        partner_h, partner, g = s.cell_oracle(), (s.polynomial(0), {l: s.salt() for l in s.places}), s.session_oracle()
        partner_cv = s.commit(partner_h, *partner)
        A, openings = s.bind(g, [(other, other_salts), partner])
        if max(A) <= D + j:
            spent = Oracle.queries - start
            assert s.verify([h, partner_h], g, [cv, partner_cv], 1, A, openings)
            assert Oracle.queries - start == spent
            # a third commitment, with no opening, is refused
            assert not s.verify([h, partner_h, h], g, [cv, partner_cv, cv], 1, A, openings)
            return spent


lam = 128
D, j = cells(lam), best(lam)
print(f"lambda = {lam}, D = {D}: one collision takes 2^{log2(sqrt(pi * 2 ** (lam + 2))):.1f} queries")
print(f"  all {D} collisions: 2^{log2(cost(lam, D)):.1f} queries")
tries = comb(2 * D, D) / comb(D + j, D)
print(f"  {j} collisions and 2^{log2(tries):.1f} tries: 2^{log2(cost(lam, j)):.1f} queries")

RUNS = 100
print(f"\nThe attack on small instances, mean of {RUNS} runs, each ending in an accepted bundle that does not balance")
print("lambda   D   j   queries   formula   2^lambda")
for lam in (16, 20, 24):
    s = Scheme(lam, W=1, prime=2**31 - 1, rng=random.Random(lam))
    for j in (best(lam), s.D):
        mean = sum(attack(s, j) for _ in range(RUNS)) / RUNS
        print(f"{lam:6}{s.D:4}{j:4}{mean:10.0f}{cost(lam, j):10.0f}{2**lam:11}")
