"""Shaped nonces: a run, the refusals, and the identity behind the test."""
import json
import unittest
from dataclasses import replace
from fractions import Fraction

import numpy as np

import core
import keygen
import shaped
from demo import stock_verifies
from honest import World
from suites import BOUND, SUITES, params, suite_of
from vectors import FOLDER, drawn


def row(name="shaped-65", T=2, N=3): return params(suite_of(SUITES[name].byte + BOUND), T, N)


def clauses():
    """The inputs of the crate's test on the clauses of the key check: the check, two shares and the rows."""
    P = row("shaped-65", 2, 2)
    line = next(c for c in map(json.loads, (FOLDER / "shaped.jsonl").read_text().splitlines()) if "key" in c)
    s = core.scale(P, drawn(line["share"], P.n1 + P.n2))
    def check(s, nb, shape): return bool(shaped.key_check(replace(P, shape=shape), replace(P.places[0], nb=nb), s))
    return check, s, 0 * s, lambda order, b2: (order, b2, P.shape[2], 2**60, 2**60), P.shape


class Shaped(unittest.TestCase):
    def test_a_run_verifies(self):
        world = World(b"shaped")
        seeds, data = world.make_key(row())
        sig = world.sign({i: keygen.recover(seeds[i], world.description, data) for i in (1, 3)}, b"", b"m")
        self.assertTrue(stock_verifies(65, keygen.check(data).pk, b"", b"m", sig))
        self.assertFalse(stock_verifies(65, keygen.check(data).pk, b"", b"n", sig))

    def test_the_option_is_required(self):
        self.assertIsNone(suite_of(15))
        self.assertIsNotNone(suite_of(15 + BOUND))

    def test_rounding_has_mean_zero(self):
        P, rng = row("shaped-65", 3, 5), np.random.default_rng(3)
        u = rng.integers(-38, 39, P.n1 + P.n2)
        s, y0, a = core.scale(P, u), rng.integers(-9000, 9000, len(u)), rng.integers(-9, 10, 256)
        gram = shaped.gram_of(P, s)
        moved = sum(shaped.shape(P, s, gram, P.shape[2] << 70, y0, a, np.full(len(u), d))[0] - y0 for d in range(P.L))
        self.assertGreater(P.L, 1)
        self.assertTrue(np.array_equal(moved, core.times(a, u)))

    def test_digits_are_in_range(self):
        d = shaped.dither(bytes(32), bytes(64), 6, 2816)
        self.assertEqual((len(d), d.min(), d.max()), (2816, 0, 5))

    def test_a_peaked_share_is_refused(self):
        P, rng = row(), np.random.default_rng(1)
        s = core.scale(P, rng.integers(-9, 10, P.n1 + P.n2))
        self.assertTrue(shaped.key_check(P, P.places[0], s))
        s[P.n1:P.n1 + 120] = 36
        self.assertFalse(shaped.key_check(P, P.places[0], s))

    def test_each_clause_of_the_key_check_refuses_alone(self):
        check, s, zero, wide, shape = clauses()
        order, b2, ln_m, mean, worst = shape
        passed = [(s, 5, shape), (s, 5, wide(order, 116)), (s, 5, wide(order, b2)), (zero, 5, wide(1000, b2))]
        refused = [(s, 4, shape), (s, 5, wide(order, 117)), (s, 5, wide(500, b2)), (zero, 5, wide(2000, b2)),
                   *[(s, 5, (order, b2, ln_m, *x)) for x in ((-2**40, worst), (mean, mean), (mean, -2**60))]]
        self.assertEqual([check(*x) for x in passed + refused], [True] * 4 + [False] * 7)

    def test_the_exponent_is_the_ratio_of_the_proof(self):
        P, rng = row("shaped-65", 3, 5), np.random.default_rng(2)
        V, Z, b2, n1 = P.places[0].V, P.places[0].Z, P.shape[1], P.n1
        u = rng.integers(-38, 39, P.n1 + P.n2)
        s, y0, a = core.scale(P, u), rng.integers(-9000, 9000, len(u)), rng.integers(-9, 10, 256)
        c, gram = np.sign(rng.integers(-1, 2, 256)), shaped.gram_of(P, s)
        y, ahead = shaped.shape(P, s, gram, P.shape[2] << 70, y0, a, rng.integers(0, P.L, len(u)))
        norm = lambda x, den: Fraction(core.dot(x[:n1], x[:n1]) + 32 * core.dot(x[n1:], x[n1:]), 32 * V * den**2)
        g = sum((1 + 31 * (l >= P.dsa.l)) * core.times(core.conj(f), v) for l, (f, v) in enumerate(zip(u.reshape(-1, 256), y.reshape(-1, 256))))
        m = core.big(g) * (2 * P.L * b2 * 2**20) // Z
        m = m - shaped.wide(gram, m) * (2 * b2) // Z
        n = core.big(a) * 2**20 - m
        moved = np.concatenate([shaped.wide(n, f) for f in u.reshape(-1, 256)])
        minus = (norm(P.L * y + core.times(c, u), P.L) - norm(y0, 1) + norm(moved, P.L * 2**20)) / 2 + Fraction(core.dot(n, n) - 2**40 * core.dot(a, a), 2**41 * b2)
        self.assertTrue(0 <= shaped.exponent(P, c, s, y, ahead) - minus * (Z << shaped.shift(P)) < 1)

    def test_a_huge_exponent_rejects(self):
        P = row()
        s, y, c = np.ones(P.n1 + P.n2, np.int64) * 4, np.zeros(P.n1 + P.n2, np.int64), np.zeros(256, np.int64)
        self.assertFalse(shaped.accept(P, c, s, y, 2**70, [0] * 70))
        self.assertTrue(shaped.accept(P, c, s, y, 2**60, [0] * 70))


if __name__ == "__main__":
    unittest.main()
