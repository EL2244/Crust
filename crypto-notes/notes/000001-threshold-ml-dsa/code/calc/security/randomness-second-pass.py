"""Pingo and Glaze: the chance that an attempt which passed the joint test passes again on a second challenge, with its nonce and coin.

Run: python3 randomness-second-pass.py   (about a minute)
It serves the first answer of security/randomness-joint-test.md (case B: all signers are copied between Commit and Reveal).
Rows: Table 1 of specs/pingo.md, four of which serve robust Pingo, and Tables 1 and 3 of specs/glaze.md, read from the crates.
A signer scores -<k, g> - B^2/2 for its latent g and k = (kappa c, pad) of length B. So the two sums of scores are normal, and their
difference has the variance d^2, the sum of |k - k'|^2 over the signers. For an exact exponential and a window of W nats the chance is
(2 Phi(-d/2) - 2 e^-W Phi(d/2)) / (1 - e^-W).
Part 1 averages this over rests that pass the key check and over pairs of admissible challenges, and plays the test with the coin, the
rounding and the window of each specification on these pairs of sums. Rests are independent there, with normal coefficients.
Part 2 plays three rows on whole keys with integer draws, checked on all signer sets, and on latents of 257 coordinates.
Part 3 sets part 1 beside the stored run of the crate of Pingo, which steers its challenges. Its gaps lie about 1% under the model,
which moves the chance by under 0.001.
Ideal or rough: latents are exact normal vectors, challenges are random admissible ones with no steering, and the format pass is left out.
Control: the same nonce under a new coin, which passes with chance e^-level (1 - e^-W) E exp(n B^2 - d^2/2) for n scores.
"""
import importlib
import re
import sys
from itertools import combinations, count
from math import ceil, comb, exp, log, sqrt
from pathlib import Path

import numba  # noqa: F401  (the module on the key check needs it)
import numpy as np
from scipy.stats import norm

from _mldsa65 import report

CODE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CODE / "calc" / "variants"))
kc, rows = importlib.import_module("_glaze_key_check"), importlib.import_module("_glaze_rows")
numbers = lambda text: [int(x.replace("_", "")) for x in re.findall(r"(?<![a-z])\d[\d_]*", text)]
PINGO = [numbers(x) for x in re.findall(r"Row \{ t: \d[^}]*\}", (CODE / "glaze/shared/src/params.rs").read_text())]
RAMP = {tuple(r[:2]): r[2:] for r in map(numbers, re.findall(r"\n    \[\d[^\]]*\]", (CODE / "glaze/shared/src/ramp.rs").read_text()))}
COMB = np.array((CODE / "calc/variants/comb-128.txt").read_text().split(), float) * log(2) / (3 * 2**37)
STEP, KEYS, PAIRS, PASSES = log(2) / 256, 400, 50, 20000
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
roots = lambda x: np.fft.ifft(x * TWIST, norm="forward")[..., ::2]  # the values at the roots of _glaze_key_check.py
assert len(PINGO) == 10 and np.allclose(roots(np.eye(256)[1]).real, kc.COS[:, 1])


class Setting:
    def kappa(self, gamma):
        """The values of kappa at the roots: rounded on its scale, cut and lifted."""
        target = self.scale * np.sqrt(np.maximum(gamma / (1 - self.reserve), 2.0**-20))
        k = np.rint(target @ kc.COS / 128)
        k[..., 1:] = np.clip(k[..., 1:], -self.cut, self.cut)
        values = k @ kc.BACK.T
        return (values + np.ceil(np.maximum((target - values).max(-1, keepdims=True), 0)) + 1) / self.scale

    def rests(self, rng, many):
        """kappa for independent rests that pass the key check."""
        out = np.zeros((0, 128))
        while len(out) < many:
            gamma = sum(256 * v / V * rng.standard_gamma(n, (many, 128)) for v, V, n in zip(self.rest, self.V, (self.fmt.l, self.fmt.k)))
            out = np.vstack([out, self.kappa(gamma[self.passes(gamma)])])
        return out[:many]


class Pingo(Setting):
    fmt, window, scale, cut = rows.F65, 6.0, 2**14 / STEP, 2**18

    def __init__(self, t, n, f, active, dev1, dev2, b, level, chain):
        self.name, self.n, self.signers, self.B, self.chain = f"Pingo, {t} of {n}, {active} active", n, active, b / 1e4, chain
        self.level = ceil(level / 100 / STEP) * STEP
        self.V, self.low, self.high = (dev1**2 // active, dev2**2 // active - 5592406), ceil(level / 100 / STEP), ceil((level / 100 + 6) / STEP)
        self.reserve = max(32 * 1183**2 / self.V[0], 1200**2 / self.V[1])
        self.size, *v = RAMP[n, active]
        self.piece, self.noise, self.beta = v[:2], v[2:4], [x / 2**20 for x in v[4:4 + self.size]]
        g, s = n - active + 1, self.size
        left = lambda k: 1 / k - sum(x * comb(k - 1, a) * comb(g - k, s - 1 - a) for a, x in enumerate(self.beta))
        one = sum(comb(active - 1, k - 1) * comb(n - active, g - k) * left(k)**2 for k in range(1, min(g, active) + 1))
        two = sum(comb(active - 1, a) * comb(n - active, s - 1 - a) * x * x for a, x in enumerate(self.beta))
        self.rest = [(one * p + two * u) / 2**20 for p, u in zip(self.piece, self.noise)]

    def passes(self, gamma):
        square = self.kappa(gamma)**2
        return 49 * square.mean(-1) + 44.76 * square.std(-1) <= self.B**2

    def coin(self, rng, m):
        """256 J2 + 16 J1 + J0 in steps: a geometric value, out of reach once the chain is all ones."""
        e = np.floor(rng.exponential(size=m) / STEP)
        return np.where(e < 256 * self.chain, e, np.inf)

    def test(self, rng, total, coin):
        """Each signer rounds its score up or down, with chances that keep the mean of e^score. The parts below a step are uniform given their sum."""
        part = rng.random((self.signers, len(total)))
        part[0] = (total / STEP - part[1:].sum(0)) % 1
        up = rng.random(part.shape) < np.expm1(STEP * part) / np.expm1(STEP)
        v = np.rint(total / STEP + (up - part).sum(0)) + coin
        return (self.low <= v) & (v < self.high)

    def key(self, rng):
        """kappa for the active set 0, 1, ... of a whole key that passes on all sets, and the mean square of its rests."""
        draw = lambda v: np.rint(rng.standard_normal((11, 256)) * np.sqrt(np.repeat(v, [5, 6]))[:, None]) / 2**10
        holders, groups = (list(map(set, combinations(range(self.n), k))) for k in (self.n - self.signers + 1, self.size))
        places = [(i, set(A)) for A in combinations(range(self.n), self.signers) for i in A]
        weight = lambda i, A, G: self.beta[len(G & A) - 1] if i in G else 0
        inside = np.array([[G <= U for U in holders] for G in groups], float)
        B = np.array([[weight(i, A, G) for G in groups] for i, A in places])
        M = np.hstack([np.array([[(i in U) / len(U & A) for U in holders] for i, A in places]) - B @ inside, -B])
        while True:
            x = np.einsum("pd,dlz->plz", M, roots(np.array([draw(self.piece) for _ in holders] + [draw(self.noise) for _ in groups])), optimize=True)
            gamma = (abs(x)**2 / np.repeat(self.V, [5, 6])[:, None]).sum(1)
            if self.passes(gamma).all():
                yield self.kappa(gamma[:self.signers]), (abs(x[:, 5:])**2).mean() / 256


class Glaze(Setting):
    window, cut = 3.5, kc.CUT

    def __init__(self, row):
        self.row, self.name, self.fmt, self.signers, self.B = row, f"Glaze, {row.name}, {row.bits} bits", row.fmt, row.signers, row.big_b
        self.V, self.reserve, self.scale, self.level = [float(v) for v in row.draw_variances], float(row.omega2), row.derived[1] / 2**64, row.level / 1000
        self.rest = [d * d for d in kc.deviations(row, kc.variance(row))]

    def passes(self, gamma):
        return kc.both(kc.check(gamma, self.row)) <= self.B**2

    def coin(self, rng, m):
        ones = rng.geometric(0.5, m) - 1
        return np.where(ones < self.row.chain, ones * log(2) + COMB[rng.integers(128, size=m)], np.inf)

    def test(self, rng, total, coin):
        v = total + sqrt(self.signers) * 2**-14 * rng.standard_normal(len(total)) + coin - self.level
        return (0 <= v) & (v < self.window)

    def key(self, rng):
        while True:
            x = roots(np.array([np.vstack([kc.gaussian(rng, v, n) for v, n in zip(self.rest, (5, 6))]) for _ in range(self.signers)], float))
            gamma = (abs(x)**2 / np.repeat(self.V, [5, 6])[:, None]).sum(1)
            if self.passes(gamma).all():
                yield self.kappa(gamma), (abs(x[:, 5:])**2).mean() / 256


def challenges(fmt, many=1 << 15):
    rng, c = np.random.default_rng(1), np.zeros((2 * many, 256))
    np.put_along_axis(c, rng.random(c.shape).argpartition(fmt.tau, axis=1)[:, :fmt.tau], rng.choice([-1.0, 1.0], (len(c), fmt.tau)), 1)
    c = roots(c)
    return c[(abs(c)**2).std(1) <= fmt.spread][:many]


POOL = {f.name: challenges(f) for f in (rows.F65, rows.F87)}
pad = lambda s, square, c: np.sqrt(s.B**2 - square @ (abs(c)**2).T / 128)
chance = lambda s, d: (2 * norm.cdf(-d / 2) - 2 * exp(-s.window) * norm.cdf(d / 2)) / (1 - exp(-s.window))


def gaps(s, rng, kappa, many):
    """d for that many pairs of challenges, and the mean share of B^2 that kappa c takes."""
    c, e = POOL[s.fmt.name][rng.integers(len(POOL[s.fmt.name]), size=(2, many))]
    square = kappa**2
    one, two = pad(s, square, c), pad(s, square, e)
    return np.sqrt((square @ (abs(c - e)**2).T / 128 + (one - two)**2).sum(0)), 1 - (one**2).mean() / s.B**2


def play(s, rng, sums, size):
    """The shares of first passes that pass again, on the old coin and on a new one. sums(m) gives m pairs of sums of scores."""
    first, again, fresh = 0, 0, 0
    while first < PASSES:
        one, two = sums(size)
        coin = s.coin(rng, len(one))
        ok = np.flatnonzero(s.test(rng, one, coin))[:PASSES - first]
        first, again = first + len(ok), again + s.test(rng, two[ok], coin[ok]).sum()
        fresh += s.test(rng, two[ok], s.coin(rng, len(ok))).sum()
    return again / PASSES, fresh / PASSES


error = lambda p: sqrt(p * (1 - p) / PASSES)
print(f"1. row | share of B^2 in kappa c | chance over {KEYS} sets of rests, within 0.0002 | played, of {PASSES:,} first passes | control, a new coin: chance; played")
found, seeds = {}, count(10)
for title, table in (("Pingo", [Pingo(*r) for r in PINGO]), ("Glaze, Table 1", [Glaze(r) for r in rows.table_3()]),
                     ("Glaze, Table 3", [Glaze(r) for r in rows.TABLE_3B + rows.TABLE_3E])):
    for s in table:
        rng = np.random.default_rng(next(seeds))
        d, share = zip(*(gaps(s, rng, s.rests(rng, s.signers), PAIRS) for _ in range(KEYS)))
        d = np.array(d)
        mean, dev = chance(s, d).mean(), chance(s, d).mean(1).std() / sqrt(KEYS)
        new = exp(-s.level) * (1 - exp(-s.window)) * np.exp(s.signers * s.B**2 - d**2 / 2).mean()

        def sums(m):
            gap, (u, w) = d.ravel()[rng.integers(d.size, size=m)], rng.standard_normal((2, m))
            centre = u * np.sqrt(s.signers * s.B**2 - gap**2 / 4) - s.signers * s.B**2 / 2
            return centre + w * gap / 2, centre - w * gap / 2
        again, fresh = play(s, rng, sums, 50000)
        print(f"   {s.name} | {np.mean(share):.2f} | {mean:.3f} | {again:.3f} +- {error(again):.3f} | {new:.4f}; {fresh:.4f} +- {error(fresh):.4f}", flush=True)
        assert dev < 0.0002 and abs(again - mean) < 4 * error(mean) < mean - fresh and abs(fresh - new) < 4 * error(new)
        found.setdefault(title, []).append((mean, new, s, np.sqrt((d**2).mean(1))))
for title, got in found.items():
    print(f"   {title}: {min(x[0] for x in got):.2f} to {max(x[0] for x in got):.2f}; under a new coin {min(x[1] for x in got):.3f} to {max(x[1] for x in got):.2f}")

print(f"2. whole keys and latents, {PASSES:,} first passes with a new key for each 4,000 attempts")
for title, at in (("Pingo", 0), ("Pingo", 5), ("Glaze, Table 1", 8)):
    mean, _, s, _ = found[title][at]
    rng, squares = np.random.default_rng(next(seeds)), []
    keys = s.key(rng)

    def sums(m):
        kappa, square = next(keys)
        squares.append(square)
        c = POOL[s.fmt.name][rng.integers(len(POOL[s.fmt.name]), size=(2, m))]
        total = np.zeros((2, m))
        for k in kappa:
            g = rng.standard_normal((m, 257))
            total -= (k * c * roots(g[:, :256]).conj()).real.sum(-1) / 128 + np.sqrt(s.B**2 - abs(c)**2 @ k**2 / 128) * g[:, 256] + s.B**2 / 2
        return total
    again, fresh = play(s, rng, sums, 4000)
    assert abs(np.mean(squares) / s.rest[1] - 1) < 0.02  # the variance of a rest in part 1 is that of whole keys
    near = lambda p: abs(p - mean) < 4 * error(mean)
    report("event", f"{s.name}, {len(squares)} keys: {again:.3f} +- {error(again):.3f} pass again, part 1 gives {mean:.3f}", near(again), ("agree", "differ"))
    report("control", f"the same nonces under a new coin: {fresh:.3f} +- {error(fresh):.3f}", near(fresh), ("agree", "differ"))

print("3. code/glaze/shared/runs/second-pass.txt: the share of passes that pass on the other message too, and the gap d")
for line in (CODE / "glaze/shared/runs/second-pass.txt").read_text().splitlines()[2:]:
    name, coins, attempts, passes, gap, control = line.split(" | ")
    mean, _, s, d = next(x for x in found["Pingo"] if x[2].name == "Pingo, " + name)
    one, two, both = map(int, passes.split(", "))
    share, wide = 2 * both / (one + two), sqrt((1 - mean) / (one + two))
    off = lambda n: sqrt(d.mean()**2 / (2 * int(n)) + d.var() / 16)  # 16 keys
    near = lambda x, n: abs(float(x) - d.mean()) < 4 * off(n)
    report("event", f"{name}, coins by the {coins}: {share:.3f} +- {wide:.3f} against {mean:.3f}; gap {gap} +- {off(attempts):.4f} against {d.mean():.4f}",
           abs(share - mean) < 4 * wide and near(gap, attempts), ("agree", "differ"))
    report("control", f"the first message again: gap {control.split(', ')[1]}", near(*control.split(", ")[::-1]), ("agree", "differ"))
