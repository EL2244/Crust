"""One honest signer of plain Glaze beside T - 1 corrupt ones, at true sizes (specs/glaze.md, sections 3 to 9).

Real: the row, pieces, KeyCheck with an integer kappa, direction, indices, shells and radius, the padded score with its dither in
units modulo P, the exponential on chain and comb, the window, the integer nonce, its image modulo q, cells, the response, the
filter on challenges, and the verifier of the package cryptography.
Ideal: coins are dealt. A link has one value of four and no check. The toss is a seed with no commitments, and a rotation is a
Haar matrix. A leaf is the rounded direction less one mask. A block is bound, proved or used. Proofs hold just on true scores, and
corrupt signers score honestly. A challenge is one of 2^15 admissible ones times a monomial, in place of hash and steering. Rounded
normal values stand for the samplers of a nonce, and the last cell takes the value q - 1. The corrupt signers hold all pair keys
and see the seed of each pad, so responses and cells come with no masks. Values that no step of a play reads are not drawn.
Floats throughout.
"""
import importlib
import sys
from math import log
from multiprocessing import Pool
from pathlib import Path

import numba
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from scipy import fft, special

import _mldsa65 as ml
from _mldsa65 import K, L, N, Q, TAU, centre, report  # noqa: F401

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
sys.path.insert(0, str(EXPLORE))
ROWS = {(r.t, r.n): r for r in importlib.import_module("_glaze_rows").table_3()}
COMB = np.array((EXPLORE / "comb-128.txt").read_text().split(), np.int64)
P, LN2, CELL, RHO = 240 * Q * 2**13 + 1, 3 * 2**37, 8184, np.repeat([7.2, 1.475], [L, K])[:, None]
UNIT, BOUND, USED = log(2) / LN2, -1, -2
LEVELS = np.concatenate([[2.0**-78], np.arange(1, 32) / 32, 31 / 32 + np.arange(1, 32) / 1024, [1 - 2.0**-53]])

# Values at the roots exp(i pi (4k + 1) / 256), one of each conjugate pair. At each of them X^128 is i.
TW = np.exp(1j * np.pi * np.arange(128) / N)
roots = lambda x: fft.ifft((x[..., :128] + 1j * x[..., 128:]) * TW, norm="forward", overwrite_x=True)


def back(v):
    v = fft.fft(v, norm="forward") / TW
    return np.concatenate([v.real, v.imag], -1)


inner = lambda a, b: (a.real * b.real + a.imag * b.imag).sum(-1) / 128
ZETA = np.array([pow(1753, int(format(i, "08b")[::-1], 2), Q) for i in range(N)], np.int64)


@numba.njit
def _ntt(a):
    for x in a.reshape(-1, N):
        m, size = 0, 128
        while size:
            for start in range(0, N, 2 * size):
                m += 1
                for j in range(start, start + size):
                    t = ZETA[m] * x[j + size] % Q
                    x[j + size], x[j] = (x[j] - t) % Q, (x[j] + t) % Q
            size //= 2
    return a


@numba.njit
def _intt(a):
    for x in a.reshape(-1, N):
        m, size = N, 1
        while size < N:
            for start in range(0, N, 2 * size):
                m -= 1
                for j in range(start, start + size):
                    t = x[j]
                    x[j], x[j + size] = (t + x[j + size]) % Q, (Q - ZETA[m]) * ((t - x[j + size]) % Q) % Q
            size *= 2
        for j in range(N):
            x[j] = x[j] * 8347681 % Q
    return a


@numba.njit
def _times(A, y):
    y, out = _ntt(y), np.zeros((len(y), len(A), N), np.int64)
    for n in range(len(y)):
        for r in range(len(A)):
            for j in range(y.shape[1]):
                out[n, r] += A[r, j] * y[n, j]
    return _intt(out % Q)


ntt = lambda a: _ntt(np.ascontiguousarray(a % Q, np.int64))
intt = lambda a: _intt(np.ascontiguousarray(a % Q, np.int64))
times = lambda A, y: _times(A, np.ascontiguousarray(y % Q, np.int64))  # A y for a list of vectors y, with A given by its transforms
_x = np.arange(L * N).reshape(1, L, N)**3 % Q
assert (times(ml.expand_a(bytes(32)), _x) == ml.apply(ml.expand_a(bytes(32)), _x)).all()
assert np.allclose(back(roots(_x[0, 0] % 7) * roots(_x[0, 1] % 5)), ml.zmul(_x[0, 0] % 7, _x[0, 1] % 5))


def gaussian(rng, deviation, shape):
    """Discrete Gaussians on the integers."""
    x = np.arange(-int(12 * deviation) - 1, int(12 * deviation) + 2)
    mass = np.exp(-x * x / (2 * deviation**2))
    return rng.choice(x, shape, p=mass / mass.sum())


def piece(rng, factor=1.0):
    return np.array([gaussian(rng, r * factor**0.5, N) for r in RHO[:, 0]])


class Numbers:
    """The derived numbers of a row."""

    def __init__(self, t, n):
        row = self.row = ROWS[t, n]
        self.t, self.chain, self.b, self.S, self.B = t, row.chain, row.derived[2], row.derived[1] / 2**64, row.big_b
        self.var0 = np.repeat([float(v) for v in row.draw_variances], [L, K])[:, None]
        self.shown = np.repeat([row.dev1**2 / t, row.dev2**2 / t], [L, K])[:, None]  # of one response, with its cells
        self.omega2, self.level, self.window = float(row.omega2), round(row.level / 1000 / UNIT), round(3.5 / UNIT)
        self.far = (self.level + self.window // 2 + P // 2) % P

    def gamma(self, x):
        return (abs(roots(x))**2 / self.var0).sum(-2)

    def design(self, gamma):
        """Steps 1 and 2 of KeyCheck: the coefficients of kappa."""
        target = self.S * np.maximum(np.sqrt(gamma / (1 - self.omega2)), 2.0**-10)
        kappa = np.rint(back(target + 0j))
        kappa[..., 1:128] = np.clip(kappa[..., 1:128], -364, 364)
        kappa[..., 128], kappa[..., 129:] = 0, -kappa[..., 127:0:-1]
        kappa[..., 0] += np.ceil((target * (1 + 1e-9) - roots(kappa).real).max(-1)) + 1
        return kappa

    def margins(self, gamma, kappa):
        """The left sides of (K3) and (K4) over their bounds."""
        bound = lambda v: TAU * v.mean(-1) + 44.76 * v.std(-1)
        return bound(roots(kappa).real**2) / self.b**2, bound(gamma) / (self.B**2 - 0.016**2)

    def check(self, x):
        """KeyCheck: kappa and the verdict."""
        gamma = self.gamma(x)
        kappa = self.design(gamma)
        k3, k4 = self.margins(gamma, kappa)
        return kappa, (abs(kappa[..., 0]) <= 29524) & (k3 <= 1) & (k4 <= 1)

    def exponentials(self, rng, shape):
        ones = rng.geometric(0.5, shape) - 1
        return np.where(ones < self.chain, ones * LN2 + COMB[rng.integers(128, size=shape)], self.far)

    def passes(self, total):
        return (self.level <= total % P) & (total % P < self.level + self.window)


def admissible(seed, count):
    rng, out = np.random.default_rng(seed), []
    while sum(map(len, out)) < count:
        c = np.zeros((4000, N), np.int8)
        np.put_along_axis(c, rng.random((4000, N)).argsort(1)[:, :TAU], rng.choice([-1, 1], (4000, TAU)), 1)
        out.append(c[((abs(roots(c))**2 - TAU)**2).mean(1) <= 44.76**2])
    return np.concatenate(out)[:count]


LIST = admissible(1, 2**15)
LIST_AT, TURNS = roots(LIST), roots(np.concatenate([np.eye(N), -np.eye(N)]))


class Challenges:
    """One of 2^15 admissible challenges, times one of 512 monomials."""

    def __init__(self, rng, shape):
        self.place, self.turn = rng.integers(len(LIST), size=shape), rng.integers(2 * N, size=shape)

    def at_roots(self, pick=...):
        return LIST_AT[self.place[pick]] * TURNS[self.turn[pick]]

    def whole(self, pick):
        return np.rint(back(self.at_roots(pick))).astype(np.int64)


def rotation(seed):
    """The public rotation of an attempt, a Haar matrix."""
    q, r = np.linalg.qr(np.random.default_rng([*seed, 2**32, 3]).standard_normal((257, 257)))
    return q * np.sign(np.diag(r))


class Key:
    """A deal at N = T. Party 0 is honest, and its piece is its share and its rest."""

    def __init__(self, seed, t=8):
        rng, self.num, self.pieces = np.random.default_rng(seed), Numbers(t, t), []
        while len(self.pieces) < t:
            x = piece(rng)
            self.pieces += [x] if self.num.check(x)[1] else []
        total = sum(self.pieces)
        self.public = ml.Key(rng, total[:L], total[L:])
        self.honest = self.rest = self.pieces[0]
        self.kappa = self.num.check(self.rest)[0]


class Signer:
    """The honest party on many blocks at once. Arrays run over blocks and attempts, and drop names the rules that it leaves out."""

    def __init__(self, key, rng, blocks, attempts, drop=(), rotate=False):
        self.key, self.num, self.rng, self.drop, self.shape = key, key.num, rng, set(drop), (blocks, attempts)
        self.x, self.share, self.kappa = roots(key.rest), roots(key.honest[:L]), roots(key.kappa).real / key.num.S
        self.phi = 1 / self.kappa**2 / (1 + np.sqrt(1 - self.num.gamma(key.rest) / self.kappa**2))
        self.e, self.mu = rng.integers(P, size=self.shape), rng.integers(P, size=self.shape)  # its shares of E and of one mask
        self.index, self.mask = rng.integers(32, size=(2, *self.shape)), rng.integers(P, size=(blocks, 257 if rotate else 1))
        self.rotate, self.tossed, self.proved, self.listed = rotate, False, np.full(blocks, BOUND), np.zeros(blocks, np.int64)

    def toss(self, seed):
        """Pool3: shifts and rotations follow from the seed. It gives a function that reads the sent shares of links."""
        if self.tossed:
            return None
        self.tossed, self.seed = True, seed
        shifted = (self.index + np.random.default_rng([seed, 2**32, 1]).integers(32, size=self.index.shape)) % 32
        self.shell = np.where(shifted[0] < 31, shifted[0], 31 + shifted[1])
        return lambda pick: (self.mu[pick] + link_challenge(seed) * self.e[pick].astype(object)) % P

    def commit(self):
        """The radius of each attempt. It gives what its time shows: nothing, or the tries of a draw by rejection."""
        width = LEVELS[self.shell + 1] - LEVELS[self.shell]
        self.tail = 1 - LEVELS[self.shell] - width * self.rng.random(self.shape)
        return self.rng.geometric(width) if "fixed time" in self.drop else np.ones(self.shape, np.int64)

    def score(self, c, pick):
        """The sent scores of the picked attempts."""
        z = self.rng.standard_normal((len(pick[0]), 257))
        self.pick, self.c, self.a = pick, c, z / np.linalg.norm(z, axis=1, keepdims=True)
        turned = np.array([rotation([self.seed, b, k]) @ a for b, k, a in zip(*pick, self.a)]) if self.rotate else self.a
        g = np.sqrt(2 * special.gammainccinv(128.5, np.maximum(self.tail[pick], 2.0**-78)))[:, None] * turned
        self.g0, kc = roots(g[:, :N]), self.kappa * c.at_roots(pick)
        self.theta = -inner(kc, self.g0) - np.sqrt(self.num.B**2 - inner(kc, kc)) * g[:, N] - self.num.B**2 / 2
        dither = 2.0**-14 * self.rng.standard_normal(len(z)) - 2.0**-29
        self.sent = (self.e[pick] + np.rint((self.theta + dither) / UNIT).astype(np.int64)) % P
        return self.sent

    def prove(self, called, others):
        """Prove on scored attempts of distinct blocks, with the sum of the other listed scores: which calls pass, and their leaves."""
        block = self.pick[0][called]
        free = (self.proved[block] == BOUND) | ((self.proved[block] >= 0) & ("one leaf" in self.drop))
        ok = free & (called >= 0) & self.num.passes(self.sent[called] + others)
        self.proved[block[free]], self.listed[block[free]] = np.where(ok, called, USED)[free], others[free]
        return ok, (np.rint(4096 * self.a[called[ok]]).astype(np.int64) - self.mask[block[ok]]) % P

    def retire(self, blocks):
        self.proved[blocks] = USED

    def answer(self, true):
        """Answer on each proved block. Proofs of the others hold just if their listed scores are the true ones. It gives the
        released attempts with challenge, cells and response."""
        called = self.proved[self.proved >= 0]
        called = called[self.listed[self.pick[0][called]] == true[called]]
        pick, A = tuple(p[called] for p in self.pick), self.key.public.A
        n0 = np.rint(self.rng.standard_normal((len(called), L + K, N)) * np.sqrt(self.num.var0))
        pull = self.g0[called] / self.kappa - self.phi * (self.x.conj() * roots(n0) / self.num.var0).sum(1)
        y = np.rint(n0 + back(self.x * pull[:, None]) + 16 * self.rng.standard_normal(n0.shape)).astype(np.int64)
        image, c = (times(A, y[:, :L]) + y[:, L:]) % Q, self.c.whole(pick)
        shift = np.rint(back(self.share * self.c.at_roots(pick)[:, None])).astype(np.int64)
        self.proved[:] = USED
        return called, c, np.minimum(image // CELL, 1023), (y[:, :L] + shift) % Q


def link_challenge(seed):
    return int(np.random.default_rng([seed, 2**32, 2]).integers(P))


class Coalition:
    """What the corrupt parties hold: the public key with t, their pieces and their shares of the coins."""

    def __init__(self, key):
        self.num, self.pk, self.A, self.own = key.num, key.public.pk, key.public.A, sum(key.pieces[1:])
        self.image = (key.public.t - times(self.A, self.own[None, :L])[0] - self.own[L:]) % Q
        self.wider = np.concatenate([self.A, Q - ntt(self.image)[:, None]], 1)

    def scores(self, rng, signer, pick):
        """The sum of their honest scores. The dealer of coins gives them E less the share of the honest party."""
        theta = rng.normal(-self.num.B**2 / 2, self.num.B, (self.num.t - 1, len(pick[0]))).sum(0)
        return (self.num.exponentials(rng, len(theta)) - signer.e[pick] + np.rint(theta / UNIT).astype(np.int64)) % P, theta

    def shown(self, c, cells, z):
        """Nonce plus c times the share, on both parts and at the roots. The second part holds up to the width of a cell."""
        second = cells * CELL + CELL // 2 - times(self.wider, np.concatenate([z, c[:, None]], 1))
        return roots(np.concatenate([centre(z), centre(second)], 1).astype(float))

    def forges(self, second):
        return signs(self.pk, first_part(self.A, self.image, second) + self.own[:L])


def first_part(A, image, second):
    """The first part of a piece from its image and an estimate of its second part. One equation in the ring holds on each image
    of a first part. Its 256 coefficients fix the 250 least sure values, beside at most two errors of one among the others."""
    kernel = np.array([np.append(ml.solve(A[:L, :, i].T, -A[L, :, i])[0], 1) for i in range(N)]).T
    turn, guess = np.arange(N)[:, None] - np.arange(N), np.rint(second).astype(np.int64)
    test = (intt(kernel)[:, turn % N] * np.where(turn < 0, -1, 1)).transpose(1, 0, 2).reshape(N, K * N) % Q
    order = np.argsort(-abs(second - guess).ravel())
    m = _reduce(np.concatenate([test[:, order], intt((kernel * ntt(image - guess) % Q).sum(0))[:, None]], 1), 250)
    sure = np.concatenate([np.zeros((N, 1), np.int64), m[:, 250:-1], Q - m[:, 250:-1]], 1)
    place = {v: j for j, v in enumerate(sure[250].tolist())}
    for i in range(sure.shape[1]):
        j = place.get((m[250, -1] - sure[250, i]) % Q)
        if j is not None and not ((m[250:, -1] - sure[250:, i] - sure[250:, j]) % Q).any():
            error = np.zeros(K * N, np.int64)
            error[order[:250]] = centre(m[:250, -1] - sure[:250, i] - sure[:250, j])
            for x in (i, j):
                error[order[250 + (x - 1) % (K * N - 250)]] += 0 if x == 0 else 1 if x <= K * N - 250 else -1
            guess += error.reshape(K, N)
            break
    y = ntt(image - guess)
    return centre(intt(np.array([ml.solve(A[:L, :, i], y[:L, i])[0] for i in range(N)]).T))


@numba.njit
def _reduce(m, count):
    """Gauss-Jordan steps modulo q on the first columns."""
    for c in range(count):
        r = c
        while m[r, c] == 0:
            r += 1
        row, inverse, e, base = m[r].copy(), 1, Q - 2, m[r, c]
        while e:
            inverse, base, e = inverse * base % Q if e & 1 else inverse, base * base % Q, e >> 1
        m[r] = m[c]
        m[c] = row * inverse % Q
        for i in range(len(m)):
            if i != c:
                m[i] = (m[i] + (Q - m[i, c]) * m[c]) % Q
    return m


def signs(pk, s1, message=b"never approved"):
    """Whether s1 signs a message that nobody approved, for the stock verifier."""
    if abs(s1).max() > 5000:
        return False
    A, t1, mu, rng = ml.expand_a(pk[:32]), ml.unpack(pk[32:], 10).reshape(K, N), ml.message_hash(pk, message), np.random.default_rng(0)
    for _ in range(300):
        y = rng.integers(-ml.GAMMA1 + 1, ml.GAMMA1 + 1, (L, N)) // 2
        w1 = ml.high(ml.apply(A, y))
        ct, c = ml.challenge(mu, w1)
        if sig := ml.finish(A, t1, w1, ct, c, y + ml.zmul(c, s1)):
            try:
                return MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message) is None
            except InvalidSignature:
                return False
    return False


def settle(line, factor, real, rounds=100):
    """The second part of a piece is known at each root up to a factor. Its coefficients are small integers, so it is found by
    weighing the integers near each coefficient and fitting the factors in turn."""
    values = np.arange(-9, 10)
    for noise in np.linspace(0.45, 0.25, rounds):
        weight = -values**2 / (2 * RHO[-1, 0]**2) - (back(factor * line)[..., None] - values)**2 / (2 * noise**2)
        weight = np.exp(weight - weight.max(-1, keepdims=True))
        weight /= weight.sum(-1, keepdims=True)
        mean = weight @ values
        fit = (line * roots(mean).conj()).sum(0) / ((abs(roots(mean))**2).sum(0) + (weight @ values**2 - mean**2).sum())
        factor = 1 / (fit.real if real else fit)
    return back(factor * line)


def _fold(job):
    total = None
    for part in job[1]:
        got = job[0](part)
        total = got if total is None else [x + y for x, y in zip(total, got)]
    return total


def summed(work, parts):
    """The sums of work(part) over the parts, on four processes."""
    with Pool(4) as pool:
        return [sum(x) for x in zip(*pool.map(_fold, [(work, parts[i::16]) for i in range(16)], 1))]


def first_of_each(block, wanted):
    """The first wanted attempt of each block, as places in a list of attempts in rising order."""
    places = np.flatnonzero(wanted)
    return places[np.unique(block[places], return_index=True)[1]]
