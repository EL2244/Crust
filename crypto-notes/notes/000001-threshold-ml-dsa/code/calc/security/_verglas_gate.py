"""The step of Verglas that opens the scalar v of the rejection test and its tags (proofs/under-encryption.md).

Real: the ring Z_Q[Y]/(Y^16384 + 1) with Q a product of five primes (138 bits), a ternary FHE key sk under Shamir
shares, ciphertexts (b, a) with b + a sk = (Q / 769^4) m + e, MAC keys in 21 lanes, pairwise masks, each signer's own
noise, and an ML-DSA-65 key. A polynomial of ML-DSA's ring lies at the powers of Y^64.
Ideal: key generation is a dealer, and the homomorphic evaluation is a party that encrypts the right values afresh.
The dealer draws the MAC key of an honest signer, and takes that of a corrupt signer from it, as in section 3 of
proofs/under-encryption.md. The opening of w, the garbled tables and the response are left out, and the
challenge of an attempt is SampleInBall of a fresh string.

The public record holds the ML-DSA key, a digest of the run of key generation and an encryption of Gamma, the key's
autocorrelation. For each attempt the evaluation gives encryptions of the integer nonce x, of u = x s* and of E + r, as
in ideas/test-hidden/graupel.md. With e the folded autocorrelation of c, the ciphertext of v = E + r - 40 <c, u> - <e, Gamma>
is a public linear form of these. An answer of signer i holds, for each signer h, its share of Delta_h v in 21 lanes
(with the offset K_h if h = i), and then its share of v. Each value is masked, scaled to 769^4 * 2^8 and blurred by
noise of deviation 2, so the low 8 bits of a sum are guard bits. A signer takes an attempt from the evaluation by its
number, answers once for each, keys its masks on the ciphertext of v, and goes on after attempts that fail.
"""
import functools
import hashlib
import math

import numba
import numpy as np

import _mldsa65 as ml

RING, STRIDE, LANES = 16384, 64, 21
PRIMES = [151257089, 238878721, 151846913, 226951169, 279838721]
BIG = math.prod(PRIMES)
PLAIN = 769**4
WIRE = PLAIN << 8
ERROR = 2.0**13  # deviation of the error of one output of the evaluation; the ciphertext of v then has about 2^21
COL = np.array(PRIMES, dtype=np.int64)[:, None]
STEP = ml.Q * 197256 / PLAIN  # one unit of x in the nonce y


def _roots(p):
    g = next(g for g in range(2, 99) if pow(g, (p - 1) // 2, p) == p - 1)
    psi, rev = pow(g, (p - 1) // (2 * RING), p), np.zeros(RING, dtype=np.int64)
    for bit in range(14):
        rev |= ((np.arange(RING) >> bit) & 1) << (13 - bit)
    table = np.ones(RING, dtype=np.int64)
    for i in range(1, RING):
        table[i] = table[i - 1] * psi % p
    return table[rev]


ROOTS = np.array([_roots(p) for p in PRIMES])
SCALE_BACK = np.array([pow(RING, -1, p) for p in PRIMES], dtype=np.int64)


@numba.njit(inline="always")
def _product(a, b, p, over):
    t = a * b - np.int64(np.float64(a) * np.float64(b) * over) * p  # the quotient is off by at most one
    return t + p if t < 0 else t - p if t >= p else t


@numba.njit(cache=True)
def _forward(a, roots, primes):
    for r in range(a.shape[0]):
        p, m, half = primes[r], 0, a.shape[1] // 2
        over = 1.0 / p
        while half >= 1:
            for start in range(0, a.shape[1], 2 * half):
                m += 1
                for j in range(start, start + half):
                    t = _product(roots[r, m], a[r, j + half], p, over)
                    low, high = a[r, j] + t, a[r, j] - t
                    a[r, j], a[r, j + half] = low - p if low >= p else low, high + p if high < 0 else high
            half //= 2
    return a


@numba.njit(cache=True)
def _backward(a, roots, primes, last):
    for r in range(a.shape[0]):
        p, m, half = primes[r], a.shape[1], 1
        over = 1.0 / p
        while half < a.shape[1]:
            for start in range(0, a.shape[1], 2 * half):
                m -= 1
                for j in range(start, start + half):
                    low, high = a[r, j] + a[r, j + half], a[r, j + half] - a[r, j]
                    a[r, j] = low - p if low >= p else low
                    a[r, j + half] = _product(roots[r, m], high + p if high < 0 else high, p, over)
            half *= 2
        for j in range(a.shape[1]):
            a[r, j] = _product(a[r, j], last[r], p, over)
    return a


def ntt(coefficients):
    """From integers, or from residues modulo each prime, to the transform."""
    return _forward(np.broadcast_to(coefficients, (5, RING)) % COL, ROOTS, COL[:, 0])


def intt(a):
    return _backward(a.copy(), ROOTS, COL[:, 0], SCALE_BACK)


def residues(values):
    return np.array([[int(v) % p for v in values] for p in PRIMES], dtype=np.int64)


def crt(columns):
    """Integers modulo Q from residues, one for each column."""
    basis = [BIG // p * pow(BIG // p, -1, p) for p in PRIMES]
    return [sum(int(x) * b for x, b in zip(column, basis)) % BIG for column in columns.T]


def spread(values, at=0):
    out = np.zeros(RING, dtype=np.int64)
    out[at:at + STRIDE * len(values):STRIDE] = values
    return out


def monomial(size, power):
    """size Y^power, for an integer size modulo Q and any integer power."""
    out = np.zeros((5, RING), dtype=np.int64)
    out[:, power % RING] = [size * (-1) ** (power // RING) % p for p in PRIMES]
    return ntt(out)


def times(a, b):
    """A product that runs over the residues of b and leaves the other residues of a as they are."""
    out = a.copy()
    out[:len(b)] = a[:len(b)] * b % COL[:len(b)]
    return out


def weight(i, signers):
    return np.array([ml.lagrange(list(signers), 0, p)[list(signers).index(i)] for p in PRIMES], dtype=np.int64)[:, None]


def autocorrelation(c):
    e = ml.zmul(c, ml.conjugate(c))[:128].copy()
    e[0] = 1
    return e


def digest(*parts):
    return hashlib.sha256(b"".join(p.astype(np.int32).tobytes() for p in parts)).digest()


@functools.lru_cache(1)
def multipliers(tag):
    c, flip = ml.sample_in_ball(tag), lambda f: ntt(np.concatenate([f[:1], -f[:0:-1]]))
    return flip(spread(40 * c)), flip(spread(autocorrelation(c)))


def scalar_ciphertext(record, attempt):
    """The public ciphertext of v: coefficient l of Y^(-64 k) times a ciphertext is its coefficient 64 k + l."""
    cu, ce = multipliers(attempt["tag"])
    return tuple((h - cu * u % COL - ce * g % COL) % COL for h, u, g in zip(attempt["head"], attempt["u"], record["gamma"]))


def mask(me, pair_keys, signers, tag, count):
    out = [0] * count
    for j in signers:
        if j != me:
            stream = hashlib.shake_256(pair_keys[j] + tag).digest(24 * count)
            for k in range(count):
                out[k] += (1 if me < j else -1) * int.from_bytes(stream[24 * k:24 * k + 24], "little")
    return out


class Refused(Exception):
    pass


class Signer:
    """An honest signer. It holds its secret part, and loads the public record from outside."""

    def __init__(self, secret, evaluation, rng, dropped=()):
        self.secret, self.evaluation, self.rng, self.dropped, self.spent = dict(secret), evaluation, rng, dropped, set()
        self.delta = ntt(np.pad(secret["delta"], (0, RING - LANES)))
        if "whole share" in dropped:  # the stored shares keep three of their five residues
            self.secret["sk"] = secret["sk"][:3]
            self.secret["tags"] = {h: x[:3] for h, x in secret["tags"].items()}

    def load(self, record):
        if (record["pk"], record["run"]) != (self.secret["pk"], self.secret["run"]):
            raise Refused
        if "own record" not in self.dropped and digest(*record["gamma"]) != self.secret["record"]:
            raise Refused
        self.record = record

    def answer(self, signers, number):
        if number in self.spent:
            raise Refused
        self.spent.add(number)
        s = self.secret
        b, a = scalar_ciphertext(self.record, self.evaluation(number))
        tag, a = digest(b, a), a * weight(s["id"], signers) % COL
        self.offset = [int(k) for k in self.rng.integers(0, PLAIN, LANES)]  # K, which goes into the signer's tables
        values = []
        for h in signers:
            x = times(a, s["tags"][h])
            own = h == s["id"]
            lanes = crt(intt((x + b * self.delta) % COL if own else x)[:, :LANES])
            values += [v + (k * BIG // PLAIN if own else 0) for v, k in zip(lanes, self.offset)]
        x = times(a, s["sk"])
        values += crt(intt((x + b) % COL if s["id"] == signers[0] else x)[:, :1])
        out = []
        for v, m in zip(values, mask(s["id"], s["pairs"], signers, tag, len(values))):
            whole, part = divmod((v + m) % BIG * WIRE, BIG)
            out.append((whole + round(part / BIG + self.rng.normal(0, 2))) % WIRE)
        return out


class World:
    """The dealer and the evaluation. Only deal(), attempt(), evaluation() and the record reach parties."""

    def __init__(self, seed, t, n, chosen_delta=None):
        self.rng = rng = np.random.default_rng(seed)
        self.key, self.sk = ml.Key(rng), rng.integers(-1, 2, RING)
        self.sk_hat, self.count = ntt(self.sk), 0
        self.s = np.concatenate([self.key.s1, 6 * self.key.s2])
        auto = sum(ml.zmul(x, ml.conjugate(x)) for x in self.s)[:128]
        self.gamma = np.rint(20 / STEP * auto * np.array([49] + [2] * 127)).astype(np.int64)
        self.record = dict(pk=self.key.pk, run=rng.bytes(48), gamma=self.encrypt(spread(self.gamma)))
        delta = {h: rng.integers(0, 769, LANES) for h in range(1, n + 1)} | (chosen_delta or {})
        sk, tags = self.share(self.sk_hat, t, n), {h: self.share(self.sk_hat * ntt(np.pad(d, (0, RING - LANES))) % COL, t, n) for h, d in delta.items()}
        pairs = {(i, j): rng.bytes(32) for i in delta for j in delta if i < j}
        self.secrets = {i: dict(id=i, sk=sk[i], tags={h: tags[h][i] for h in delta}, delta=delta[i], pk=self.key.pk, run=self.record["run"],
                                record=digest(*self.record["gamma"]), pairs={j: pairs[min(i, j), max(i, j)] for j in delta if j != i}) for i in delta}

    def uniform(self):
        return np.array([self.rng.integers(0, p, RING) for p in PRIMES])

    def share(self, secret, t, n):
        poly = [secret] + [self.uniform() for _ in range(t - 1)]
        return {i: sum(x * i**k for k, x in enumerate(poly)) % COL for i in range(1, n + 1)}

    def encrypt(self, m):
        phase = np.broadcast_to(np.rint(self.rng.normal(0, ERROR, RING)).astype(np.int64), (5, RING)).copy()
        at = np.flatnonzero(m)
        phase[:, at] += residues([(int(v) % PLAIN * BIG + PLAIN // 2) // PLAIN for v in m[at]])
        a = self.uniform()
        return (ntt(phase) - a * self.sk_hat % COL) % COL, a

    def deal(self, i):
        return self.secrets[i]

    def evaluation(self, number):
        assert number == self.count
        return self.newest

    def attempt(self, with_nonce=False):
        """A new attempt, which is public."""
        x = np.rint(self.rng.normal(0, 86354.6 / STEP, (11, 256))).astype(np.int64)
        u = sum(ml.zmul(a, ml.conjugate(b)) for a, b in zip(x, self.s))
        head = int(self.rng.integers(0, PLAIN))
        self.truth = head, u
        self.count += 1
        self.newest = dict(number=self.count, tag=self.rng.bytes(48), head=self.encrypt(spread([head])), u=self.encrypt(spread(u)))
        if with_nonce:
            self.newest["x"] = self.encrypt(sum(spread(row, i) for i, row in enumerate(x)))
        return dict(self.newest)


def decrypt(ciphertext, sk, at):
    values = crt(intt((ciphertext[0] + ciphertext[1] * ntt(sk)) % COL)[:, at])
    return ml.centre(np.array([(v * PLAIN + BIG // 2) // BIG for v in values], dtype=np.int64), PLAIN)


def signing_key(sk, attempts):
    """With the FHE key, x and u of eleven public attempts give s: u = sum of x_i s_i*, at each root of ML-DSA's ring."""
    xs = [[decrypt(a["x"], sk, np.arange(256) * STRIDE + i) for i in range(11)] for a in attempts]
    us = [decrypt(a["u"], sk, np.arange(256) * STRIDE) for a in attempts]
    xs, us = ml.ntt(np.array(xs)), ml.ntt(np.array(us))
    found = [ml.solve(xs[:, :, j], us[:, j])[0] for j in range(256)]
    if any(f is None for f in found):
        return None
    return ml.conjugate(ml.centre(ml.intt(np.array(found).T[:5])))


def tags_fit(parties, answers):
    """For a judge: whether each opened tag is Delta_h v + K_h at the opened v, which the tables need to release z."""
    sums = [(sum(column) + 128 >> 8) % PLAIN for column in zip(*answers)]
    return sums[:-1] == [(int(d) * sums[-1] + k) % PLAIN for party in parties for d, k in zip(party.secret["delta"], party.offset)], sums[-1]


def honest_run_opens(seed, t, n, dropped=()):
    """True if the sums of one attempt's answers are the true v and its tags."""
    world = World(seed, t, n)
    signers = list(range(1, t + 1))
    parties = [Signer(world.deal(i), world.evaluation, np.random.default_rng([seed, i]), dropped) for i in signers]
    for party in parties:
        party.load(world.record)
    attempt = world.attempt()
    fit, v = tags_fit(parties, [party.answer(signers, attempt["number"]) for party in parties])
    c = ml.sample_in_ball(attempt["tag"])
    return fit and v == (world.truth[0] - 40 * int(c @ world.truth[1]) - int(autocorrelation(c) @ world.gamma)) % PLAIN
