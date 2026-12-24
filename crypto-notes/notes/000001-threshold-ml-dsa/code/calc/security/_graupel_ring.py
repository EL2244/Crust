"""The ring of Graupel's opening key and the samplers, in compiled kernels, for the plays on _graupel.py.

All steps are exact and give the values of the program in graupel/core/reference, whose hash functions, encodings,
constants and FIPS 204 parts are loaded here. Ring(60) is R2 of specs/graupel.md, section 4. Ring(10), Ring(6) and
Ring(1) keep only zeta_11, only zeta_7 or neither, on the same primes, for plays that solve for all of the opening key.
Nothing here is constant-time.
"""
import hashlib
import importlib
import sys
from pathlib import Path

import Cryptodome  # noqa: F401 (the reference program needs it)
import mpmath  # noqa: F401
import numpy as np
from numba import njit

CODE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CODE / "graupel/core/reference"))
params, hashes, mldsa, ring, block, samplers, table = (
    importlib.import_module(name) for name in ("params", "hashes", "mldsa", "ring", "block", "samplers", "table"))
P, P4, q, QS, Q, QP = params.P, params.P4, params.q, params.QS, params.Q, params.QP
G, PRF, Hash, uniform = hashes.G, hashes.PRF, hashes.Hash, table.uniform_np
CHAIN, LOCK = list(range(6)), list(range(6)) + [29, 30]
MODS = np.array(QS[:6], dtype=np.int64).reshape(6, 1, 1)


@njit(cache=True, inline="always")
def _red(x, p, inv):
    r = x - np.int64(np.float64(x) * inv) * p
    if r < 0:
        r += p
    elif r >= p:
        r -= p
    return r


@njit(cache=True)
def _ntt(x, p, zetas):
    inv = 1.0 / p
    for row in range(x.shape[0]):
        m, ln = 0, 128
        while ln >= 1:
            for s in range(0, 256, 2 * ln):
                m += 1
                z = zetas[m]
                for j in range(s, s + ln):
                    t = _red(z * x[row, j + ln], p, inv)
                    a = x[row, j]
                    x[row, j] = a + t - p if a + t >= p else a + t
                    x[row, j + ln] = a - t + p if a < t else a - t
            ln //= 2


@njit(cache=True)
def _intt(x, p, zetas, f):
    inv = 1.0 / p
    for row in range(x.shape[0]):
        m, ln = 256, 1
        while ln < 256:
            for s in range(0, 256, 2 * ln):
                m -= 1
                z = p - zetas[m]
                for j in range(s, s + ln):
                    a, b = x[row, j], x[row, j + ln]
                    x[row, j] = a + b - p if a + b >= p else a + b
                    x[row, j + ln] = _red(z * (a - b + p if a < b else a - b), p, inv)
            ln *= 2
        for j in range(256):
            x[row, j] = _red(x[row, j] * f, p, inv)


@njit(cache=True)
def _mix(x, M, outer, inner, p):
    """Applies the matrix M along the middle axis of x, read as (outer, len(M), inner, 256)."""
    n, inv = M.shape[0], 1.0 / p
    if n == 1:
        return
    acc = np.zeros((n, 256), dtype=np.int64)
    for o in range(outer):
        for i in range(inner):
            acc[:] = 0
            for a in range(n):
                for b in range(n):
                    w, row = M[a, b], (o * n + b) * inner + i
                    for t in range(256):
                        acc[a, t] += w * x[row, t]
            for a in range(n):
                row = (o * n + a) * inner + i
                for t in range(256):
                    x[row, t] = _red(acc[a, t], p, inv)


@njit(cache=True)
def _mul(a, b, mods):
    out = np.empty_like(a)
    for k in range(a.shape[0]):
        p, inv = mods[k], 1.0 / mods[k]
        for t in range(a.shape[1]):
            out[k, t] = _red(a[k, t] * b[k, t], p, inv)
    return out


@njit(cache=True)
def _radix(res, mods, invs):
    """Mixed-radix digits: the value is d0 + p0 (d1 + p1 (d2 + ...)). invs[i, j] is the inverse of p_j modulo p_i."""
    out = np.empty_like(res)
    for t in range(res.shape[1]):
        for i in range(res.shape[0]):
            p, inv, x = mods[i], 1.0 / mods[i], res[i, t]
            for j in range(i):
                x = _red((x - out[j, t] % p + p) * invs[i, j], p, inv)
            out[i, t] = x
    return out


@njit(cache=True)
def _lift(d, half, w1, w2, whole, mods):
    """The centred value of three mixed-radix digits, modulo each of mods."""
    out = np.empty((len(mods), d.shape[1]), dtype=np.int64)
    for t in range(d.shape[1]):
        a, b, c = d[0, t], d[1, t], d[2, t]
        over = c > half[2] or (c == half[2] and (b > half[1] or (b == half[1] and a > half[0])))
        for k in range(len(mods)):
            p = mods[k]
            out[k, t] = _red(a + b * w1[k] + c * w2[k] + (p - whole[k] if over else 0), p, 1.0 / p)
    return out


@njit(cache=True)
def _pack(v, bits):
    out = np.zeros((len(v) * bits + 7) // 8 + 8, dtype=np.uint8)
    acc, have, at = np.uint64(0), 0, 0
    for x in v:
        acc |= np.uint64(x) << np.uint64(have)
        have += bits
        while have >= 8:
            out[at] = np.uint8(acc & np.uint64(255))
            acc >>= np.uint64(8)
            have -= 8
            at += 1
    out[at] = np.uint8(acc)
    return out[:(len(v) * bits + 7) // 8]


def pack(v, M):
    """A vector of values below M (section 2), for M below 2^56."""
    v = np.ascontiguousarray(np.asarray(v, dtype=np.int64).ravel())
    assert v.size == 0 or (0 <= int(v.min()) and int(v.max()) < M)
    return _pack(v, hashes.nbits(M)).tobytes()


unpack = table.unpack_np


def pack_q(a):
    return b"".join(pack(a[k], QS[k]) for k in range(6))


def _radix_tables(primes):
    mods = np.array([QS[i] for i in primes], dtype=np.int64)
    return mods, np.array([[pow(int(b), -1, int(a)) if a != b else 0 for b in mods] for a in mods], dtype=np.int64)


_R6, _R2 = _radix_tables(CHAIN), _radix_tables([29, 30])
_R3 = [_radix_tables(range(3 * g, 3 * g + 3)) for g in range(2)]


def crt(res):
    """Residues (6, n) at the primes of Q give n integers in [0, Q)."""
    d = _radix(np.ascontiguousarray(res.reshape(6, -1)), *_R6)
    pair = [(d[k] + QS[k] * d[k + 1]).astype(object) for k in (0, 2, 4)]
    return pair[0] + QS[0] * QS[1] * (pair[1] + QS[2] * QS[3] * pair[2])


def rns(values):
    """Integers give their residues (6, n)."""
    v = np.asarray(values, dtype=object).ravel()
    return np.array([(v % p).astype(np.int64) for p in QS[:6]])


def centred(x, M):
    x = np.asarray(x) % M
    return np.where(x > M // 2, x - M, x)


class Ring:
    """Elements are arrays (primes, components, 256). The unit has 1 at X^0 of each component."""

    def __init__(self, components=60):
        self.c, self.n = components, 256 * components
        self.b7, self.b11 = {60: (6, 10), 10: (1, 10), 6: (6, 1), 1: (1, 1)}[components]
        self.at = {}
        for i in LOCK:
            k, one = ring.ctx(i), np.ones((1, 1), dtype=np.int64)
            sign = 1 if components == 60 else -1  # with one root alone the basis is negated, so that it sums to 1
            m = [np.array(x, dtype=np.int64) * sign % k.q for x in (k.M7, k.M7i, k.M11, k.M11i)]
            m = (m[:2] if self.b7 > 1 else [one, one]) + (m[2:] if self.b11 > 1 else [one, one])
            self.at[i] = (k.q, k.zetas, pow(256, -1, k.q), *m)

    def ev1(self, a, i):
        p, zetas, _, m7, _, m11, _ = self.at[i]
        x = np.ascontiguousarray(np.asarray(a, dtype=np.int64).reshape(self.c, 256) % p)
        _ntt(x, p, zetas)
        _mix(x, m11, self.b7, 1, p)
        _mix(x, m7, 1, self.b11, p)
        return x

    def co1(self, e, i):
        p, zetas, f, _, m7, _, m11 = self.at[i]
        x = np.array(e, dtype=np.int64).reshape(self.c, 256)
        _mix(x, m7, 1, self.b11, p)
        _mix(x, m11, self.b7, 1, p)
        _intt(x, p, zetas, f)
        return x

    def ev(self, a, primes=CHAIN):
        """Coefficients, as residues (primes, components, 256) or as small integers (components, 256), to evaluation form."""
        a = np.asarray(a)
        return np.array([self.ev1(a[k] if a.ndim == 3 else a, i) for k, i in enumerate(primes)])

    def co(self, e, primes=CHAIN):
        return np.array([self.co1(e[k], i) for k, i in enumerate(primes)])

    def mul(self, a, b, primes=CHAIN):
        """The product in evaluation form."""
        a, b = np.broadcast_arrays(a, b)
        flat = lambda x: np.ascontiguousarray(x).reshape(len(primes), -1)
        return _mul(flat(a), flat(b), np.array([QS[i] for i in primes], dtype=np.int64)).reshape(a.shape)

    def inverse(self, e):
        """The inverse in evaluation form at the primes of Q, with 0 where the entry is 0."""
        out, base = np.ones_like(e), e % MODS
        for bit in range(28):
            on = np.array([(p - 2) >> bit & 1 for p in QS[:6]]).reshape(6, 1, 1)
            out = np.where(on, self.mul(out, base), out)
            base = self.mul(base, base)
        return out

    def poly(self, a):
        """An element of R, in evaluation form (6, 1, 256)."""
        out = np.empty((6, 1, 256), dtype=np.int64)
        for i in CHAIN:
            out[i] = np.asarray(a, dtype=np.int64).reshape(1, 256) % QS[i]
            _ntt(out[i], QS[i], self.at[i][1])
        return out

    def ntt_rows(self, a, i):
        x = np.ascontiguousarray(np.asarray(a, dtype=np.int64).reshape(-1, 256) % QS[i])
        _ntt(x, QS[i], self.at[i][1])
        return x.reshape(np.shape(a))

    def intt_rows(self, a, i):
        x = np.array(a, dtype=np.int64).reshape(-1, 256)
        _intt(x, QS[i], self.at[i][1], self.at[i][2])
        return x.reshape(np.shape(a))

    def digits(self, ct):
        """d[h][g] of Switch (section 9.3), in evaluation form at the primes of Q Q'."""
        mods, out = np.array([QS[i] for i in LOCK], dtype=np.int64), {}
        for h in range(2):
            co = self.co(ct[h]).reshape(6, -1)
            for g in range(2):
                a, b, c = QS[3 * g:3 * g + 3]
                half = np.array([a * b * c // 2 % a, a * b * c // 2 // a % b, a * b * c // 2 // (a * b)])
                w = [np.array([x % int(p) for p in mods], dtype=np.int64) for x in (a, a * b, a * b * c)]
                d = _lift(_radix(np.ascontiguousarray(co[3 * g:3 * g + 3]), *_R3[g]), half, *w, mods)
                out[h, g] = self.ev(d.reshape(8, self.c, 256), LOCK)
        return out

    def switch(self, j, d, rows, remainder=None):
        """Switch_j on the digits d. remainder(y29, y30) stands for y mod Q', centred, unless a build takes another."""
        mods, out = np.array([QS[i] for i in LOCK], dtype=np.int64).reshape(8, 1, 1), []
        for s in range(2):
            y = sum(self.mul(d[h, g], rows[4 * j + 2 * h + g][s], LOCK) for h in range(2) for g in range(2)) % mods
            y = self.co(y, LOCK)
            r = (remainder or centred_remainder)(y[6], y[7])
            back = np.array([pow(QP, -1, p) for p in QS[:6]]).reshape(6, 1, 1)
            out.append(self.ev(self.mul((y[:6] - r) % MODS, back)))
        return tuple(out)


def centred_remainder(y29, y30):
    d = _radix(np.array([y29.ravel(), y30.ravel()]), *_R2)
    return centred(d[0] + QS[29] * d[1], QP).reshape(y29.shape)


# Section 10.
_HI = np.array([t >> 64 for t in samplers.TAIL], dtype=np.uint64)
_LO = np.array([t & (2**64 - 1) for t in samplers.TAIL], dtype=np.uint64)


@njit(cache=True)
def _chain(words, w, hi, lo):
    out = np.zeros(len(words) // (2 * len(w)), dtype=np.int64)
    for n in range(len(out)):
        for i in range(len(w)):
            a, b = words[2 * (n * len(w) + i)], words[2 * (n * len(w) + i) + 1]
            xl, xh = (a >> np.uint64(1)) | (b << np.uint64(63)), b >> np.uint64(1)
            left, right = 0, len(hi)
            while left < right:
                k = (left + right) // 2
                if hi[k] > xh or (hi[k] == xh and lo[k] > xl):
                    left = k + 1
                else:
                    right = k
            out[n] += -left * w[i] if a & np.uint64(1) else left * w[i]
    return out


def chain(stream, weights, n):
    """n sums of draws of Gauss under the given weights, each below 2^63."""
    words = np.frombuffer(stream.read(16 * len(weights) * n), dtype="<u8")
    return _chain(words, np.array(weights, dtype=np.int64), _HI, _LO)


def noisy(stream, use, y):
    """Noisy of section 10 on integers y in [0, Q)."""
    _, k, _, M = params.NOISY[use]
    y = np.asarray(y, dtype=object)
    noise = chain(stream, samplers.noisy_weights(use), len(y))
    return ((((y * (M << k)) // Q + noise.astype(object) + (1 << (k - 1))) >> k) % M).astype(np.int64)


def dealer_chain(stream, kind, n):
    """Chain of Appendix B at the centre 0."""
    w, k = params.CHAIN[kind]
    return (chain(stream, samplers.noisy_weights("y")[:19] + [w], n) + (1 << (k - 1))) >> k


# FIPS 204's transform and section 11.
def ntt_q(a):
    x = np.ascontiguousarray(np.asarray(a, dtype=np.int64).reshape(-1, 256) % q)
    _ntt(x, q, mldsa.ZETAS)
    return x.reshape(np.shape(a))


def intt_q(a):
    x = np.array(a, dtype=np.int64).reshape(-1, 256) % q
    _intt(x, q, mldsa.ZETAS, pow(256, -1, q))
    return x.reshape(np.shape(a))


def times_a(a_hat, y):
    """A y mod q, for y of shape (5, 256)."""
    return intt_q((a_hat * ntt_q(y)[None] % q).sum(axis=1) % q)


@njit(cache=True)
def _scores(w, r0, r1, margin):
    out = np.zeros(len(r0) * len(r1), dtype=np.int64)
    for hi in range(len(r1)):
        base = w + r1[hi]
        for lo in range(len(r0)):
            s = np.int32(0)
            for t in range(len(w)):
                e = margin - 512 + abs(((base[t] + r0[lo, t] + 512) & 1023) - 512)
                e = e if e > 0 else 0
                s += np.int32(e * e)
            out[hi * len(r0) + lo] = s
    return out


class Picker(samplers.Picker):
    def scores(self, w):
        return _scores(np.asarray(w, dtype=np.int32), self.R0, self.R1, np.int32(params.TUNED["pick_margin"]))

    def pick(self, mu, w):
        """Pick of section 11: (k, w1, c~, c), or None."""
        for k in np.argsort(self.scores(w), kind="stable")[:params.TRIED].tolist():
            p = (np.asarray(w, dtype=np.int64) + self.R0[k % 512] + self.R1[k // 512]) % params.W_MOD
            w1 = (((p + 512) % params.W_MOD) // 1024).reshape(6, 256)
            tilde = mldsa.H(mu + pack(w1, 16), 48)
            c = mldsa.sample_in_ball(tilde)
            if samplers.Filters(c):
                return k, w1, tilde, c
        return None


# Section 5.
def public_residues(name):
    """The 512 residues of each (i, g, r) of step 1, as an array (8, 8, 48, 512)."""
    out = np.empty((8, 8, 48, 512), dtype=np.int64)
    for i, g, r in np.ndindex(8, 8, 48):
        w = np.frombuffer(hashlib.shake_128(b"graupel/generator" + name + bytes([i, g, r])).digest(1200), dtype="<u2")
        w = w[w < 85 * P]
        out[i, g, r] = w[:512] % P if len(w) >= 512 else block.residues(name, i, g, r)
    return out


@njit(cache=True)
def _inner(nre, nim, kre, kim, rot):
    phi = np.zeros((8, 3, 20, 256), dtype=np.int64)
    a0, a1, k0, k1 = np.empty(256, np.int64), np.empty(256, np.int64), np.empty(256, np.int64), np.empty(256, np.int64)
    for g in range(8):
        for b in range(3):
            for d in range(16):
                for z in range(3):
                    for m in range(20):
                        for a in range(256):
                            k0[a], k1[a] = kre[b, z, m, rot[16 * g + d, a]], 7 * kim[b, z, m, rot[16 * g + d, a]]
                        for i in range(8):
                            for a in range(256):
                                phi[i, z, m, a] += nre[i, g, 16 * b + d, a] * k0[a] + nim[i, g, 16 * b + d, a] * k1[a]
    return phi


def residues_of(public, seed):
    """phi of step 1, centred, from the public residues and the seed by slot."""
    even, odd = (x.T.astype(np.float64) for x in block.vandermonde())
    at = lambda x, v: (x.astype(np.float64) @ v).astype(np.int64) % P
    al, alp = public[..., :256], public[..., 256:]
    nre, nim = (at(al, even) + 707 * 7 * at(alp, odd)) % P, (at(al, odd) + 707 * at(alp, even)) % P
    turn = lambda x: np.ascontiguousarray(np.stack([x[:, g][..., block.ROT[16 * g]] for g in range(8)], axis=1))
    return block.centre(2 * (_inner(turn(nre), turn(nim), *seed, block.ROT) % P), P)


def attempts_of(phi):
    """Steps 2 to 4: the seven attempts, each with x, E, r, Er = E + r mod P^4 and cell."""
    W = np.array([block.step(block.STEP0, phi[i, z]) + block.step(block.STEP1, phi[3 + i, z]) for i in range(3) for z in range(3)])
    sg = [block.quarter_signs(phi[6]), block.quarter_signs(phi[7])]
    sign = np.array([sg[w // 2][w % 2].prod(axis=0) for w in range(4)])
    (n0, n1), (n2, n3) = block.mix(W[0] + W[1], W[2] + W[3]), block.mix(W[4] + W[5], W[6] + W[7])
    wire = np.stack([n0 + n2, n1 + n3, n0 - n2, n1 - n3]) * sign
    return [block.attempt(k, wire, sign, W[8]) for k in range(7)]


# Linear algebra over a prime field.
@njit(cache=True)
def _echelon(a, p, width):
    inv, rank = 1.0 / p, 0
    where = np.full(width, -1, dtype=np.int64)
    for c in range(width):
        r = rank
        while r < a.shape[0] and a[r, c] == 0:
            r += 1
        if r == a.shape[0]:
            continue
        if r != rank:
            for t in range(c, a.shape[1]):
                a[r, t], a[rank, t] = a[rank, t], a[r, t]
        f, e, base = 1, p - 2, np.int64(a[rank, c])
        while e:
            if e & 1:
                f = _red(f * base, p, inv)
            base, e = _red(base * base, p, inv), e >> 1
        for t in range(c, a.shape[1]):
            a[rank, t] = _red(a[rank, t] * f, p, inv)
        for r in range(rank + 1, a.shape[0]):
            f = np.int64(a[r, c])
            if f:
                f = p - f
                for t in range(c, a.shape[1]):
                    a[r, t] = _red(a[r, t] + f * a[rank, t], p, inv)
        where[c] = rank
        rank += 1
    return rank, where


@njit(cache=True)
def _back(a, p, width, where):
    x = np.zeros(width, dtype=np.int64)
    for c in range(width - 1, -1, -1):
        if where[c] >= 0:
            s = np.int64(a[where[c], width])
            for t in range(c + 1, width):
                s = (s - np.int64(a[where[c], t]) * x[t]) % p
            x[c] = s
    return x


def solve(M, y, p):
    """For M x = y over the field of p < 2^31 elements: (rank, whether all rows agree, a solution with 0 at free places)."""
    a = np.concatenate([np.asarray(M) % p, (np.asarray(y) % p).reshape(-1, 1)], axis=1).astype(np.int32)
    rank, where = _echelon(a, p, a.shape[1] - 1)
    return rank, not a[rank:, -1].any(), _back(a, p, a.shape[1] - 1, where)
