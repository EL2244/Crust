"""Parts of Frazil (proofs/frazil.md) that its two toys share: constants, tables, the coin, scaled pieces, Pick and the walk."""
import hashlib
import importlib
import sys
from fractions import Fraction
from math import ceil, log2, prod, sqrt
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "moulin"))
globals().update({k: v for k, v in vars(importlib.import_module("_mldsa")).items() if not k.startswith("_")})      # FIPS 204 on vectors
Offsets, challenge, rd = (getattr(importlib.import_module("_pick"), x) for x in ("Offsets", "challenge", "rd"))
from cryptography.exceptions import InvalidSignature      # noqa: E402
from cryptography.hazmat.primitives.asymmetric import mldsa      # noqa: E402

S = {"__name__": "table"}
exec((HERE / "moulin_cores_table.py").read_text().split('print("1. The key test')[0], S)
mpf, mexp, alias, prime = S["mpf"], S["mexp"], S["alias"], S["prime"]
Q, RING, TW = 8380417, 22, np.exp(1j * np.pi * np.arange(256) / 256)
CAPS, FILTER, WU, WG = (138100, 1912958658), 1250, 2, 12      # the key test, the filter, and the weights of the second part in u and in Gamma
NU = sqrt(49 * CAPS[0] + 2 * sqrt(FILTER * CAPS[1]))
FORMS = {3: dict(form=3, n=17, var=("8/3", "8"), bits=(46, 58), hid=(2.6, 1.7), k2=43, G=128, k0=4, level=9.13),
         2: dict(form=2, n=18, var=("8/3", "8"), bits=(46, 58), hid=(2.6, 1.7), k2=86, G=16, k0=1, level=9.12, primes=(41, 43, 47, 53, 59), last=101)}
SMALL = (31, 37, 41, 43, 47)      # the primes of M_0 under 2^15 seeds


def star(x, s):
    """The sum of x_l s_l^* over the polynomials of x and s."""
    y = np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()
    return np.rint((np.fft.ifft(y.sum(0)) * TW.conj()).real).astype(np.int64)


def times(c, s):
    """c times each polynomial of the small vector s."""
    return np.rint((np.fft.ifft(np.fft.fft(c * TW) * np.fft.fft(s.reshape(-1, 256) * TW)) * TW.conj()).real).astype(np.int64).ravel()


def times_q(c, v):
    """c times each polynomial of v, modulo q."""
    v = v % Q
    return (times(c, v & 4095) + (times(c, v >> 12) % Q << 12)) % Q


def scaled(x, m, to, coin):
    """floor((to x + coin) / m), exactly, for values under 2^50: an estimate in floats, mended by the remainder modulo 2^64."""
    x, coin = np.asarray(x, np.int64), np.asarray(coin, np.int64)
    est = np.floor(x.astype(np.float64) * (to / m)).astype(np.int64)
    with np.errstate(over="ignore"):
        rest = (x.astype(np.uint64) * np.uint64(to) + coin.astype(np.uint64) - est.astype(np.uint64) * np.uint64(m)).astype(np.int64)
    return est + rest // m


class Table:
    def __init__(self, var, bits):
        self.mass, self.bits = S["table"](bits, mpf(var.numerator) / var.denominator)[0], bits
        keep, to = alias(self.mass, bits)[:2]
        self.hi, self.lo, self.to = np.array([k >> 40 for k in keep]), np.array([k & (2 ** 40 - 1) for k in keep]), np.array(to)
        xs = np.arange(-31, 32)
        self.xs, self.p = xs, np.array([self.mass[abs(v)] / (1 + (v != 0)) / 2.0 ** (bits + 5) for v in xs])

    def draw(self, rng, n):
        """Five bits name a cell, the compared bits keep it or take its alias, and one more gives the sign."""
        j, hi, lo = rng.integers(0, 32, n), rng.integers(0, 2 ** (self.bits - 40), n), rng.integers(0, 2 ** 40, n)
        keep = (hi < self.hi[j]) | ((hi == self.hi[j]) & (lo < self.lo[j]))
        return np.where(keep, j, self.to[j]) * (1 - 2 * rng.integers(0, 2, n))


class Consts:
    """All constants of one form, for f corrupt, panels of T1 and T2, r digits of a term, and this many pieces."""

    def __init__(s, form, f, T1, T2, pieces, r=12, **more):
        s.__dict__.update(dict(FORMS[form], **more), f=f, T1=T1, T2=T2, r=r, pieces=pieces)
        s.k1, s.n2, s.tab = WG * s.k2, s.n - WU // 2, [Table(Fraction(v), b) for v, b in zip(s.var, s.bits)]
        s.d1, s.d2, s.vars = s.k1 * Q / 2 ** s.n, s.k2 * Q / 2 ** s.n2, np.array([float(Fraction(v)) for v in s.var])
        s.var = s.vars[0]
        assert abs(s.var * s.d1 / (WU * s.vars[1] * s.d2) - 1) < 1e-12
        s.P = 60392640 * Q + 1
        assert (s.P - 1) % (2 * s.k1 * Q) == 0
        s.g, s.L, s.B = (s.P - 1) // (2 * s.k1 * Q), 2 ** s.n / (s.var * s.d1), NU / (sqrt(s.var) * s.d1)
        s.V1, s.V2 = (s.hid[0] * s.d1 ** 2 + 32 * 1183 ** 2) / (T1 - f), (s.hid[1] * s.d2 ** 2 + 1200 ** 2) / (T2 - f)
        s.m0 = s.P if form == 3 else prod(s.primes)
        s.margin = s.L * (10.9 * sqrt(pieces * (2.0 ** -44 + (form == 2) * 7450 / s.m0 ** 2)) + (448 / s.m0 if form == 2 else 25 * (pieces + 1) / s.P))      # eta of section 1
        s.lam = s.level * s.B + s.margin
        s.up = ceil(s.lam / s.L * 2 ** 40)      # the level as a share of the circle, in units of 2^-40
        s.low = RING - int(log2(s.G))
        u, s.digits = mpf(s.L) / 2 ** RING, []
        for at in range(0, s.low, 4):
            size = 2 ** min(4, s.low - at)
            w = [mexp(-u * j * 2 ** at) for j in range(size)]
            mass = [int(x / sum(w) * size * 2 ** 47 + 0.5) for x in w]
            mass[0] += size * 2 ** 47 - sum(mass)
            s.digits.append((at, size) + alias(mass, 47)[:2])
        s.step = int(mexp(-mpf(s.L) / s.G) * 2 ** 47 + 0.5)
        if form == 2:
            s.inv = [pow(s.m0 // p, -1, p) for p in s.primes]

    def nonce(s, rng): return np.concatenate([s.tab[0].draw(rng, 1280), s.tab[1].draw(rng, 1536)])

    def coin(s, rng):
        lo = hi = 0
        for at, size, keep, to in s.digits:
            j = int(rng.integers(size))
            lo += (j if rng.integers(2 ** 47) < keep[j] else to[j]) << at
        while hi < s.G and rng.integers(2 ** 47) < s.step:
            hi += 1
        return lo, hi

    def bits_of(s, o, hi):
        """The verdict bits b_j."""
        return [int(((o >> s.low) - j - s.k0 - 1) % s.G + s.k0 + 1 - s.G + hi >= 0) for j in range(s.G)]

    def first(s, D): return -(-s.G * ((D << 40) + s.up * s.P) // (s.P << 40)) % s.G
    def share(s, i, x): p = s.primes[i]; return (2 * s.last * (x * s.inv[i] % p) + p) // (2 * p) % s.last
    def walk(s, v): return sum(s.share(i, v % p) for i, p in enumerate(s.primes)) % s.last
    def arc(s, d): return -(-s.G * (((2 * d + 5) << 40) + 2 * s.last * s.up) // (2 * s.last << 40)) % s.G
    def theta(s, x, nu): return -((x[:1280] @ nu[:1280] + WU * (x[1280:] @ nu[1280:])) + (nu[:1280] @ nu[:1280] + WG * (nu[1280:] @ nu[1280:])) / (2 * s.d1)) / (s.var * s.d1)


class Key:
    def __init__(k, rng):
        while True:
            k.s = rng.integers(-4, 5, 2816)
            k.gam = (star(k.s[:1280], k.s[:1280]) + WG * star(k.s[1280:], k.s[1280:]))[:128]
            if k.gam[0] <= CAPS[0] and (k.gam[1:] ** 2).sum() <= CAPS[1]:
                break
        rho = rng.bytes(32)
        a = expand_a(rho)
        k.A, k.off = Matrix(a), Offsets(a)
        k.t = (k.A.times(k.s[:1280]) + k.s[1280:]) % Q
        k.t1 = power2round(k.t)[0]
        k.pk = rho + pack(k.t1, 10)
        k.verifier = mldsa.MLDSA65PublicKey.from_public_bytes(k.pk)

    def u(k, x): return star(x[:1280], k.s[:1280]) + WU * star(x[1280:], k.s[1280:])

    def pick(k, mu, w14, seed):
        """The shift from the seed, and Pick on the shifted commitment: (public part of z, w1, hash, c, weights of Gamma), or None."""
        b = np.frombuffer(hashlib.shake_256(seed).digest(2000), np.uint8)
        y = (b[b < 252][:1280] % 9).astype(np.int64) - 4
        w = (w14 + rd(k.A.times(y))) % 2 ** 14
        for o in np.argsort(k.off.scores(w), kind="stable")[:16].tolist():
            w1, ct, c, auto = challenge(mu, k.off.moved(w, o))
            if (auto[1:] ** 2).sum() <= FILTER:
                return y + k.off.vector(o), w1, ct, c, np.concatenate([auto[:1], 2 * auto[1:]])
        return None

    def finish(k, msg, z, w1, ct, c):
        """The signature if the format holds and the stock verifier accepts; None if the format fails; False if it refuses."""
        z = centre(z, Q)
        hints = decompose((k.A.times(z) - times_q(c, k.t1 << 13)) % Q)[0] != w1
        if hints.sum() > 55 or abs(z).max() >= 2 ** 19 - 196:
            return None
        sig = encode_signature(ct, z, hints)
        try:
            k.verifier.verify(sig, msg)
            return sig
        except InvalidSignature:
            return False


def divide(a, c):
    """a / c for each polynomial of a, modulo q, by linear algebra on the rotations of c."""
    return solve(rotations(c) % Q, a.reshape(-1, 256).T % Q).T.ravel()


def solve(m, b):
    """x with m x = b modulo q, for a square invertible m."""
    n = len(m)
    w = np.concatenate([m, b.reshape(n, -1)], 1) % Q
    for i in range(n):
        j = i + int(np.flatnonzero(w[i:, i])[0])
        w[[i, j]] = w[[j, i]]
        w[i] = w[i] * pow(int(w[i, i]), -1, Q) % Q
        col = w[:, i].copy()
        col[i] = 0
        w = (w - col[:, None] * w[i][None, :]) % Q
    return w[:, n:]
