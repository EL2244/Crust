"""Shaped nonces: a nonce is a little wider along the multiples of the signer's share, and the test corrects for it."""
from functools import cache

import numpy as np

from core import COIN, F, H, big, conj, dot, le, log_mgf, num, pack, powers, share, table, times
from sign import Signer

SHAPE, DITHER = 13, 14
ROOT = {65: 64, 87: 78}  # the root of twice the filter's bound


def wide(a, b):
    """The negacyclic product of two polynomials with integers of any size."""
    full = np.convolve(big(a), big(b))
    return full[:256] - np.concatenate([full[256:], [0]])


def sym(x): return np.concatenate([x[:128], [0], -x[127:0:-1]])  # the self-adjoint polynomial with these first coefficients
def mul40(a, b): return sym(wide(a, b) >> 40)
def gram_of(P, s): return sum((1 + (256 * l >= P.n1)) * times(conj(f), f) for l, f in enumerate(s.reshape(-1, 256)))


def key_check(P, place, s):
    """The range, a cap on the spectrum, and two bounds on the moment of the ratio: its mean and its worst case."""
    order, b2, _, mean, worst = P.shape
    Z, nom, tau = place.Z, place.nom, P.dsa.tau
    if s.min() < -2**place.nb or s.max() >= 2**place.nb:
        return False
    gram = big(gram_of(P, s))
    if 64 * b2 * sum(abs(gram)) > Z:
        return False
    depth = (1024 + 1023 * order) * 2 * b2 * nom
    total = 1024 * Z + depth
    gamma = depth * 2**40 // total
    slope = order * (order + 1) * 32769 * nom * Z * 2**45 // (total * depth) + 1
    linear = (order + 1) * 2 * b2 * nom * 2**40 // Z - gamma
    x = gram * 2**40 // nom
    x[0] -= 2**40
    y = sym(x * gamma >> 40)
    y2, inv = mul40(y, y), sym(-4 * y // 9)
    inv[0] += 2**43 // 9
    for _ in range(3):
        square = mul40(inv, inv)
        inv = 2 * inv - square - mul40(square, y)
        if max(abs(inv)) >= 2**42:
            return False
    p = -slope * inv >> 50
    p[0] += slope >> 10
    base = (linear * x[0] >> 40) + y2[0] // 2 - (dot(y, y2) >> 40) // 3 + dot(y2, y2) // (4 * (2**40 - gamma))
    base = (base >> 3) + tau * p[0]
    bound = log_mgf(tau, p[1:128])
    room = worst - base
    return bound is not None and base + bound <= mean and room > 0 and 2 * ROOT[P.suite.level]**2 * dot(p[1:128], p[1:128]) < room**2


def half_log_det(P, gram):
    """Half the logarithm of det(1 + S), S = 2 b2 gram / Z, from below, in units of 2^-100."""
    first = sym(big(gram) * (2 * P.shape[1] * 2**100) // P.places[0].Z)
    power = [None, first]
    for _ in range(6):
        power.append(sym(wide(power[-1], first) >> 100))
    const = lambda j: first[0] if j == 1 else dot(power[j // 2], power[j - j // 2]) >> 100
    return 128 * sum((-1)**(j + 1) * const(j) // j for j in range(1, 15)) - 2**30


def short(key, label, b2):
    """256 values at variance b2, each from 14 bytes: a cell, a sign and a threshold test of 96 bits."""
    threshold, alias = table(b2, 1)
    data = b"".join(F(key, SHAPE, m, label)[:126] for m in range(29))
    x = [num(data[14 * p:14 * p + 14]) for p in range(256)]
    return np.array([(v % 256 if v >> 16 < threshold[v % 256] else alias[v % 256]) * (1 - 2 * (v >> 8 & 1)) for v in x])


def dither(key, label, L, count):
    """Digits in base L, 320 from each block."""
    out = []
    for m in range(-(-count // 320) * (L > 1)):
        x = num(F(key, DITHER, m, label))
        for _ in range(320):
            digit, x = divmod(x * L, 2**1088)
            out.append(digit)
    return np.array(out[:count] or [0] * count)


def energy(P, y): return dot(y[:P.n1], y[:P.n1]) + 32 * dot(y[P.n1:], y[P.n1:])
def shift(P): return 63 - P.places[0].Z.bit_length()


def shape(P, s, gram, kappa, y0, a, d):
    """The nonce, and the part of the test's exponent that no challenge enters, in units of 1 / (Z 2^shift)."""
    b2, lnm, Z, L, n1, up = P.shape[1], P.shape[2], P.places[0].Z, P.L, P.n1, shift(P)
    y = y0 + (times(a, np.concatenate([s[:n1], s[n1:] // 4])) + d) // L
    g = sum((1 + 7 * (256 * l >= n1)) * times(conj(f), v) for l, (f, v) in enumerate(zip(s.reshape(-1, 256), y.reshape(-1, 256))))
    m = big(g) * (2 * L * b2 * 2**20) // Z
    m = m - wide(gram, m) * (2 * b2) // Z
    n = big(a) * 2**20 - m
    exact = (L * L * (energy(P, y) - energy(P, y0)) * b2 * 2**41 + 2 * b2 * dot(n, wide(gram, n)) + Z * (dot(m, m) - 2**21 * dot(a, m)))
    return y, -(-(exact << up) // (b2 * 2**41)) - ((kappa - lnm * 2**70) * (Z << up) >> 100)


def exponent(P, c, s, y, ahead):
    v, n1 = times(c, s), P.n1
    return (2 * P.L * (dot(y[:n1], v[:n1]) + 8 * dot(y[n1:], v[n1:])) + dot(v, v) + dot(v[n1:], v[n1:]) << shift(P)) + ahead


def accept(P, c, s, y, ahead, coins):
    E, thresholds = exponent(P, c, s, y, ahead), powers(P.places[0].Z << shift(P), 70, 192)
    return E <= 0 or E < 2**70 and all(coins[j] < thresholds[j] for j in range(70) if E >> j & 1)


class ShapedSigner(Signer):
    @cache
    def constants(self, S):
        s = share(self.P, self.a.pieces, self.i, S)
        gram = gram_of(self.P, s)
        return s, gram, half_log_det(self.P, gram)

    def shaped(self, s, k):
        P, key, label = self.P, self.a.key, H(self.P, b"nonce", [s.tk, le(k, 2)])
        return shape(P, *self.constants(tuple(s.S)), super().nonce(s, k), short(key, label, P.shape[1]), dither(key, label, P.L, P.n1 + P.n2))

    def nonce(self, s, k): return self.shaped(s, k)[0]

    def set_flags(self, s, nonces):
        P, a = self.P, self.a
        s.lb = H(P, b"challenges", [s.ssid, b"".join(p.ctilde if p else bytes(P.dsa.ctilde) for p in s.picks)])
        s.flags = np.zeros(P.K, np.int64)
        for k, y in nonces.items():
            label = H(P, b"coin", [s.tk, s.lb, le(k, 2)])
            coins = [num(F(a.key, COIN, j, label)[:8]) for j in range(70)]
            s.flags[k] = accept(P, s.picks[k].c, self.constants(tuple(s.S))[0], y, self.shaped(s, k)[1], coins)
        return pack(s.flags, 1)
