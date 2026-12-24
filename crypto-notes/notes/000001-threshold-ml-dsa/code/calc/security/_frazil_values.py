"""Frazil on values, at full size and in bulk (proofs/frazil.md, sections 1 to 4): nonces from the tables, admitted challenges, the coin and the verdict, noise by panels, and the way from s2 to a signature.

Tables and coin are the alias tables of ../variants/_moulin_tables.py, with the variances and steps of Table 1 of that proof. Challenges are uniform among the admitted ones, as an ideal hash gives them. Noise is a rounded normal. Corrupt members of a panel add none, and their cut digits are known.
The number of the test is formed in floats as a share of the circle. exact() forms it on integers, piece by piece, and the scripts compare the two.
"""
import importlib
import sys
from multiprocessing import Pool
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import mpmath  # noqa: F401
import numpy as np
from numba import njit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_moulin_tables")).items() if not k.startswith("_")})
U64 = np.uint64


def tables(C):
    """For each part the thresholds of its alias table on 53 bits, and the aliases."""
    keep = [[((int(h) << 40) + int(l)) >> (t.bits - 53) if t.bits > 53 else ((int(h) << 40) + int(l)) << (53 - t.bits) for h, l in zip(t.hi, t.lo)] for t in C.tab]
    return np.array(keep, U64), np.array([t.to for t in C.tab], np.int64)


def coins(C):
    """The digits of the low coin as rows (place, size), their thresholds on 47 bits and aliases, and the threshold of a step of the high coin."""
    shape, keep, to = np.array([d[:2] for d in C.digits], np.int64), np.zeros((len(C.digits), 16), U64), np.zeros((len(C.digits), 16), np.int64)
    for i, d in enumerate(C.digits):
        keep[i, :d[1]], to[i, :d[1]] = d[2], d[3]
    return shape, keep, to, U64(C.step)


def panels(N, f, size, places):
    """For each index of an attempt modulo N and each place, the honest members of its panel, if the first f holders cheat."""
    piece = np.searchsorted([places * (k + 1) // N for k in range(N)], np.arange(places), side="right")
    return np.array([[sum((a + k + i) % N >= f for i in range(size)) for k in range(N)] for a in range(N)])[:, piece]


def deviations(C, N, f):
    """The deviation of the hidden noise at each place of both parts, with the cut digits of honest senders."""
    one, two = panels(N, f, C.T1, 1280) * C.V1, panels(N, f, C.T2, 1536) * (C.V2 + (Q / 2 ** C.r) ** 2 / 12)
    return np.sqrt(np.concatenate([one, two], 1))


def state(*seed): return np.frombuffer(hashlib.shake_256(repr(seed).encode()).digest(32), U64).copy()


@njit(inline="always")
def word(s):
    x = s[1] * U64(5)
    out, t = ((x << U64(7)) | (x >> U64(57))) * U64(9), s[1] << U64(17)
    s[2] ^= s[0]
    s[3] ^= s[1]
    s[1] ^= s[2]
    s[0] ^= s[3]
    s[2] ^= t
    s[3] = (s[3] << U64(45)) | (s[3] >> U64(19))
    return out


@njit(inline="always")
def unit(s): return (word(s) >> U64(11)) * 2.0 ** -53


@njit
def normals(s, out):
    for i in range(0, len(out), 2):
        while True:
            r = word(s)
            a, b = (r >> U64(32)) * 2.0 ** -31 - 1, (r & U64(2 ** 32 - 1)) * 2.0 ** -31 - 1
            t = a * a + b * b
            if 0 < t < 1:
                break
        t = np.sqrt(-2 * np.log(t) / t)
        out[i], out[i + 1] = a * t, b * t


@njit
def nonce(s, keep, to, x):
    for i in range(2816):
        p, r = int(i >= 1280), word(s)
        j = int(r & U64(31))
        other = int(r >> U64(11) >= keep[p, j])
        x[i] = (j + other * (to[p, j] - j)) * (1 - int((r >> U64(4)) & U64(2)))


@njit
def admitted(s, at, sign, auto):
    """A uniform admitted challenge: its places and signs, and the first 128 coefficients of cc*."""
    while True:
        used = np.zeros(256, np.bool_)
        for i in range(49):
            j = int(word(s) >> U64(56))
            while used[j]:
                j = int(word(s) >> U64(56))
            used[j], at[i], sign[i] = True, j, 1 - 2 * int(word(s) >> U64(63))
        auto[:] = 0
        auto[0] = 49
        for i in range(49):
            for k in range(i):
                d = abs(at[i] - at[k])
                if d < 128:
                    auto[d] += sign[i] * sign[k]
                elif d > 128:
                    auto[256 - d] -= sign[i] * sign[k]
        if (auto[1:] ** 2).sum() <= 1250:
            return


@njit
def unroll(v, wide):
    """Each polynomial of v as -v, v, -v, so that a product with a power of X is a slice."""
    for p in range(len(wide)):
        for j in range(256):
            wide[p, j], wide[p, 256 + j], wide[p, 512 + j] = -v[256 * p + j], v[256 * p + j], -v[256 * p + j]


@njit
def turn(at, sign, wide, out, back):
    """Writes c v, polynomial by polynomial, or c* v if back is set, for v as unroll() gives it."""
    out[:] = 0
    for p in range(len(wide)):
        to = out[256 * p:256 * p + 256]
        for i in range(len(at)):
            row = wide[p, 256 + at[i]:512 + at[i]] if back else wide[p, 256 - at[i]:512 - at[i]]
            if sign[i] > 0:
                for j in range(256):
                    to[j] += row[j]
            else:
                for j in range(256):
                    to[j] -= row[j]


def unrolled(v, kind):
    wide = np.zeros((len(v) // 256, 768), kind)
    unroll(v, wide)
    return wide


@njit
def number(x, nu):
    """<c, u> on the integers."""
    one = two = 0
    for i in range(1280):
        one += np.int32(x[i]) * np.int32(nu[i])
    for i in range(1280, 2816):
        two += np.int32(x[i]) * np.int32(nu[i])
    return one + 2 * two


@njit
def weight(nu):
    """<cc*, Gamma>."""
    one = two = 0
    for i in range(1280):
        one += np.int32(nu[i]) * np.int32(nu[i])
    for i in range(1280, 2816):
        two += np.int32(nu[i]) * np.int32(nu[i])
    return one + 12 * two


@njit
def kit(s, shape, keep, to, step, G):
    """The circle point o and both parts of the coin."""
    lo = hi = 0
    for i in range(len(shape)):
        j = int(word(s) >> U64(60)) % shape[i, 1]
        lo += (j if word(s) >> U64(17) < keep[i, j] else to[i, j]) << shape[i, 0]
    while hi < G and word(s) >> U64(17) < step:
        hi += 1
    return int(word(s) >> U64(42)), lo, hi


@njit
def index(share, level, G, primes, inv, last):
    """The index of the verdict bit for this share of the circle: j0 in three rounds, and the arc after the walk in two."""
    share -= np.floor(share)
    if len(primes) == 0:
        return int(np.ceil(G * (share + level))) % G
    m = 1
    for p in primes:
        m *= p
    v, d = int(share * m + 0.5) % m, 0
    for i in range(len(primes)):
        d += (2 * last * (v % primes[i] * inv[i] % primes[i]) + primes[i]) // (2 * primes[i])
    return int(np.ceil(G * ((d % last + 2.5) / last + level))) % G


@njit
def bit(o, hi, j, low, G, k0): return ((o >> low) - j - k0 - 1) % G + k0 + 1 - G + hi >= 0


def test(C):
    """The constants that index() and bit() read."""
    two = C.form == 2
    return C.up / 2 ** 40, C.G, np.array(C.primes if two else (), np.int64), np.array(C.inv if two else (), np.int64), C.last if two else 1, C.low, C.k0


def exact(C, K, x, c, auto, o, lo, named, rng):
    """The opened number as a share of the circle, formed on integers. named holds (count, value, coin) for groups of equal known pieces of the mask, and the same for the first value of gamma.
    All other known pieces are 0, and the hidden pieces are drawn."""
    n, m, P, R, w = 2 ** C.n, C.m0, C.P, 2 ** RING, [int(auto[0])] + [2 * int(a) for a in auto[1:]]
    draw, near = lambda k: int.from_bytes(rng.bytes(16), "little") % k, lambda v, a, b: (2 * b * v + a) // (2 * a)
    pieces = lambda group, k: list(group) + [(1, draw(k), draw(k))]
    form = lambda ps, a, b: (sum(t * v for t, v, _ in ps), sum(t * ((b * v + y) // a) for t, v, y in ps))
    T = 0
    for i, u in zip(np.flatnonzero(c), K.u(x)[np.flatnonzero(c)]):
        r = draw(n)
        T += int(c[i]) * ((near(r, n, m) if C.form == 3 else (m * r + draw(n)) // n) + near((int(u) - r) % n, n, m))
    for i, g in enumerate(K.gam):
        if C.form == 3:
            T += w[i] * C.g * int(g)
        else:
            whole, small = form(pieces(named[1] if i == 0 else (), P), P, m)
            T += w[i] * (small + near((C.g * int(g) - whole) % P, P, m))
    whole, small = form(pieces(named[0], m), m, R)
    return (T + whole + near((o - lo - small) % R, R, m)) % m / m


@njit
def eliminate(w):
    """Solves a square system modulo q in place. The last column holds the right side. False if it is singular."""
    n = len(w)
    for i in range(n):
        j = i
        while j < n and w[j, i] == 0:
            j += 1
        if j == n:
            return False
        for k in range(i, n + 1):
            w[i, k], w[j, k] = w[j, k], w[i, k]
        inv, b, e = 1, w[i, i], 8380415
        while e:
            if e & 1:
                inv = inv * b % 8380417
            b, e = b * b % 8380417, e >> 1
        for k in range(i, n + 1):
            w[i, k] = w[i, k] * inv % 8380417
        for r in range(i + 1, n):
            g = 8380417 - w[r, i]
            if g != 8380417:
                for k in range(i, n + 1):
                    w[r, k] = (w[r, k] + g * w[i, k]) % 8380417
    for i in range(n - 1, -1, -1):
        for r in range(i):
            w[r, n] = (w[r, n] + (8380417 - w[r, i]) * w[i, n]) % 8380417
    return True


def signs(K, s1):
    """Whether this s1 signs a new message under the stock verifier. It reads the public key alone."""
    s1, rng, mu = centre(np.asarray(s1) % Q, Q), np.random.default_rng(5), message_representative(K.pk, b"never approved")
    for _ in range(300 if abs(s1).max() <= 4 else 0):
        y = rng.integers(1 - 2 ** 19, 2 ** 19, 1280)
        w1, ct, c, _ = challenge(mu, rd(K.A.times(y % Q)))
        if K.finish(b"never approved", y + times(c, s1), w1, ct, c):
            return True
    return False


def from_s2(K, guess):
    """s1 from the 1,280 estimates of s2 that lie nearest to integers, by t = A s1 + s2. Gives these places too."""
    guess = np.clip(guess, -4, 4)
    best = np.sort(np.argsort(abs(guess - np.rint(guess)), kind="stable")[:1280])
    A = (K.A.low.astype(np.int64) + (K.A.high.astype(np.int64) << 11)) % Q
    w = np.concatenate([A[best], ((K.t[best] - np.rint(guess[best]).astype(np.int64)) % Q)[:, None]], 1)
    return (w[:, -1] if eliminate(w) else np.zeros(1280, np.int64)), best


@njit
def released(s, x, nu, dev, sizes, e, guess):
    """Draws the noise of a released response, and writes the estimate of the nonce that the response gives, with the weight of each part in u. sizes holds both steps and both variances."""
    normals(s, e)
    for j in range(2816):
        p = int(j >= 1280)
        guess[j] = (1 + p) * (np.rint(sizes[p] * x[j] + dev[j] * e[j]) + nu[j]) / sizes[p] * sizes[2 + p] / (sizes[2 + p] + (dev[j] / sizes[p]) ** 2)


def least_squares(K, task, jobs, stops):
    """Each job gives counts and normal equations on the key. After each number of jobs in stops: the sums of the counts, wrong ones among the best 1,280 coefficients of s2 (a judge), and whether the key signs."""
    total, out = [0, 0, 0], []
    with Pool(4) as pool:
        for i, part in enumerate(pool.imap(task, jobs), 1):
            total = [a + b for a, b in zip(total, part)]
            if i in stops:
                got = np.linalg.solve(total[1], total[2])[1280:2816]
                s1, best = from_s2(K, got)
                out.append((total[0], int((np.rint(np.clip(got, -4, 4)) != K.s[1280:])[best].sum()), signs(K, s1)))
    return out


def spread(task, jobs):
    """The values of a function on each job, in order, from four processes."""
    with Pool(4) as pool:
        return pool.map(task, jobs, 1)
