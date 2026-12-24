"""ML-DSA-65 arithmetic, steering and combining in numpy, at the row of 3 of 5 with stock pieces."""
import hashlib
import math
import numpy as np
from _table import lines

q, n, k, l, tau, eta, d = 8380417, 256, 6, 5, 49, 4, 13
gamma1, gamma2, beta, omega = 2**19, (q - 1) // 32, 196, 55
T, N, L = 3, 5, 6
K, V, hidden, ZlnM, nominal, tilt, off = next(x for x in lines("STOCK_65") if x[:2] == [T, N])[4:11]
lnM, budget = ZlnM / (64 * L * L * V), -off / 2**30


def turn(x, e):
    """Multiplies each polynomial of x by X^e, for 0 <= e < 512."""
    p, s = x.reshape(-1, n), e % n
    out = np.concatenate([-p[:, n - s:], p[:, :n - s]], axis=1).ravel()
    return -out if e >= n else out


def times(c, x):
    return sum(int(c[e]) * turn(x, e) for e in np.flatnonzero(c))


def sample_in_ball(seed):
    b, c, pos = hashlib.shake_256(seed).digest(400), np.zeros(n, dtype=np.int64), 8
    signs = int.from_bytes(b[:8], "little")
    for i in range(n - tau, n):
        while b[pos] > i:
            pos += 1
        c[i], pos = c[b[pos]], pos + 1
        c[b[pos - 1]] = 1 - 2 * (signs >> (i + tau - n) & 1)
    return c


def challenge(mu, w1):
    return sample_in_ball(hashlib.shake_256(mu + bytes((w1[0::2] + 16 * w1[1::2]).astype(np.uint8))).digest(48))


def decompose(r):
    r = r % q
    r0 = (r + gamma2 - 1) % (2 * gamma2) - (gamma2 - 1)
    top = r - r0 == q - 1
    return np.where(top, 0, (r - r0) // (2 * gamma2)), np.where(top, r0 - 1, r0)


def admissible(c):
    conj = np.concatenate([c[:1], -c[:0:-1]])
    return int((times(c, conj)[1:128] ** 2).sum()) <= 2048


phase = lambda x: (x * 2**16 + q // 2) // q % 2**16
coarse = lambda v: ((v + 8) >> 4) % 256
excess = lambda r, x: (r - np.abs(x)) * (np.abs(x) < r)
gauss = lambda g, v, m: np.rint(g.normal(0, math.sqrt(v), m)).astype(np.int64)
piece = lambda g, m: g.integers(-eta, eta + 1, m)
cell = lambda w: (w + (w >> 10)) >> 13  # one of 1,024 cells of the integers mod q


class Key:
    def __init__(self, g, pieces):
        self.A = g.integers(0, q, (k, l, n))
        self.M = np.block([[np.stack([turn(self.A[r, s], e) for e in range(n)], axis=1) for s in range(l)] for r in range(k)])
        self.s1, self.s2 = sum(piece(g, l * n) for _ in range(pieces)), sum(piece(g, k * n) for _ in range(pieces))
        t = (self.M @ self.s1 + self.s2) % q
        self.t0 = (t + 2**(d - 1) - 1) % 2**d - (2**(d - 1) - 1)
        self.t1 = (t - self.t0) >> d
        self.A0, self.A1 = phase(self.A[:, 0].ravel()), phase(self.A[:, 1].ravel())
        self.turns = np.stack([coarse(turn(self.A0, e)) for e in range(512)]).astype(np.uint8)

    def steer(self, mu, W):
        r1 = (math.isqrt(hidden**2 + 49 * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
        table = (excess(r1, np.arange(256) - 128) ** 2).astype(np.int32)
        scores = np.concatenate([table[self.turns + coarse(phase(W) + turn(self.A1, e)).astype(np.uint8)].sum(axis=1) for e in range(8)])
        j = int(scores.argmin())
        v = (phase(W) + turn(self.A1, j // 512) + turn(self.A0, j % 512) + 2048) % 2**16
        off, best = 8 * (v % 4096 - 2048), None
        near, T0, r2 = np.argsort(-np.abs(off), kind="stable")[:3], (self.t0 * 2**19 + q // 2) // q, hidden * 24 // 10 * 2**19 // q
        for choice in range(8):
            s = np.zeros(k * n, dtype=np.int64)
            for e in range(3):
                s[near[e]] = (choice >> e & 1) * (1 if off[near[e]] >= 0 else -1)
            w1 = ((v >> 12) + s) % 16
            c = challenge(mu, w1)
            room = 16384 - np.abs((off - 32768 * s + times(c, T0) + 32768) % 2**16 - 32768)
            cost = (excess(r2, room) >> 2) ** 2
            score = int(np.where(room >= 0, cost, 2 * (r2 >> 2)**2 - cost).sum())
            if admissible(c) and (best is None or score < best[0]):
                best = score, w1, c
        u = np.zeros(l * n, dtype=np.int64)
        one = np.eye(1, n, dtype=np.int64)[0]
        u[:n], u[n:2 * n] = turn(one, j % 512), turn(one, j // 512)
        return best, u

    def hints(self, w1, c, z):
        """The number of hints, and whether the result is a valid signature."""
        r1, r0 = decompose(self.M @ z - times(c, self.t1 << d))
        h = r1 != w1
        used = np.where(h, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1)
        return int(h.sum()), bool(np.abs(z).max() < gamma1 - beta and (used == w1).all() and h.sum() <= omega)
