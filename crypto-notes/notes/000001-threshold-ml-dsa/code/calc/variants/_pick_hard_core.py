"""Rings, keys, nonces, the rule and the envelope for pick_hard_toy.py. The full core is ML-DSA-65. The small one has eight coefficients and serves the plays."""
import hashlib

import numpy as np
from numpy.polynomial.hermite_e import hermeval
from scipy.optimize import linprog
from scipy.special import ndtri

import _fips204 as ML
from _inputs_kit import flow
from _pick_hard_field import CX, N0, NAT, P, mp

Q, CUT, CELLS, MOD, DELTA = ML.Q, 4092, 2048, 2 ** 20 - 3, 2. ** -12
He = lambda n, x, v: v ** (n / 2) * hermeval(x / np.sqrt(v), [0] * n + [1])
words = lambda count, *label: np.frombuffer(flow(8 * count, *label), np.uint64)
uniform = lambda count, m, *label: (words(count, *label) % np.uint64(m)).astype(np.int64)
normal = lambda count, *label: ndtri(((words(count, *label) >> np.uint64(12)).astype(float) + 0.5) / 2 ** 52)


class Core:
    def __init__(c, full, T, seed):
        c.full, c.T = full, T
        c.n, c.l, c.k, c.tau, c.K, c.R, c.room = (256, 5, 6, 49, 4, 7, 0.3) if full else (8, 1, 1, 3, 4, 7, 0.6)
        c.sig = np.repeat([62000., 13000.] if full else [9000., 9000.], [c.l, c.k])[:, None] / T ** 0.5
        c.tw, c.half = np.exp(1j * np.pi * np.arange(c.n) / c.n), c.n // 2 - 1
        wide = np.repeat([7.2, 1.475] if full else [40., 40.], [c.l, c.k])[:, None]
        c.mean = int(2 ** 27 * (1.5 if full else 3.5) * c.n * (wide ** 2 / c.sig ** 2).sum())
        for turn in range(99):      # the dealer deals again until all rests pass
            c.x = np.rint(normal(T * (c.l + c.k) * c.n, "key", seed, turn).reshape(T, -1, c.n) * wide).astype(np.int64)
            if all(c.design(x) for x in c.x):
                break
        rho, s = flow(32, "rho", seed), c.x.sum(0)
        c.a = ML.expand_a(rho) if full else uniform(c.n, Q, "a", rho)
        c.t = (c.image(s[:c.l]) + s[c.l:]) % Q
        c.pk = ML.pk_encode(rho, ML.power2round(c.t)[0]) if full else rho + c.t.tobytes()
        c.moves = np.zeros((32, c.l, c.n), np.int64); c.moves[np.arange(1, 32), 0, np.arange(31) % c.n] = np.arange(31) // c.n + 1
        c.shifts = c.image(c.moves).reshape(32, -1)
        c.V0 = c.tau * T * c.mean
        c.envelope()

    F = lambda c, a: np.fft.fft(a * c.tw)
    G = lambda c, a: (np.fft.ifft(a) / c.tw).real
    times = lambda c, a, v: np.rint(c.G(c.F(a) * c.F(v))).astype(np.int64)
    mu = lambda c, msg: ML.message_rep(c.pk, msg)

    def image(c, v):
        if c.full:
            return ML.intt(ML.mat(c.a, ML.ntt(v)))
        m = np.array([[(1 if i >= j else -1) * int(c.a[(i - j) % c.n]) for j in range(c.n)] for i in range(c.n)], object)
        return ((v % Q).astype(object) @ m.T % Q).astype(np.int64)

    def design(c, x):
        """Gamma on its grid, filled from below to the public mean, or None."""
        need = (abs(c.F(x) / c.sig) ** 2).sum(0) / 0.93 * 2 ** 27 + 300
        if need.mean() > c.mean:
            return None
        lo, hi = 0., 2. * c.mean
        for _ in range(60):
            mid = (lo + hi) / 2; lo, hi = (mid, hi) if np.maximum(need, mid).mean() < c.mean else (lo, mid)
        g = [int(y) for y in np.rint(c.G(np.maximum(need, lo))[1:c.half + 1])]
        made = c.spectrum(g)
        return g if (made >= need - 300).all() and made.std() < (0.2 if c.full else 0.25) * c.mean else None

    def spectrum(c, g): return c.F(np.array([c.mean] + g + [0] + [-y for y in g[::-1]], float)).real
    def latent(c, gam, g): return [int(y) for y in np.rint(c.G(np.sqrt(c.spectrum(gam) * 2. ** -27) * c.F(g)) / DELTA)]
    def shell(c, index, *label): return ndtri((np.array(index, float) + (words(len(index), *label) >> np.uint64(58)).astype(float) / 64 + 2. ** -7) / 2 ** 44)
    def dither(c, g): return int(mp.nint(1.5 * CX * mp.mpf(float(g))))

    def nonce(c, x, gam, g, *label):
        un = c.F(x) / c.sig / np.sqrt(c.spectrum(gam) * 2. ** -27); nn = (abs(un) ** 2).sum(0); beta = (1 - np.sqrt(1 - nn)) / nn
        w = c.F(normal(x.size, *label).reshape(x.shape))
        return np.rint(c.sig * c.G(un * c.F(g) + w - beta * (un.conj() * w).sum(0) * un)).astype(np.int64)

    def envelope(c):
        v, s = c.V0 * 2. ** -27, (P - 1) // (4 * c.R); top = 6.5 * (v * (1 + c.room)) ** 0.5
        x, grid = np.linspace(-1.4 * top, top, 300), v * (1 + c.room * np.linspace(-1, 1, 9))
        need = lambda x, w: 1.016 * np.exp(x - w / 2) + 4.1 * c.R / 2 ** 15
        aim = np.array([(n == 0) + 3e-4 * (He(n, np.array(top), v) + He(n, np.array(-top), v)) for n in range(5)])
        a = linprog(aim, A_ub=np.vstack([-np.array([He(n, x, w) for n in range(5)]).T for w in grid]), b_ub=np.concatenate([-1.002 * need(x, w) for w in grid]), bounds=[(None, None)] * 4 + [(0.02, None)]).x
        c.A4 = int(np.ceil(a[4] * s / 2 ** 54)); c.A = int(round(a[3] / (c.A4 * 2 ** 54 / s) / 2 * 8 / DELTA))
        c.A0, c.A1, c.A2 = (int(a[i] * (1.004 if i == 0 else 1) * 2 ** 30) * s >> 30 + sh for i, sh in ((0, 0), (1, 12), (2, 27)))
        line = lambda X, V: (c.A0 + c.A1 * X + c.A2 * (8 * X * X - V) + c.A4 * ((8 * X * X - 3 * V + c.A * X) ** 2 - 6 * V * V - c.A ** 2 * X * X)) / s
        assert all((line(x / DELTA, w * 2 ** 27) >= need(x, w)).all() for w in grid)
        c.v, c.a0, c.C0 = v, c.A0 / s, (N0 * P + 32) // 64 - int(mp.nint(9 * c.T * NAT / 2 ** 27))

    def power(c, y):
        y1 = 64 * y // P
        return y1, int(mp.floor(mp.power(2, mp.mpf(64 * y - y1 * P) / P - 40 - N0) * ((P - 1) // (4 * c.R))))

    def ball(c, ct):
        if c.full:
            return ML.sample_in_ball(ct)
        s, out = hashlib.shake_256(ct).digest(64), np.zeros(c.n, np.int64)
        for b in s:
            if abs(out).sum() < c.tau and not out[b % c.n]:
                out[b % c.n] = 1 - 2 * (b >> 7)
        return out

    def rule(c, mu, cells):
        """The best of 256 offsets, 8K strings by moves of the places nearest an edge, and the first K admissible challenges. No block is tested."""
        a = (cells * CUT + c.T * CUT // 2 + c.shifts[:16, None] + c.shifts[None, 16:]).reshape(256, -1) % Q
        low = ML.centre(a, 2 * ML.G2); best = int((np.maximum(40000 - (ML.G2 - abs(low)), 0.) ** 2).sum(1).argmin())
        a, low, out = a[best], low[best], []
        near = np.argsort(-abs(low), kind="stable")[:5]
        for choice in range(8 * c.K):
            w1 = ML.high_bits(a); w1[near] = (w1[near] + (choice >> np.arange(5) & 1) * np.sign(low[near])) % 16
            ct = ML.challenge(mu, w1); ch = c.ball(ct); p = abs(c.F(ch)) ** 2
            if np.sqrt(((p - c.tau) ** 2).mean()) <= 1.1 * c.tau and p.max() <= 6.5 * c.tau:
                out.append((w1, ct, ch, [int(y) for y in np.rint(c.G(p))[1:c.half + 1]]))
                if len(out) == c.K:
                    return c.moves[best // 16] + c.moves[16 + best % 16], out
        return None

    def combine(c, w1, ct, ch, z):
        if not c.full:
            gap = ML.centre((c.image(z) - c.times(ch, c.t)).reshape(-1) - 2 * ML.G2 * w1)
            return (ct, z.tobytes()) if abs(gap).max() <= ML.G2 + 60000 and abs(z).max() < 10 ** 5 else None
        r = (c.image(z % Q) - c.times(ch, ML.power2round(c.t)[0]) * 2 ** 13).reshape(-1) % Q; hb = ML.high_bits(r); h = hb != w1
        r0 = ML.centre(r, 2 * ML.G2); r0 = np.where(r - r0 == Q - 1, r0 - 1, r0)
        fits = (np.where(h, (hb + np.where(r0 > 0, 1, -1)) % 16, hb) == w1).all()
        return ML.sig_encode(ct, z, h.reshape(6, 256)) if fits and h.sum() <= 55 and abs(z).max() < ML.G1 - ML.BETA else None
