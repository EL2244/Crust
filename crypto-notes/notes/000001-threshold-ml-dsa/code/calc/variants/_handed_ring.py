"""The values behind _handed_parties.py: rings, keys, latents, nonces, rotations, the relation and the pick, at the true size and at a small one.

True: ML-DSA-65, with the programs of _handed_world.py and the stock verifier. Small: degree 16 and two polynomials for each part of the key, with the same primes and masks,
a rotation from a QR step, a pick that hashes high bits, and a stand-in verifier: the high bits w1 are sent whole and hashed, z lies under 2^19, and Az - ct lies within GAMMA2 + 2^17 of 2 GAMMA2 w1.
"""
from functools import lru_cache
from itertools import combinations
from math import ceil, isqrt, sqrt

import numpy as np
from scipy.stats import chi2

import _handed_world as hw
from _handed_world import EARLY, FANO, G, NU, P0, POWER, PS, Q, START, VARPI, ZETAS, basis, bits, fitted, fold, obj, rest_of, scales, shells, three, turn, weight, _mldsa, _steer
from _inputs_kit import flow
from _shared_fixed import TAILS

draw, pieces = lru_cache(60000)(hw.draw), lru_cache(20000)(hw.pieces)
GAMMA2, message_hash = (Q - 1) // 32, _mldsa.message_hash


def Hs(use, *parts, size=64): return flow(size, "handed/" + use, parts)
def same(a, b): return flow(16, a) == flow(16, b)


class Ring:
    def __init__(R, row, true):
        g = R.g = fitted(row, False)
        R.true, R.D, R.l, R.k, R.tau, n = true, *((256, 5, 6, 49) if true else (16, 2, 2, 6)), hw.ROWS[row][5]
        R.h, R.n1, R.n2 = R.D // 2, R.l * R.D, R.k * R.D
        R.g2, R.sigma, R.P, R.L = scales(g["L"], g["aim"])
        R.non = next(x for x in range(2, 99) if pow(x, (R.P - 1) // 2, R.P) != 1)
        R.p1, R.p2, R.pp, R.cell, R.level, R.bt = g["p1"], g["p2"], g["p1"] * g["p2"], g["cell"], g["level"], int(VARPI * g["b"])
        R.var0 = np.repeat([g["v1"], g["dev"][1]**2 // n - ceil(4.0**(23 - R.cell) / 12)], [R.l, R.k])[:, None].astype(float)
        R.Q = shells(g["aim"]) if true else [ceil(R.sigma**2 * chi2.isf(t, R.D)) for t in [*map(float, TAILS[1:16]), 2.0**-86]]
        R.x, R.tw, e = np.arange(-256, 257), np.exp(1j * np.pi * np.arange(R.D) / R.D), 256 // R.D
        R.AT = obj([[1 if t == 0 else (POWER[e * r * t % 512] + POWER[-e * r * t % 512]) % P0 for t in range(R.h)] for r in range(1, R.D, 2)])
        R.early = dict(u=(31, 1)), {y: (m, R.h if c == 128 else c) for y, (m, c) in EARLY.items()}
        R.late = {y: (m, R.D if c == 256 else c) for y, (m, c) in hw.LATE.items()}

    def fft(R, x): return np.fft.fft(x * R.tw.conj())
    def ifft(R, x): return (np.fft.ifft(x) * R.tw).real
    def circ(R, c): return np.array([np.concatenate([c[t::-1], -c[:t:-1]]) for t in range(R.D)])
    def times(R, c, x): return _mldsa.times(c, x) if R.true else (x.reshape(-1, R.D) @ R.circ(c).T).ravel()
    def form(R, c): return obj(R.times(c, hw.star(c))[:R.h] * np.array([1] + [2] * (R.h - 1)))
    def apply(R, O, a): return hw.apply(O, a, R.P) if R.true else obj(O) @ a % R.P
    def crt(R, *x): return (draw(R.p1, R.n1, *x, R.p1) * (R.p2 * pow(R.p2, -1, R.p1)) + draw(R.p2, R.n1, *x, R.p2) * (R.p1 * pow(R.p1, -1, R.p2))) % R.pp
    def index(R, D, level): return -(-G * ((int(D) << 40) + ceil((level + R.g["eta"]) / R.L * 2**40) * R.P) // (R.P << 40)) % G
    def shell(R, rank): return max(l for l in range(16) if rank < START[l])

    def mul(R, a, b):
        full = np.append(np.convolve(a, b), 0)
        return (full[:4] + R.non * full[4:]) % R.P

    def paired(R, c, h):
        if R.true:
            return hw.paired(c, h, R.P)
        g = obj(R.circ(c)).T @ h
        return np.concatenate([g[:1], g[1:R.h] - g[:R.h:-1]]) % R.P

    def shape(R, six):
        """A rest, given as six times its value, with its integer kappa; None if it fails the key check."""
        six = np.frombuffer(six, np.int64).reshape(-1, R.D)
        x, mirror = R.fft(six / 6), hw.mirror
        term = abs(x)**2 / R.var0
        goal = VARPI * np.sqrt(term.sum(0) / (1 - R.g["omega"]**2))
        k = np.rint(R.ifft(goal)[:R.h]).astype(np.int64)
        k[0] += int(np.ceil((goal - R.fft(mirror(k)).real).max())) + 1
        hat, sq = R.fft(mirror(k)).real / VARPI, np.convolve(mirror(k), mirror(k))
        h = obj((sq[:R.D] - np.append(sq[R.D:], 0))[:R.h])
        R1 = R.bt**2 - R.tau * h[0]
        two = 2**88 * R1, 2**36 * ((100 * R1)**2 - 2 * 4476**2 * (h[1:] @ h[1:]))
        if min(two) >= 0 and (not R.true or (term[:R.l].sum(0) <= R.g["rho"] * hat**2).all()):
            y, yy, z = map(obj, zip(*map(rest_of, two)))
            return dict(share=six[:R.l].ravel() * pow(6, -1, R.pp) % R.pp, x=x, hat=hat, k=obj(k), h=h, y=y, yy=yy, z=z)

    def latent(R, rng, l):
        lo, hi = (R.Q[l - 1] - 0.5 if l else -1), R.Q[l] - 0.5
        wide = max(1.0, (lo + hi) / 2 / (R.D * R.sigma**2)) if l > 4 else 1.0
        mass, t = np.exp(-R.x**2 / (2 * R.sigma**2 * wide)), (1 - 1 / wide) / (2 * R.sigma**2)
        while True:
            a = rng.choice(R.x, (64, R.D), p=mass / mass.sum())
            size = (a * a).sum(1) - rng.random(64)
            good = (size > lo) & (size <= hi) & (rng.random(64) < np.exp(-t * (size - lo)))
            if good.any():
                return a[good.argmax()]

    def nonce(R, rng, p, a, O, residue):
        """The first part from its own distribution, on the class, and then the second part given the first."""
        w, step, l, var = p["x"] / p["hat"], 1.7 * R.p1, R.l, R.var0 + 256
        centre = w * R.fft(np.linalg.solve(O.T / 2.0**NU, a / R.sigma))

        def thin(v, w):
            n0, e = R.fft(rng.standard_normal(w.shape) * sqrt(v)), (abs(w)**2).sum(0)
            return n0 - (1 - np.sqrt(np.maximum(1 - e / v, 0))) * w * (w.conj() * n0).sum(0) / e
        v1, v2, e1 = var[0, 0], var[-1, 0], (abs(w[:l])**2).sum(0)
        mid = R.ifft(centre[:l] + thin(v1 - step**2, w[:l])).ravel()
        base = np.rint((mid - residue) / R.p1)[:, None] + np.arange(-14, 15)
        mass = np.exp(-(base * R.p1 + (residue - mid)[:, None])**2 / (2 * step**2)).cumsum(1)
        y = (base[np.arange(R.n1), (mass < rng.random(R.n1)[:, None] * mass[:, -1:]).sum(1)] * R.p1 + residue).astype(np.int64)
        pull = (w[:l].conj() * (R.fft(y.reshape(l, R.D)) - centre[:l])).sum(0) / (v1 - e1)
        return np.concatenate([y, np.rint(R.ifft(centre[l:] - w[l:] * pull + thin(v2, w[l:] * np.sqrt(v1 / (v1 - e1))))).astype(np.int64).ravel()])

    @lru_cache(400)
    def rotation(R, tr, k, i):
        """(matrix, void). At the small size one string in 16 is void, and its matrix is three times too long."""
        if R.true:
            O = turn(np.stack([np.frombuffer(Hs("twist", tr, k, i, s, size=8 * 8800), "<u8") for s in range(4)], 1).ravel())
            return O, O is None
        x = Hs("twist", tr, k, i)
        O = np.linalg.qr(np.random.default_rng(list(x[:16])).standard_normal((R.D, R.D)))[0]
        return np.rint(O * 2.0**NU).astype(np.int64) * (3 if x[63] < 16 else 1), x[63] < 16

    def claim(R, x, shift, coins, shells):
        """All equations of one prover as <X, Y> = Z. It is affine in the entries, so it serves values and points alike."""
        X, Y, Z, b = [], [], 0, iter(coins)
        if "k" in x:
            w, kz, (b2, b3), R1 = obj([next(b) for _ in range(R.h)]), R.AT @ x["k"] % P0, (next(b), next(b)), R.bt**2 - R.tau * x["h"][0]
            X += [kz, x["y"], x["yy"], [R1], x["h"][1:]]
            Y += [w * kz, x["y"] * (b2, b3), x["yy"] * (b2, b3), [-b3 * 2**36 * 10**4 * R1], b3 * 2**37 * 4476**2 * x["h"][1:]]
            Z += w @ (R.AT @ x["h"] % P0) + b2 * (2**88 * R1 - x["z"][0]) - b3 * x["z"][1]
        for k, s in enumerate(shift):
            at = lambda y: x[y].reshape(len(shift), -1)[k]
            e, r, (b1, b3), w = np.append(1 - at("e").sum(), at("e")), x["u"][k] + s - 2**32 * x["w"][k], (next(b), next(b)), obj([next(b) for _ in range(16)])
            X += [at("a"), at("s"), e, [r], at("t"), at("tt")]
            Y += [4 * b1 * at("a"), b1 * at("s"), w * e, [-4 * b3 * (e @ obj(START[:16]) - e.sum() - r)], b3 * at("t"), b3 * at("tt")]
            Z += b1 * (4 * (e @ obj(shells)) + 1) + w @ e + b3
        X, Y = (np.concatenate([np.array(v, dtype=object) for v in u + [[last]]]) % P0 for u, last in ((X, x["last"]), (Y, 0)))
        fill = np.zeros((1 << (len(X) - 1).bit_length()) - len(X), dtype=object)
        return np.concatenate([X, fill]), np.concatenate([Y, fill]), Z % P0

    def levels(R, K, first): return (K * (R.D + 24) + first * (2 * R.h + 4)).bit_length()

    @lru_cache(16)
    def matrix(R, rho): return _mldsa.expand_a(PS, rho) if R.true else np.block([[R.circ(hw.draw(Q, R.D, "A", rho, r, s)) for s in range(R.l)] for r in range(R.k)])
    def image(R, rho, y): return _mldsa.mat_vec(R.matrix(rho), y, ZETAS) if R.true else R.matrix(rho) @ y % Q

    def record(R, rho, s):
        t = (R.image(rho, s[:R.n1]) + s[R.n1:]) % Q
        return dict(rho=rho, t=t, pk=_mldsa.pk_encode(rho, _mldsa.power2round(t)[0]) if R.true else Hs("pk", rho, t))

    @lru_cache(8)
    def steering(R, rho, t): return _steer.Key(PS, R.matrix(rho), _mldsa.power2round(np.frombuffer(t, np.int64))[1], R.g["dev"][1], flips=6)
    def ball(R, ct): return np.random.default_rng(list(ct[:16])).permutation([1 - 2 * (b & 1) for b in ct[16:16 + R.tau]] + [0] * (R.D - R.tau))

    @lru_cache(2000)
    def pick(R, rho, t, mu, w, plus, file):
        """Offset, high bits and challenge for the opened sum w and the shift. A file, at the small size only, adds an offset that reads its bytes and row 0."""
        plus = np.frombuffer(plus, np.int64)
        v = (np.frombuffer(w, np.int64) + R.image(rho, plus)) % Q
        if R.true:
            got = _steer.steer(R.steering(rho, t), mu, v)
            return got and dict(plus=plus + got[0], w1=got[1], ct=got[2], c=got[3])
        off = hw.draw(17, R.n1, "centre", file, v[:R.D].tobytes()) - 8 if file else 0 * plus
        w1 = ((v + R.image(rho, off)) % Q + GAMMA2) // (2 * GAMMA2) % 16
        ct = Hs("challenge", mu, w1, size=48)
        return dict(plus=plus + off, w1=w1, ct=ct, c=R.ball(ct))

    def combine(R, rec, pk, z): return _steer.combine(PS, R.matrix(rec["rho"]), _mldsa.power2round(rec["t"])[0], pk["w1"], pk["ct"], pk["c"], z % Q) if R.true else (pk["ct"], z, pk["w1"])

    def verify(R, rec, ctx, msg, sig):
        if R.true or not sig:
            return bool(sig) and _mldsa.stock_verify(PS, rec["pk"], ctx, msg, sig)
        ct, z, w1 = sig
        left = _mldsa.centred(R.image(rec["rho"], z) - R.times(R.ball(ct), rec["t"]) - 2 * GAMMA2 * w1)
        return ct == Hs("challenge", _mldsa.message_hash(rec["pk"], ctx, msg), w1, size=48) and abs(z).max() < 2**19 and abs(left).max() < GAMMA2 + 2**17

    def solve(R, dz, dc):
        """The short vector s with dc * s = dz modulo p'."""
        dz = (dz + R.pp // 2) % R.pp - R.pp // 2
        with np.errstate(all="ignore"):
            return np.nan_to_num(np.rint(R.ifft(R.fft(dz.reshape(-1, R.D)) / R.fft(dc)))).ravel()


ring = lru_cache(None)(Ring)
