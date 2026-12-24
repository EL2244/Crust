#!/usr/bin/env python3
"""What leaked multipliers, centres and unanswered nonces give away on a shaped nonce (proofs/rime-earned-nearer.md), at 17 of 25 beside sixteen cheaters.
Run: python3 attacks-earned-nearer-shaped.py      (about six minutes on four cores)

Key, rest, widths, M and the variance of the multiplier are those of row 21 of variants/earned_nearer_shaped_nonce_toy.py, which is not priced. The lone honest signer draws
a multiplier and a nonce about its centre, and runs the test of the proof. Ideal: nonces are real normals with no grid, no place is refined, challenges
pass no filter, and all runs at the 128 roots. The cheaters read each response with their masks and shares taken off. They are also handed the exact key
less the rest, which follows from what the proof hands out and which responses show only up to an error. A key counts if it signs for the verifier of the package cryptography."""
import hashlib
import importlib
import sys
from math import log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numba import njit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
toy, public = map(importlib.import_module, ("earned_nearer_shaped_nonce_toy", "_rime_earned_public"))
ML, TWIST, Z = public.ML, public.TWIST, public.Z
Q, GRID, BATCH = ML.Q, 1024 * 2520, 2048
K = toy.deal(21)
R, V = K.row, toy.SHAPE[21]
X = np.rint(K.truth(16, tuple(range(17))) * GRID).astype(np.int64)      # the rest on the grid of Keys
HANDED = K.s * GRID - X
checks = []
def check(name, holds): checks.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
def roots(a): return np.fft.fft(a.reshape(-1, 256) * TWIST)[:, 1:129]      # one root of each conjugate pair
def back(f): return (np.fft.ifft(np.pad(f, ((0, 0), (1, 127)))) / TWIST).real.ravel() * 2
VAR = 1 / toy.weights(R)[::256]
XR, SR = roots(X / GRID), roots(K.s[:R.n1])
H1, H2 = ((abs(XR[p]) ** 2 / VAR[p, None]).sum(0) for p in (slice(7), slice(7, 15)))


def forges(s1, message=b"never approved"):
    rng, mu = np.random.default_rng(0), K.mu(b"", message)
    for _ in range(100):
        y = rng.integers(-2 ** 18, 2 ** 18, R.n1)
        w1 = ML.decompose(R.ps, K.image(y))[0]
        ct = hashlib.shake_256(mu + ML.w1_encode(R.ps, w1)).digest(64)
        c = ML.sample_in_ball(R.ps, ct)
        sig = K.combine(w1, ct, c, y + ML.times(c, s1))
        if sig:
            return ML.stock_verify(R.ps, K.pk, b"", message, sig)
    return False


@njit
def challenges(seed, count):
    np.random.seed(seed)
    c = np.zeros((count, 256))
    for j in range(count):
        left = 59
        while left:
            at = np.random.randint(1, 256)
            if c[j, at] == 0: c[j, at] = 2 * np.random.randint(2) - 1; left -= 1
    return c


@njit
def theta(g, a, c, h, v, lm):
    """The exponent of the test, from gamma, the multiplier, the challenge and H at the roots."""
    out = -lm
    for k in range(128):
        g2 = abs(g[k]) ** 2
        out += np.log1p(v * h[k]) + (-(c[k] * np.conj(g[k])).real - h[k] * abs(c[k]) ** 2 / 2 + v * h[k] * (a[k] * np.conj(g[k])).real - v / 2 * g2 - v * v / 2 * h[k] * g2) / 128
    return out


@njit
def attempts(a, c, e, e2, coins, x, s, h1, h2, var, v, lm, sums):
    """The honest signer's draws and tests. For each flagged attempt the sums take the response times the own multiplier and times that of the attempt before, and the nonce times the challenge. For each other attempt they take the nonce times its multiplier."""
    y, g, flags = np.empty((7, 128), np.complex128), np.empty(128, np.complex128), 0
    for j in range(len(a)):
        for k in range(128):
            g[k] = h2[k] * a[j, k] + sqrt(128 * h2[k]) * e2[j, k]
        for l in range(7):
            for k in range(128):
                y[l, k] = x[l, k] * a[j, k] + sqrt(128 * var[l]) * e[j, l, k]
                g[k] += np.conj(x[l, k]) * y[l, k] / var[l]
        if np.log(coins[j]) <= theta(g, a[j], c[j], h1 + h2, v, lm):
            flags += 1
            for l in range(7):
                for k in range(128):
                    z = y[l, k] + c[j, k] * s[l, k]
                    sums[0, l, k] += np.conj(a[j, k]) * z
                    sums[1, l, k] += np.conj(a[j - 1, k]) * z
                    sums[2, l, k] -= np.conj(c[j, k]) * y[l, k]
        else:
            for l in range(7):
                for k in range(128):
                    sums[3, l, k] += np.conj(a[j, k]) * y[l, k]
    return flags


def normals(rng, *shape): return rng.standard_normal((*shape, 2), np.float32).view(np.complex64)[..., 0]
def work(job):
    rng, sums, flags = np.random.default_rng(job[0]), np.zeros((4, 7, 128), complex), 0
    for b in range(job[1] // BATCH):
        a, c = roots(np.rint(rng.standard_normal((BATCH, 256)) * sqrt(V))), roots(challenges(rng.integers(2 ** 31), BATCH))
        flags += attempts(a, c, normals(rng, BATCH, 7, 128), normals(rng, BATCH, 128), rng.random(BATCH), XR[:7], SR, H1, H2, VAR, V, log(R.M), sums)
    return sums, flags


def unread(job):
    """Nonces that meet no challenge, at a multiple of the variance of the multiplier: the squared sine between the rest and the first eigenvector, and the first eigenvalue less 1 over vH, in the mean over roots."""
    more, count = job
    rng, white, cov = np.random.default_rng(count + more), XR / np.sqrt(VAR)[:, None], np.zeros((128, 15, 15), complex)
    for b in range(count // BATCH):
        y = normals(rng, 128, 15, BATCH) + white.T[:, :, None] * normals(rng, 128, 1, BATCH) * sqrt(more * V)
        cov += y @ y.conj().transpose(0, 2, 1)
    size, top = (x[..., -1] for x in np.linalg.eigh(cov / (2 * count)))
    return 1 - (abs((top.conj() * white.T).sum(1)) ** 2 / (H1 + H2)).mean(), ((size - 1) / (max(more, 1) * V * (H1 + H2))).mean()


def from_centre(centre, handed):
    """The multiplier from the image of the centre over the image of the rest, modulo q, and then the rest."""
    image = lambda v: (K.image(v[:R.n1]) + v[R.n1:])[:256] % Q
    t = ((K.t1 << 13) + K.t0)[:256]
    over = ML.ntt((t * GRID - image(handed)) % Q, Z)
    a = ML.centred(ML.intt(ML.ntt(image(centre), Z) * np.array([pow(int(u), -1, Q) for u in over]) % Q, Z))
    return np.rint((back(roots(centre) / roots(a)) + handed)[:R.n1] / GRID).astype(np.int64)


if __name__ == "__main__":
    rng, U, w = np.random.default_rng(1), toy.multiples(X / GRID), toy.weights(R)
    Hm, apart = U.T @ (w[:, None] * U), []
    for c in challenges(1, 5):
        a = np.rint(rng.standard_normal(256) * sqrt(V))
        g = U.T @ (w * (U @ a + rng.standard_normal(3840) / np.sqrt(w)))
        apart.append(abs(-c @ g - c @ Hm @ c / 2 + toy.shape(Hm, g, a, V) - log(R.M) - theta(roots(g)[0], roots(a)[0], roots(c)[0], H1 + H2, V, log(R.M))))
    check("the exponent at the roots is that of the toy on five draws, and the true key signs", max(apart) < 1e-9 and forges(K.s[:R.n1]))
    x1, key = X[:R.n1] / GRID, lambda guess: np.rint(HANDED[:R.n1] / GRID + guess).astype(np.int64)
    error = lambda guess: ((guess - x1) ** 2).mean()
    with Pool(4) as pool:
        done, blind = pool.map(work, [(j, 2 ** (16 if j < 4 else 18 if j < 7 else 20)) for j in range(22)], 1), pool.map(unread, [(0, 2 ** 14), (1024, 2 ** 14), (1024, 2 ** 16), (256, 2 ** 18)], 1)
    print("1. log2 of the responses | multipliers beside responses: squared error on the first part of the rest; V1 / 256 v n; wrong values of s1; forgery | control, the multiplier of another attempt: the same | flagged nonces that are not answered: error; V1 / 59 n | refused nonces beside their multipliers: log2 of their number; error; its rule")
    got = []
    for upto, made in ((4, 18), (7, 20), (10, 22), (22, 24)):
        sums, n = sum(x[0] for x in done[:upto]), sum(x[1] for x in done[:upto])
        own, other, nonce = back(sums[0]) / (256 * V * n), back(sums[1]) / (256 * V * n), back(sums[2]) / (59 * n)
        left = 2 ** made - n
        both = back(sums[3]) / (256 * V * left)
        line = lambda g: "%.3f; %.3f; %d; %s" % (error(g), R.v1 / (256 * V * n), (key(g) != K.s[:R.n1]).sum(), forges(key(g)))
        got.append((error(own) * 256 * V * n / R.v1, error(nonce) * 59 * n / R.v1, forges(key(own)), error(other) - R.v1 / (256 * V * n), forges(key(other)), error(both) * 256 * V * left / R.v1))
        print("   %.1f | %s | %s | %.2f; %.2f | %.1f; %.3f; %.3f" % (log2(n), line(own), line(other), error(nonce), R.v1 / (59 * n), log2(left), error(both), R.v1 / (256 * V * left)))
    print("   flags times M: %.3f; mean square of the first part of the rest: %.2f" % (n / 2 ** 24 * R.M, (x1 ** 2).mean()))
    check("the three errors follow their rules within a tenth at each size, and the multipliers give the key at the last", all(abs(x[j] - 1) < .1 for x in got for j in (0, 1, 5)) and got[-1][2])
    check("control: other multipliers leave the whole rest and give no key", all(abs(x[3] / (x1 ** 2).mean() - 1) < .1 and not x[4] for x in got))
    print("   scaled by these rules, a deviation of 0.1 takes 2^%.1f multipliers with responses or nonces, or 2^%.1f flagged nonces alone (2^%.1f at the variance of the scored rows), whose rule reads no multiplier; responses show the handed difference at this deviation after 2^%.1f"
          % (log2(R.v1 / (256 * V * .01)), log2(R.v1 / (59 * .01)), log2(R.va / (59 * .01)), log2(R.v1 / (59 * .01))))
    a = np.rint(rng.standard_normal(256) * sqrt(V)).astype(np.int64)
    centre = ML.times(a, X)
    found = [forges(x) for x in (from_centre(centre, HANDED), from_centre(np.rint(centre / GRID).astype(np.int64) * GRID, HANDED), from_centre(centre, HANDED + (np.arange(3840) == 0)), key(0))]
    print("2. forgery by an inversion modulo q, from one exact centre beside the exact difference: %s; from this centre in whole numbers: %s; with the difference off by one step of its grid at one place of its first part: %s; from the difference alone: %s" % tuple(found))
    check("one exact centre gives the key beside the exact difference, and the controls do not", found == [True, False, False, False])
    rule = lambda more, n: (14 * (1 + more * V * (H1 + H2)) / (n * (more * V * (H1 + H2)) ** 2)).mean()
    print("3. nonces that met no challenge: squared sine to the rest, in the mean over roots; the rule 14 (1 + vH) / n (vH)^2; first eigenvalue less 1 over vH")
    print("   no multiplier, 2^14 nonces: %.3f (14/15 by chance)" % blind[0][0])
    sizes = ((1024, 14), (1024, 16), (256, 18))
    for (more, e), x in zip(sizes, blind[1:]):
        print("   %d times the variance v, 2^%d nonces: %.4f; %.4f; %.2f" % (more, e, x[0], rule(more, 2 ** e), x[1]))
    check("the rule holds within a tenth at three sizes, and the control shows nothing", all(abs(x[0] / rule(m, 2 ** e) - 1) < .1 and abs(x[1] - 1) < .1 for (m, e), x in zip(sizes, blind[1:])) and blind[0][0] > .9)
    print("   scaled to v itself, a squared sine of 0.01 takes 2^%.1f nonces. Direction and size leave one factor of size 1 open at each root, which the distribution of these nonces does not read." % log2(rule(1, 1) / .01))
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
