"""Rows, rings, the key check, the leaf condition, tries, pads and strings for glaze_grid_inputs.py (proofs/glaze-grid-nonce.md, sections 2 to 4), in floating point."""
import os
from itertools import combinations

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from numba import njit

from _few import rime
from _inputs_kit import *

ST, ML = rime("_steer"), rime("_mldsa")
ST.FILTER[87] = 1507
PS, Q, P1, P, UNIT = ML.SETS[87], ML.Q, 2**20 - 3, 2**31 - 1, 64
LN2, LNM, CAP, D = np.log(2), np.log(9 / 4), 2**8, 2
SMALL = dict(n=8, l=3, k=2, tau=3, widths=(27, 10), omega=0.05, t=0.02, word=8, B=0.05, level=45, K=3)
FULL = dict(n=256, l=7, k=8, tau=60, widths=(1.0, 0.7), omega=0.03, t=0.0005, word=16, B=0.034, level=32, K=3)
row = lambda size, signers, dev, counts, file="grid", **more: dict(size, T=3, N=4, signers=signers, dev=dev, counts=counts, file=file) | more
DEV = (70000, 60000, 110000)
ROWS = {1: row(SMALL, 3, DEV, (132, 96)), 2: row(SMALL, 4, DEV, (176, 124)), 4: row(SMALL, 4, DEV, (176, 124), widths=(20, 7)),
        5: row(SMALL, 3, DEV, (132, 96), K=3000), 6: row(SMALL, 3, (60000, 50000, 90000), (2048, 2048), "other", K=3000), 7: row(SMALL, 3, DEV, (352, 192), widths=(8, 30)), 8: row(SMALL, 2, DEV, (132, 96), T=2, N=3),
        9: row(SMALL, 3, (60000, 50000, 90000), (176, 124), K=3000),
        11: row(FULL, 3, (105000, 20000, 20000), (528, 528, 528, 528, 682, 682, 682, 992)), 12: row(FULL, 4, (105000, 20000, 20000), (682, 682, 682, 682, 682, 768, 992, 1056))}


def mask(S): return sum(1 << j for j in set(S))
def num(*a): return int.from_bytes(flow(16, *a), "little")
def rng(*a): return np.random.default_rng(num(*a))
def klass(r): return r["n"], r["widths"], r["T"], r["N"]
def narrower(a, b): return any(x < y for x, y in zip(a, b))
def drawn(r): return list(range(r["l"])) + [r["l"] + j % r["k"] for j in range(1, r["k"] + 1)]  # polynomials in the order of drawing: row 0 of the image is last
def theta(s): return 2 * sum(np.exp(-2 * np.pi**2 * i * i * s) for i in range(1, 7))
def turn(n): return np.exp(1j * np.pi * np.arange(n) / n)
def roots(a): return np.fft.fft(a * turn(a.shape[-1]))
def coef(a): return (np.fft.ifft(a) / turn(a.shape[-1])).real


def matrix(a):
    """The product by the ring element a, as a matrix on coefficients."""
    n = len(a)
    i = np.arange(n)[:, None] - np.arange(n)
    return a[i % n] * np.where(i < 0, -1, 1)


def deviations(r, cells=False):
    """By polynomial, in the order of drawing. With cells, the term of the joined form is taken off."""
    d1, d2, d0 = r["dev"]
    return np.sqrt(np.array([d1] * r["l"] + [d2] * (r["k"] - 1) + [d0])**2 / r["signers"] - np.repeat([0, cells * 4092**2 / 12], [r["l"], r["k"]]))


def check(x, r, cells=False, first=False):
    """The key check on a rest in the order of drawing. It gives kappa as integers, or None. With first, the wide variance goes to the first polynomial in this order."""
    var = deviations(r, cells)**2 - 256
    var[r["l"]:] = np.roll(var[r["l"]:], int(first))
    gamma = (abs(roots(x))**2 / var[:, None]).sum(0)
    k = np.sqrt((1 + r["t"]) * gamma / (1 - r["omega"]))
    top = r["tau"] * (k**2).max() if r["n"] < 256 else 60 * (k**2).mean() + 54.9 * (k**2).std()
    return np.rint(coef(k) * 2**44).astype(np.int64) if top <= r["B"]**2 else None


def tree(lam):
    """Leaves in the order of the walk, their variances, and the map from their residuals to the values at the roots."""
    n = len(lam)
    if n == 1:
        return np.zeros(1, np.int64), lam, np.ones((1, 1), complex)
    h = n // 2
    z, m = np.exp(1j * np.pi * (1 - 2 * np.arange(h)) / n)[:, None], (lam[:h] + lam[h:]) / 2
    (o, v0, r0), (_, v1, r1) = tree(m), tree(lam[:h] * lam[h:] / m)
    even, odd = np.hstack([r0, 0 * r1]), np.hstack([((lam[:h] - lam[h:]) / (2 * m))[:, None] / z * r0, r1])
    return np.concatenate([2 * o, 2 * o + 1]), np.concatenate([v0, v1]), np.vstack([even + z * odd, even - z * odd])


def spectra(x, kappa, r):
    sig, k = deviations(r), roots(kappa / 2**44).real
    u = np.sqrt(1 + r["t"]) * roots(x) / sig[:, None] / k
    s = np.cumsum(abs(u)**2, 0)[r["l"] - 1:]
    return sig, k, u, s, sig[r["l"]:, None]**2 * (1 - s[1:]) / (1 - s[:-1])


def leaf_sum(x, kappa, r):
    s, lam = spectra(x, kappa, r)[3:]
    return np.log1p(theta(np.array([tree(a)[1] for a in lam]) / ((Q - 1) // np.array(r["counts"]))[:, None]**2)).sum() if s.max() < 1 else np.inf


def words(x, kappa, r, flat=False, whole=False, own=False):
    """All that a load forms for the tries. flat: no tree. whole: the shape of step 1 from all parts. own: the own sum in place of ln M."""
    sig, k, u, s, lam = spectra(x, kappa, r)
    l, n, trees = r["l"], r["n"], [tree(a) for a in lam]
    order = trees[0][0]
    walk = np.array([np.eye(n) if flat else coef(t[2].T).T[order] for t in trees])
    v = np.array([np.full(n, a.mean()) if flat else t[1] for a, t in zip(lam, trees)])
    least = np.log1p(theta(v / ((Q - 1) // np.array(r["counts"]))[:, None]**2))
    s1 = s[-1] if whole else s[0]
    return dict(sig=sig, order=order, walk=walk, v=v, least=least, m=least + (0 if own else (LNM - least.sum()) / least.size), kappa=k, u=u, s=s,
                U=np.array([matrix(coef(a)) for a in u]), pull=np.array([matrix(coef(sig[l + j] * u[l + j] / (1 - s[j]))) for j in range(r["k"])]),
                phi=matrix(coef((1 - np.sqrt(1 - s1)) / s1)), lift=np.sqrt(1 + r["t"]))


@njit(cache=False)
def tries(g, A, sig, U, pull, phi, walk, order, v, m, counts, lift, normal, coin, cap, each, level, new_y, new_bytes, erase, send_last):
    """All attempts of a block. A try reads the next row of normal and of coin. It gives nonces, indices, counts of tries, the first miss of each try and the failed values."""
    K, k, n = g.shape[0], len(counts), U.shape[1]
    l = U.shape[0] - k
    y, idx, res, count = np.zeros((K, l + k, n), np.int64), np.zeros((K, k, n), np.int64), np.zeros((K, k, n)), np.zeros(K, np.int64)
    first, failed, whose, at = np.full(len(coin), -1), np.zeros((len(coin), l, n), np.int64), np.full(len(coin), -1), 0
    chance, place, index, r = np.zeros(64), np.zeros(64), np.zeros(64, np.int64), np.zeros(n)
    for a in range(K):
        start, mean = at, np.zeros((l + k, n))
        for i in range(l + k):
            mean[i] = sig[i] * lift * (U[i] @ g[a])
        while True:
            if at == len(coin):
                return False, y, idx, res, count, first, failed, whose
            w, c = normal[at if new_y and new_bytes else start], coin[at if new_bytes else start]
            t = np.zeros(n)
            for i in range(l):
                t += U[i].T @ w[i]
            t, acc = phi @ t, np.zeros(n)
            for i in range(l):
                y[a, i] = np.rint(mean[i] + sig[i] * (w[i] - U[i] @ t)).astype(np.int64)
                acc += U[i].T @ ((y[a, i] - mean[i]) / sig[i])
            miss = -1
            for j in range(k):
                N, centre = counts[j], mean[l + j] - pull[j] @ acc
                d = 8380416 // N
                side = min(int(12 * sig[l + j] / d) + 2, 31)
                for p in range(n):
                    e = order[p]
                    b = 0
                    for i in range(l):
                        for s in range(n):
                            b += A[j, e, i * n + s] * y[a, i, s]
                    b %= 8380417
                    cp = centre[e]
                    for s in range(p):
                        cp += walk[j, p, s] * r[s]
                    u = (b + cp) % 8380417
                    near, total, best = int(np.rint(u / d)), 0.0, 0
                    for s in range(2 * side + 1):
                        i = near + s - side
                        index[s], place[s] = i % N, (i % N) * d + (i // N) * 8380417 - u
                        total += d / np.sqrt(2 * np.pi * v[j, p]) * np.exp(-place[s]**2 / (2 * v[j, p]) - m[j, p])
                        chance[s] = total
                        best = s if abs(place[s]) < abs(place[best]) else best
                    x, pick = c[j, p] * (1.0 if level else total), best
                    if x < total:
                        pick = 0
                        while chance[pick] <= x:
                            pick += 1
                    elif miss < 0:
                        miss = j * n + p
                    r[p], res[a, j, p], idx[a, j, e], y[a, l + j, e] = place[pick], place[pick], index[pick], int(np.rint(cp + place[pick]))
                acc += U[l + j].T @ ((y[a, l + j] - mean[l + j]) / sig[l + j])
            first[at], whose[at] = miss, a
            count[a] += 1
            at += 1
            if miss < 0:
                break
            if not erase:
                failed[at - 1] = y[a, :l]
            if (count[a] if each else at - a) == cap:
                if send_last:
                    break
                return False, y, idx, res, count, first, failed, whose
    return True, y, idx, res, count, first, failed, whose


def pad(r, counts, uniform, *name):
    """Indices from a stream of words. A word past the last whole multiple is dropped."""
    size, n, out, at = r["word"] // 8, r["n"], [], 0
    w = np.frombuffer(flow(size * 4 * n * len(counts), *name), "<u%d" % size).astype(np.int64)
    for N in counts:
        kept = at + np.flatnonzero(w[at:] < (N * (2**r["word"] // N) if uniform else 2**r["word"]))[:n]
        out.append(w[kept] % N)
        at = kept[-1] + 1
    return np.array(out)


def length(N, n): return ((N**n - 1).bit_length() + 7) // 8
def value(a, N): return functools.reduce(lambda s, x: s * N + int(x), a[::-1], 0)
def pack(x, counts): return b"".join(value(a, N).to_bytes(length(N, len(a)), "little") for a, N in zip(x, counts))


def unpack(s, counts, n, how="refuse"):
    """Indices from strings. A malformed string gives None, or two builds that do not refuse it read it in two ways."""
    out, at = [], 0
    for N in counts:
        x, at, a = int.from_bytes(s[at:at + length(N, n)], "little"), at + length(N, n), []
        if x >= N**n or len(s) < at:
            if how == "refuse":
                return None
            x = x % N**n if how == "wrap" else N**n - 1
        for _ in range(n):
            x, e = divmod(x, N)
            a.append(e)
        out.append(a)
    return np.array(out, np.int64)


def summed(s, r, counts):
    """W, in the rows of the format."""
    return np.roll((s * ((Q - 1) // np.array(counts))[:, None] - (r["signers"] - 1) // 2) % Q, 1, 0)


class Public:
    """Matrix, public key, steering and the test of a signature. The small ring hashes W for its challenge."""

    def __init__(a, r, seed, key=None, t=None):
        n, l, k = r["n"], r["l"], r["k"]
        a.r, a.seed, a.full = r, seed, n == 256
        if a.full:
            a.ahat = ML.expand_a(PS, seed)
            cells = [[ML.intt(a.ahat[i, j], ML.ZETAS) for j in range(l)] for i in range(k)]
        else:
            cells = rng("A", seed).integers(0, Q, (k, l, n))
        a.A = np.array([np.hstack([matrix(x) for x in c]) % Q for c in cells])
        a.t = t if key is None else (a.A @ key[:l].ravel() + key[l:]) % Q
        a.walked = np.ascontiguousarray(np.roll(a.A, -1, 0))
        if a.full:
            a.t1, t0 = ML.power2round(a.t.ravel())
            a.pk, a.tables = ML.pk_encode(seed, a.t1), key is None and ST.Key(PS, a.ahat, t0, r["dev"][1], flips=6)  # a dealer does not steer
        else:
            a.pk = H("pk", seed, a.t)

    def ball(a, ct):
        if a.full:
            c = ML.sample_in_ball(PS, ct)
            return c if ST.admissible(PS, c) else None
        g, c = rng("ball", ct), np.zeros(a.r["n"], np.int64)
        c[g.choice(len(c), a.r["tau"], replace=False)] = g.choice([-1, 1], a.r["tau"])
        return c if any(ct) else None

    def steer(a, file, mu, w):
        if not a.full:
            return flow(64, "pick", file, mu, w), w
        pick = ST.steer(a.tables, mu, w.ravel())
        return pick and (pick[2], pick)

    def digest(a, msg): return ML.message_hash(a.pk, b"", msg)

    def combine(a, pick, z, msg):
        c, z = a.ball(pick[0]), sum(z)
        if not a.full:
            z = (z + P1 // 2) % P1 - P1 // 2
            return abs(ML.centred(pick[1] - a.A @ z.ravel() + a.t @ matrix(c).T)).max() < 6 * max(a.r["dev"][1:])
        z = (z.ravel() + pick[1][0] + P1 // 2) % P1 - P1 // 2
        sig = ST.combine(PS, a.ahat, a.t1, pick[1][1], pick[0], c, z % Q)
        return sig and (ML.stock_verify(PS, a.pk, b"", msg, sig) and not ML.stock_verify(PS, a.pk, b"", msg + b"x", sig) or "refused")
