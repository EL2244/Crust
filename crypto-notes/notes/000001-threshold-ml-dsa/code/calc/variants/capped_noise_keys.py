"""The sharing of the key and the two checks of its dealer, for the rows of local tests beside dealt noise in capped_noise.py.

Run: python3 capped_noise_keys.py [--write WORKERS]

Part 1 splits the precision of the hidden piece between its own variance and the noises of groups, so that a rest is shortest at varrho^2 = 1 (sharing() of rime_capped_any.py).
It rounds a piece to two places and a noise to one, and raises the noise of pairs by 0.1 until varrho^2 >= 1 holds in exact numbers. The weights are least squares at the rounded variances, in steps of 2^-20.
Part 2 draws keys at these variances and runs both checks on all signer sets and subsets, at the widths and bounds of each row of _capped_noise_tables.txt. One key serves all rows of its size.
For rests r_i with polynomials r_im of variance V_m, put a^ij = sum_m (r_im r_jm* + r_jm r_im*) / 2 V_m. The first check asks 49 a^ii_0 + 2 (1250 sum_d (a^ii_d)^2)^(1/2) <= B^2 for each rest, at V_m less the reserve.
The second asks 49 l + 2 (1250 u)^(1/2) <= lambda_1 (1 + chi (h - 1)) B^2 for each subset of h >= 2 signers. Here l is the largest eigenvalue of the matrix of the a^ij_0, and u that of the Gram matrix of the vectors (a^ij_d), d = 1 to 127, i <= j, times sqrt 2 off the diagonal.
Pieces and noises are real normals in place of grid Gaussians, and the checks run in floating point, with no rounding up of eigenvalues.
The whole run takes under one core-hour. --write stores it in _capped_noise_keys.txt by blocks of 40 keys, and the plain run reads this file and draws the first block of each size again.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, log2, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.stats import beta

import _capped_joint_glaze as GL
from _capped_noise import V0, here, rows
from rime_capped_any import sharing

KEYS, BLOCK, DATA, checks = {(4, 7): 1000, (5, 9): 1000, (6, 11): 1000, (7, 13): 200, (7, 10): 1000}, 40, here / "_capped_noise_keys.txt", []
ROWS = {k: [r for r in rows().values() if (r.T, r.N) == k] for k in KEYS}
ANGLE = np.pi * (2 * np.arange(128) + 1) / 256
FORWARD, BACK = np.hstack([f(np.outer(np.arange(256), ANGLE)) for f in (np.cos, np.sin)]), np.cos(np.outer(ANGLE, np.arange(128))) / 128
member = lambda sets, N: np.array([[i in s for i in range(N)] for s in sets], np.int32)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def keeps(T, N, piece, noise): return 1 / (1 / piece + sum(comb(N - T + 1, s) / x for s, x in noise.items()))      # Lemma 3 of proofs/rime-wider.md at f = T - 1


@lru_cache(None)
def rounded(T, N):
    _, piece, noise = sharing(T, N); piece, noise = Fraction(round(100 * piece), 100), {s: Fraction(round(10 * x), 10) for s, x in noise.items()}
    while keeps(T, N, piece, noise) < 1: noise[2] += Fraction(1, 10)
    return piece, noise


def least(T, N):
    """The least variance of a rest over groups of all sizes from 1 to N - T + 1. It is convex in the weights and the split together, and each turn solves one of them exactly."""
    g = N - T + 1; _, cnt, M, feats = GL.feats_for(T, N, T, [(s, 0) for s in range(1, g + 1)]); F, t, n = np.array([x for _, x, _ in feats]), *(np.array([x[i] for x in feats]) for i in (0, 2))
    cost, p = np.array([comb(g, s) for s in range(1, g + 1)]), np.full(g + 1, 1 / (g + 1))
    for _ in range(40000):
        d = np.sqrt(p[1 + t] / (n * cost[t])); A = (F * np.sqrt(cnt / p[0])).T * d; b = d * np.linalg.solve(A.T @ A + np.eye(len(d)), A.T @ (M * np.sqrt(cnt / p[0])))
        root = np.sqrt(np.append(cnt @ (M - b @ F)**2, np.bincount(t, b * b * n, g) * cost)); p = root / root.sum()
    return root.sum()**2


@lru_cache(None)
def layout(T, N):
    """The deviations of pieces and noises, and for each party its signer sets, its place in them, what it holds, and the weights of these in its rests (ShareAndRest, with several sizes)."""
    piece, noise = rounded(T, N); sizes = list(noise); A, cnt, M, feats = GL.feats_for(T, N, T, [(s, 0) for s in sizes]); F, sq = np.array([x for _, x, _ in feats]), np.sqrt(float(piece) * cnt)
    b = np.linalg.lstsq(np.vstack([(F * sq).T, np.diag([sqrt(n * noise[sizes[t]]) for t, _, n in feats])]), np.append(M * sq, np.zeros(len(feats))), rcond=None)[0]
    b = np.rint(b * 2**20) / 2**20; on_piece, on_group = np.zeros(T), np.zeros((N + 1, T)); on_piece[A] = M - b @ F
    for (s, a), x in zip([(s, a) for s in sizes for a in range(s) if comb(T - 1, a) * comb(N - T, s - 1 - a)], b): on_group[s, a] = x
    S, U, G = member(combinations(range(N), T), N), member(combinations(range(N), T - 1), N), member([x for s in sizes for x in combinations(range(N), s)], N)      # U lacks its piece
    dev, out = np.sqrt(np.append(np.full(len(U), float(piece)), [float(noise[s]) for s in G.sum(1)])), []
    for i in range(N):
        s, u, g = np.flatnonzero(S[:, i]), np.flatnonzero(1 - U[:, i]), np.flatnonzero(G[:, i])
        out.append((s, S[s, :i].sum(1), np.append(u, len(U) + g), np.hstack([on_piece[S[s] @ U[u].T], -on_group[G[g].sum(1), S[s] @ G[g].T - 1]]).astype(np.float32)))
    return dev, out, (S, U, G, on_group)


def rests(T, N, x):
    out = np.empty((comb(N, T), T, x.shape[1]), np.float32)
    for s, place, held, W in layout(T, N)[1]: out[s, place] = W @ x[held]
    return out


def draw(T, N, key, widen=1.0): dev = layout(T, N)[0]; return np.random.default_rng([T, N, key]).standard_normal((len(dev), 2816), np.float32) * (widen * dev).astype(np.float32)[:, None]


def worst(job):
    """For each row of the size, the largest value over its bound in the first check and, for h = 2 to T, in the second."""
    T, N, key, widen, slope = job; x = draw(T, N, key, widen); X = rests(T, N, (x.reshape(-1, 256) @ FORWARD.astype(np.float32)).reshape(len(x), -1)); I, J = np.triu_indices(T)
    P = np.stack([(X[:, i] * X[:, j]).reshape(-1, 11, 2, 128).sum(2, dtype=float) for i, j in zip(I, J)], 1); one, two = P[:, :, :5].sum(2) @ BACK, P[:, :, 5:].sum(2) @ BACK
    at = np.zeros((T, T), int); at[I, J] = at[J, I] = np.arange(len(I)); out = []
    for r in ROWS[T, N]:
        a = (one * r.a1**2 / (r.V1 - 32 * V0) + two * r.a2**2 / (r.V2 - V0))[:, I == J]; w = [((49 * a[..., 0] + 2 * np.sqrt(1250 * (a[..., 1:]**2).sum(-1))) / r.B**2).max()]
        a = one * r.a1**2 / r.V1 + two * r.a2**2 / r.V2; m = a[..., 1:] * np.where(I == J, 1, sqrt(2))[:, None]; gram = m @ m.transpose(0, 2, 1)
        for h in range(2, T + 1):
            sub = np.array(list(combinations(range(T), h))); i, j = np.triu_indices(h); q = at[sub[:, i], sub[:, j]]
            top = 49 * np.linalg.eigvalsh(a[..., 0][:, at[sub[:, :, None], sub[:, None]]])[..., -1] + 2 * np.sqrt(1250 * np.linalg.eigvalsh(gram[:, q[:, :, None], q[:, None]])[..., -1])
            w.append(top.max() / r.B**2 / (r.lam[0] * (1 + slope * r.cx * (h - 1))))
        out.append(w)
    return np.array(out)


def block(pool, T, N, n, widen=1.0, slope=1.0):
    """For each row: keys that pass both checks, fail the first, fail the second, and the largest values over their bounds. Then the keys that pass on all rows."""
    w = np.array(pool.map(worst, [(T, N, k, widen, slope) for k in range(n * BLOCK, (n + 1) * BLOCK)], 1))
    return np.append(np.hstack([np.stack([(w.max(2) <= 1).sum(0), (w[..., 0] > 1).sum(0), (w[..., 1:].max(2) > 1).sum(0)], 1), w.max(0).round(4)]).ravel(), (w.max((1, 2)) <= 1).sum())


if __name__ == "__main__":
    for k in KEYS: layout(*k)
    if "--write" in sys.argv:
        with Pool(int(sys.argv[-1])) as pool, open(DATA, "w") as f:
            print("# python3 capped_noise_keys.py --write WORKERS | T N block, then for each row: pass, fail the first check, fail the second, largest value over its bound for h = 1 to T; last, pass on all rows", file=f)
            for (T, N), n in KEYS.items():
                for b in range(n // BLOCK): print(T, N, b, *("%g" % y for y in block(pool, T, N, b)), file=f, flush=True)
        sys.exit(0)
    print("1. T of N: the fit (rest; piece; noise by group size) | rounded (piece; noises), varrho^2, and at these values the variance of a rest and the correlation of two rests in one set")
    near, rule, same = [], [], []
    for T, N in KEYS:
        m, piece, noise = sharing(T, N); p, z = rounded(T, N); dev, parts, (S, U, G, on_group) = layout(T, N); W = np.zeros((T, len(dev)))
        for s, place, held, w in parts[:T]: W[place[0], held] = w[0]      # the first set holds the parties 0 to T - 1
        C = (W * dev**2) @ W.T; b = G[:, 0] * on_group[G.sum(1), np.maximum(G @ S[0] - 1, 0)]
        rule.append(np.abs(np.append((1 - U[:, 0]) / (T - U @ S[0]) - b @ (G @ U.T == 0), -b) - W[0]).max())      # the share less the weighted estimates, piece by piece
        near.append(abs(m - least(T, N))); same.append(all(C[0, 0] < 1.003 * r.m for r in ROWS[T, N]))
        print("%d of %d: %.4f; %.3f; %s | %.2f; %s; %.5f, %.3f, %.3f" % (T, N, m, piece, ", ".join("%.2f (%d)" % (x, s) for s, x in noise.items()), p, ", ".join("%.1f" % x for x in z.values()), keeps(T, N, p, z), C[0, 0], C[0, 1] / C[0, 0]))
    check("the fit lies within 0.0005 of the least variance over groups of all sizes up to N - T + 1, found by another method", max(near) < 5e-4)
    check("the weights give the share less the weighted estimates of the groups", max(rule) < 1e-6)
    check("the variance of a rest lies under 1.003 times the one that the stored rows take for B", all(same))
    plain = {k: keeps(*k, rounded(*k)[0], {s: Fraction(round(10 * x), 10) for s, x in sharing(*k)[2].items()}) for k in KEYS}
    check("control: with no raise of the noise of pairs, varrho^2 falls under 1 at " + ", ".join("%d of %d (%.5f)" % (*k, x) for k, x in plain.items() if x < 1), min(plain.values()) < 1)
    ty = [(2, 0), (3, 0)]; print("7 of 10 on pairs and triples alone: a rest has variance %.3f" % GL.opt(7, 10, ty, lambda p: GL.rest(7, 10, 7, ty, p), seeds=3)[0])
    print("\n2. Row: keys that pass both checks, their share pi with its standard error and a lower bound at 95%, and log2(1/pi) | keys that fail the first check, the second | largest value over its bound, h = 1 to T")
    D = [np.array(x.split(), float) for x in DATA.read_text().splitlines()[1:]]; D = {k: np.array([x[3:] for x in D if tuple(x[:2]) == k]) for k in KEYS}
    for (T, N), n in KEYS.items():
        d = D[T, N][:, :-1].reshape(n // BLOCK, -1, T + 3)
        for r, c, top in zip(ROWS[T, N], d[..., :3].sum(0), d[..., 3:].max(0)):
            print("%s, 2^%d: %d of %d, %.3f (%.3f, %.3f), %.3f | %d, %d | %s" % (r.name, r.cap, c[0], n, c[0] / n, sqrt(c[0] * (n - c[0]) / n**3), beta.ppf(.05, c[0], n - c[0] + 1), log2(n / c[0]), c[1], c[2], ", ".join("%.3f" % y for y in top)))
    print("keys that pass on all rows of their size:", "; ".join("%d of %d at %d of %d" % (D[k][:, -1].sum(), n, *k) for k, n in KEYS.items()))
    print("rests in the first check, and pairs of a signer set and a subset in the second:", "; ".join("%d and %d at %d of %d" % (T * comb(N, T), comb(N, T) * (2**T - T - 1), T, N) for T, N in KEYS))
    with Pool(4) as pool:
        check("the first block of each size gives the stored line again", all(np.abs(block(pool, *k, 0) - D[k][0]).max() < 3e-4 for k in KEYS))
        wide, flat = (block(pool, 5, 9, 0, *x)[:-1].reshape(-1, 8) for x in ((1.05, 1.0), (1.0, 0.0)))
    check("control, 5 of 9: with pieces and noises 5%% wider, %s keys of 40 fail the first check" % ", ".join("%d" % x for x in wide[:, 1]), wide[:, 1].min() >= 30)
    check("control, 5 of 9: with chi = 0 in the bounds on angles, %s keys of 40 fail the second check" % ", ".join("%d" % x for x in flat[:, 2]), flat[:, 2].min() >= 30)
    sys.exit(0 if all(checks) else 1)
