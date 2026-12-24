"""The file and the rule of specs/glaze-centred.md (sections 4 and 5), as Pick on a centred row reads them (proofs/frazil-levers.md, section 7).

The true file comes from the basis that rime_levers_centred_toy.py stores for one seed of A. Nothing is reduced here.
"""
from math import isqrt

from numba import njit

from _moulin_tables_points import *

LENGTH, RHO = 619072, flow(32, "rho", 0)
AHAT = expand_a(RHO)
turn = lambda v, e: (1 - 2 * (e >= 256)) * np.concatenate([-v.reshape(-1, 256)[:, 256 - e % 256:], v.reshape(-1, 256)[:, :256 - e % 256]], 1).ravel()      # X^e v, with the sign for e over 255
signed = lambda a, n: (a + (1 << n - 1)) % (1 << n) - (1 << n - 1)
phase = lambda v: ((v << 16) + Q // 2) // Q % 2 ** 16
coarse = lambda v: (v + 8 >> 4) % 256
put = lambda a, n: (np.asarray(a, np.int64).ravel()[:, None] >> 8 * np.arange(n) & 255).astype(np.uint8).tobytes()
get = lambda b, n: signed(np.frombuffer(b, np.uint8).reshape(-1, n).astype(np.int64) @ (1 << 8 * np.arange(n)), 8 * n)
ABOVE = np.triu_indices(192, 1, 512)


def column(A, y, at):
    """Column number at of A times the polynomial y."""
    y, cut = centre(y, Q).astype(float), slice(256 * at, 256 * at + 256)
    return ((A.low[:, cut] @ y).astype(np.int64) % Q + ((A.high[:, cut] @ y).astype(np.int64) % Q << 11)) % Q


@lru_cache(None)
def true_file():
    """Dual, Mu, Y and v0 from the stored basis, whose rows are (U, Y) with U = 16 A_00 Y modulo q."""
    x, wrap = (np.loadtxt(Path(__file__).with_name(f"_rime_levers_centred_{part}.txt"), np.int64) for part in ("x", "wrap"))
    Y, A = -x, Matrix(AHAT)
    U = np.array([centre(16 * column(A, y, 0)[:256] % Q, Q) for y in Y]) + Q * wrap
    w = np.concatenate([np.concatenate([U, Y], 1) % 16, np.eye(512, dtype=np.int64)], 1).astype(np.int16)
    for i in range(512):      # the inverse modulo 16
        j = i + int(np.flatnonzero(w[i:, i] & 1)[0])
        w[[i, j]] = w[[j, i]]
        w[i] = w[i] * pow(int(w[i, i]), -1, 16) % 16
        col = w[:, i].copy()
        col[i] = 0
        w = (w - col[:, None] * w[i][None, :]) % 16
    dual, B = w[:256, 512:].T.astype(np.uint8), np.concatenate([U, 14 * Y], 1).astype(float)
    R = np.linalg.qr(B.T, mode="r")
    mu, short = R / np.diag(R)[:, None], []      # mu[j, i] is the coefficient of row i along row j
    for i in range(6, 80):      # each row less the nearest sum of the rows before it
        g = np.zeros(512)
        g[i] = 1
        for j in range(i - 1, -1, -1):
            g[j] = -np.rint(mu[j, j + 1:] @ g[j + 1:])
        v = g @ B
        short += [(v @ v, np.rint(v[256:] / 14))] if v[256:].any() else []
    m = np.rint(512 * mu[ABOVE])
    assert abs(m).max() < 2 ** 15
    out = (dual[:, 0::2] | dual[:, 1::2] << 4).tobytes() + put(m, 2) + put(Y, 3) + put(min(short, key=lambda x: x[0])[1], 3)
    assert len(out) == LENGTH
    return out


def with_v0(data, v): return data[:618304] + put(v, 3)
def v0_of(data): return get(data[618304:], 3)


@njit
def scores(c0, c1, cost):
    out = np.zeros(len(c1) * len(c0), np.int64)
    for b in range(len(c1)):
        for e in range(len(c0)):
            s = 0
            for i in range(c0.shape[1]):
                s += cost[(c0[e, i] + c1[b, i]) & 255]
            out[b * len(c0) + e] = s
    return out


@lru_cache(4)
def basis(data):
    d, mu = np.frombuffer(data[:65536], np.uint8).reshape(512, 128), np.zeros((192, 512), np.int64)
    mu[ABOVE] = get(data[65536:225088], 2)
    return np.stack([d & 15, d >> 4], -1).reshape(512, 256).astype(float), mu, get(data[225088:], 3).reshape(512, 256)


class Tables:
    """What a party keeps of a file. Each string of the one length decodes."""

    def __init__(t, A, data, dev):
        (t.dual, t.mu, t.Y), t.v0, t.A = basis(data[:618304]), v0_of(data), A
        t.P, t.one = column(A, t.v0, 0), column(A, np.eye(256, dtype=np.int64)[0], 1)
        t.c0 = np.array([coarse((1 - 2 * (e >= 256)) * phase(turn(t.P, e % 256) % Q) % 2 ** 16) for e in range(512)], np.uint8)
        r0, u = ((isqrt(dev ** 2 + 49 * 2 ** 26 // 12) * 24 // 10 << 16) // Q) >> 4, np.arange(256)
        t.cost = (np.maximum(r0 - np.minimum(u, 256 - u), 0) ** 2).astype(np.uint16)

    def centre(t, w):
        """Centre, for each row of w."""
        g = (np.rint(t.dual @ ((phase(w) + 128 >> 8) % 16).T).astype(np.int64) + 8) % 16 - 8
        for j in range(191, -1, -1):
            g[j] = signed(g[j] - 16 * (signed(512 * g[j] + t.mu[j] @ g + 4096, 32) >> 13), 16)
        return signed(g.T @ t.Y, 24) >> 4

    def best(t, W):
        """The best 16 pairs (b, e), each with its offset and high bits."""
        V = np.array([(W + turn(t.one, b)) % Q for b in range(8)])
        y = t.centre(V[:, :256])
        V = [(v + column(t.A, x, 0)) % Q for v, x in zip(V, y)]
        score = scores(t.c0, coarse(phase(np.array(V)) + 2048).astype(np.uint8), t.cost)
        for k in np.argsort(score, kind="stable")[:16].tolist():
            b, e = divmod(k, 512)
            o = np.zeros(1280, np.int64)
            o[:256], o[256 + b] = centre((y[b] + turn(t.v0, e)) % Q, Q), 1
            yield k, o, decompose((V[b] + turn(t.P, e)) % Q)[0]


def pick(t, mu, w14, seed, wide=True, distinct=True):
    """Rows 6.7 and 6.8: (public part of z, w1, hash, c, weights of Gamma), or None."""
    b = np.frombuffer(flow(4000, seed), np.uint8)
    y = (b[b < 195][:1280] % 65).astype(np.int64) - 32 if wide else (b[b < 252][:1280] % 9).astype(np.int64) - 4
    best = list(t.best(((Q * w14 + 2 ** 13 >> 14) + t.A.times(y)) % Q))
    if distinct and len({w1.tobytes() for _, _, w1 in best}) < 16:
        return None
    for _, o, w1 in best:
        ct = hashlib.shake_256(mu + (w1[0::2] | w1[1::2] << 4).astype(np.uint8).tobytes()).digest(48)
        c = sample_in_ball(ct)
        auto = star(c, c)[:128]
        if (auto[1:] ** 2).sum() <= FILTER:
            return y + o, w1, ct, c, np.concatenate([auto[:1], 2 * auto[1:]])
