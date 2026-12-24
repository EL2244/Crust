"""The steering rule of the section on wider steering in proofs/glaze-menu.md, at speed, on the file of _sized_steer.py with more stored vectors.
An integer estimate by four harmonics ranks all offsets, the best 256 are scored as in SteerJ, and 2^m points follow."""
import numpy as np
from numba import njit
from scipy.fft import irfft, rfft

from _sized_steer import DU, ML, MU, Q, RAW, RHO, ROWS, SPREAD, Path, Rule, ball, choose, hashlib, phase, rated

TOP = 256
WEIGHTS = {65: (32, (33, 29, 23, 17)), 87: (28, (27, 24, 19, 13))}  # the scale on the side of the vectors, and on the side of the point for each harmonic
ANGLE = 2 * np.pi * np.arange(256) / 256
table = lambda f, t, k: np.rint(t * f(k * ANGLE)).astype(np.int64)
coarse = lambda p: ((p % 2 ** 16 + 8) >> 4) % 256
turn = lambda v, e: np.concatenate([v, -v], -1)[..., (np.arange(256) - e) % 512]
cen = lambda v: (v + Q // 2) % Q - Q // 2


@njit(cache=False)
def plane(g, mu):
    for n in range(g.shape[0]):
        for j in range(191, -1, -1):
            a = 512 * g[n, j] + 4096
            for i in range(j + 1, 512):
                a += mu[j, i] * g[n, i]
            a = (a + 2 ** 31) % 2 ** 32 - 2 ** 31
            g[n, j] = (g[n, j] - 16 * (a >> 13) + 2 ** 15) % 2 ** 16 - 2 ** 15


def centres(f):
    """Centre of specs/glaze-centred.md on many targets at once."""
    g = (np.rint(f.astype(float) @ DU.T.astype(float)).astype(np.int64) + 8) % 16 - 8
    plane(g, MU)
    return ((np.rint(g.astype(float) @ ROWS[:512].astype(float)).astype(np.int64) + 2 ** 23) % 2 ** 24 - 2 ** 23) >> 4


@njit(cache=False)
def tries(mu, length, count, keep, seed):
    """Step 5 of Make: nearest plane from 0 on the rows under 160, after four steps of 1 or -1 among rows 110 to 159."""
    np.random.seed(seed)
    out, norm, g, step = np.zeros((keep, 160), np.int64), np.full(keep, 1e300), np.zeros(160, np.int64), np.zeros(160, np.int64)
    for _ in range(count):
        step[:] = 0
        for _ in range(4):
            step[np.random.randint(110, 160)] = 2 * np.random.randint(2) - 1
        s, worst = 0.0, norm.max()
        for j in range(159, -1, -1):
            a = 0
            for i in range(j + 1, 160):
                a += mu[j, i] * g[i]
            g[j] = step[j] - ((a + 256) >> 9)
            s += ((g[j] + a / 512) * length[j]) ** 2
            if s > worst:
                break
        if s < worst:
            at = norm.argmax()
            out[at], norm[at] = g, s
    return out


def vectors(count, tried=400000):
    """v0 of the file, then the vectors of least cost among the shortest 1 in 64 of these tries, none a turn of another."""
    from scipy.special import ndtr
    a = ML.expand_a(ML.SETS[65], RHO)[:1, :1].copy()
    half = lambda y: cen(16 * ML.mat_vec(a, y % Q, ML.ZETAS) % Q)
    u = np.array([half(y) for y in ROWS[:160]], float)
    free = [p for p in range(256) if not ROWS[8:160, p].any()]
    for j in range(160):
        if not ROWS[j].any():
            u[j, int(np.argmax(DU[j] == 1))] = Q
    length = np.abs(np.diag(np.linalg.qr(np.hstack([u, 14.0 * ROWS[:160]]).T, mode="r")))
    ys = np.unique(tries(MU, length, tried, tried // 64, 5) @ ROWS[:160], axis=0)
    x = np.array([half(y) for y in ys]) / 16
    cost = (ndtr((x - 261888) / 7e4) + ndtr((-x - 261888) / 7e4)).sum(1) + (ys.astype(float) ** 2).mean(1) / 2e4 ** 2 / 5
    out, seen = [ROWS[512]], {tuple(np.sort(np.abs(ROWS[512])))}
    for i in np.argsort(cost):
        mark = tuple(np.sort(np.abs(ys[i])))
        if ys[i].any() and mark not in seen and len(out) < count:
            out.append(ys[i]), seen.add(mark)
    return np.array(out), np.array([half(y) for y in out]) / 16


@njit(cache=False)
def exact(c1, c0, at, r0):
    """The score of SteerJ at the listed offsets (centring, vector, turn), in their order, and the first of least score."""
    best, where = np.int64(1) << 62, 0
    for n in range(len(at)):
        b, s, e, t = at[n, 0], at[n, 1], at[n, 2], 0
        for r in range(c1.shape[1]):
            for p in range(256):
                u = (np.int32(c1[b, r, p]) + np.int32(c0[s, r, 512 - e + p])) & 255
                d = r0 - min(u, 256 - u)
                t += d * d * (d > 0)
        if t < best:
            best, where = t, n
    return where


@njit(cache=False)
def direct(c1, c0, ta, tb, b, s, e):
    """The estimate at one offset by its definition."""
    t = 0
    for k in range(ta.shape[1]):
        for r in range(1, c1.shape[1]):
            for p in range(256):
                i, sign = (p - e) % 256, 1 if (p - e) % 512 < 256 else -1
                t += ta[0, k, c1[b, r, p]] * tb[0, k, c0[s, r, 512 + i]] - sign * ta[1, k, c1[b, r, p]] * tb[1, k, c0[s, r, 512 + i]]
    return t


@njit(cache=False)
def modular(a, b, zetas, psi):
    """The estimates by transforms modulo q: a cyclic part on the cosines, through a twist, and a negacyclic part on the sines."""
    out, back = np.empty((a.shape[1], b.shape[1], 512), np.int32), np.empty(256, np.int64)
    fa, fb = np.empty(a.shape, np.int64), np.empty(b.shape, np.int64)
    for h in range(2):
        for j in range(a.shape[2]):
            for n in range(a.shape[1]):
                fa[h, n, j] = ML_ntt((a[h, n, j] * (psi[:256] if h == 0 else psi[:1])) % 8380417, zetas)
            for n in range(b.shape[1]):
                back[0], back[1:] = b[h, n, j, 0], (1 - 2 * h) * b[h, n, j, :0:-1]
                fb[h, n, j] = ML_ntt((back * (psi[:256] if h == 0 else psi[:1])) % 8380417, zetas)
    for n in range(a.shape[1]):
        for v in range(b.shape[1]):
            c, d = np.zeros(256, np.int64), np.zeros(256, np.int64)
            for j in range(a.shape[2]):
                c += fa[0, n, j] * fb[0, v, j]
                d += fa[1, n, j] * fb[1, v, j]
            c, d = ML_intt(c % 8380417, zetas), ML_intt(d % 8380417, zetas)
            for e in range(256):
                x, y = (c[e] * psi[(512 - e) % 512] + 4190208) % 8380417 - 4190208, (d[e] + 4190208) % 8380417 - 4190208
                out[n, v, e], out[n, v, 256 + e] = x - y, x + y
    return out


ML_ntt, ML_intt, PSI = ML.ntt, ML.intt, np.array([pow(1753, i, Q) for i in range(512)])
stored = lambda: np.array([[(int(y[i:i + 5], 16) + 2 ** 19) % 2 ** 20 - 2 ** 19 for i in range(0, 1280, 5)] for y in Path(__file__).with_name("_glaze_menu_steer_vectors.txt").read_text().split()], np.int64)  # vectors(256, 3200000), which takes minutes; five hex digits for an entry


class Wide(Rule):
    """The public values for a key, a row and a list of stored vectors. counts holds the centrings, the moves and the offsets that are scored."""

    def __init__(s, ps, t0, dev2, size, vs, harmonics=4, counts=(64, 14, TOP)):
        super().__init__(ps, t0, dev2, size)
        s.vs, s.counts, (t, w) = vs, counts, WEIGHTS[ps.name]
        s.ta = np.array([[table(f, x, k + 1) for k, x in enumerate(w[:harmonics])] for f in (np.cos, np.sin)])
        s.tb = np.array([[table(f, t, k + 1) for k in range(harmonics)] for f in (np.cos, np.sin)])
        p = np.array([phase(s.first(v)).reshape(-1, 256) for v in vs])
        s.all0 = coarse(np.concatenate([p, -p, p], -1)).astype(np.uint8)
        z = s.all0[:, 1:, 512:].astype(np.int64)
        ext = lambda x, sign: rfft(np.concatenate([x, sign * x], -1).astype(float)).conj().transpose(3, 0, 2, 1).reshape(257, -1, len(vs))
        s.even, s.odd = ext(s.tb[0][:, z], 1)[::2].copy(), -ext(s.tb[1][:, z], -1)[1::2].copy()
        m = np.stack([turn(ML.columns(s.ahat)[0].reshape(-1, 256), e).ravel() % Q for e in range(256)])
        s.m_hi, s.m_lo = (m >> 12).astype(float), (m & 4095).astype(float)

    def points(s, x, count):
        """The centred points for the first count turns of column 1."""
        w = (4092 * x + 2046 * s.size) % Q
        v = np.array([(w + turn(s.a1, b).ravel()) % Q for b in range(count)])
        y = centres(((phase(v[:, :256]) + 128) >> 8) % 16)
        f = y.astype(float)
        v = (v + (np.rint(f @ s.m_hi).astype(np.int64) % Q << 12) + np.rint(f @ s.m_lo).astype(np.int64)) % Q
        return w, y, coarse(phase(v) + 2048).astype(np.uint8).reshape(count, -1, 256)

    def estimates(s, c1):
        """All estimates, by centring, vector and turn, through Fourier transforms in doubles."""
        z = c1[:, 1:].astype(np.int64)
        side = lambda x: rfft(x.astype(float), 512).transpose(3, 1, 0, 2).reshape(257, len(c1), -1)
        y = np.empty((257, len(c1), len(s.vs)), complex)
        y[::2], y[1::2] = side(s.ta[0][:, z])[::2] @ s.even, side(s.ta[1][:, z])[1::2] @ s.odd
        return np.rint(irfft(y, 512, 0)).astype(np.int32).transpose(1, 2, 0)

    def offset(s, w, y, c1, est, top=TOP):
        """The offset among the top least pairs of estimate and index, and the point."""
        key = (est.astype(np.int64) << 26).ravel() + np.arange(est.size)
        at = np.sort(np.partition(key, top)[:top] & (2 ** 26 - 1))
        at = np.stack(np.unravel_index(at, est.shape), 1)
        b, v, e = at[exact(c1, s.all0, at, s.r0)]
        return s.point(w, y, b, v, e)

    def by_transforms(s, c1):
        side = lambda t, z: t[:, :, z[:, 1:].astype(np.int64)].transpose(0, 2, 1, 3, 4).reshape(2, len(z), -1, 256).copy()
        return modular(side(s.ta, c1), side(s.tb, s.all0[:, :, 512:]), ML.ZETAS, PSI)

    def steer(s, mu, x, counts=None, at=None, way=None):
        """Score, c~, offset and w1 of the pick on the sum x of cells, or None. at names an offset in place of the search, and way forms the estimates."""
        (count, m, top), ps = counts or s.counts, s.ps
        w, y, c1 = s.points(x, count)
        u, hi, lo = s.point(w, y, *at) if at else s.offset(w, y, c1, (way or s.estimates)(c1), top)
        near = np.argsort(-abs(lo), kind="stable")[:m]
        moves = (np.arange(2 ** m)[:, None] >> np.arange(m) & 1) * np.where(lo[near] >= 0, 1, -1)
        w1 = np.tile(hi.astype(np.uint8), (2 ** m, 1))
        w1[:, near] = (hi[near] + moves) % 16
        cts = [hashlib.shake_256(mu + v.tobytes()).digest(ps.ctilde) for v in w1[:, ::2] + 16 * w1[:, 1::2]]
        streams = np.frombuffer(b"".join(hashlib.shake_256(ct).digest(272) for ct in cts), np.uint8).astype(np.int64).reshape(-1, 272)
        score, n = choose(streams, ps.tau, SPREAD[ps.name], lo, near, moves, s.tp, s.r1, x[0] % 256 == 0)
        return (score, cts[n], u, w1[n].astype(np.int64)) if n >= 0 else None

    def reference(s, mu, x): return s.steer(mu, x, way=s.by_transforms)

    def point(s, w, y, b, v, e):
        u = np.zeros(s.ps.n1, np.int64)
        u[256 + b % 256], u[:256] = 1 - 2 * (b >> 8), ML.centred(y[b] + turn(s.vs[v], e))
        return u, *ML.decompose(s.ps, (w + ML.mat_vec(s.ahat, u % Q, ML.ZETAS)) % Q)
