"""Levels of the joint test against strategies of cheaters, on a normal model of the honest score (proofs/lower-bounds/joint-rounds.md)."""
from math import exp, floor, lgamma, log, log2, pi, sqrt

import numpy as np
from scipy.special import log_ndtr, logsumexp, ndtr
from scipy.stats import norm

import _glaze_sized as sized

ROWS, W, MOST = {r.no: r for r in sized.ROWS}, 3.5, 0.32
N = 256
ROOTS = np.exp(1j * pi * (2 * np.arange(128) + 1) / N)
TW = np.exp(1j * pi * np.arange(N) / N)
spec = lambda x: np.fft.ifft(x * TW, axis=-1)[..., :128] * N  # values at the roots exp(i pi (2j + 1) / 256)
def back(v): return (np.fft.fft(np.concatenate([v, np.conj(v[..., ::-1])], -1), axis=-1) / N / TW).real


def shape(r):
    """tau, the bound on admissible challenges, B, cheaters, honest signers, and the length b of the shift on the hidden key for their summed nonce."""
    f, s = r.fmt, r.signers
    b2 = f.tau * N * s * (f.l * (r.rho[0] / 1e3) ** 2 / r.dev1 ** 2 + (r.rho[1] / 1e3) ** 2 * ((f.k - 1) / r.dev2 ** 2 + 1 / r.dev0 ** 2))
    return f.tau, f.spread, r.big_b, s - r.honest[0], r.honest[0], sqrt(b2 / r.honest[0])


def log_lack(a, level, v):
    """log of the mean of (exp(a + theta - level) - 1)^+ for theta normal with mean -v/2 and variance v."""
    s, y = sqrt(v), np.asarray(a, float) - level
    hi, lo = y + log_ndtr((y + v / 2) / s), log_ndtr((y - v / 2) / s)
    return hi + np.log1p(-np.exp(np.minimum(lo - hi, -1e-15)))


X = np.linspace(-9, 9, 361)
def error(y, b, v, seen=True):
    """A quarter of the squared Hellinger distance of a release under two keys, at the known total y over the level. The view holds the response and, if seen, the opened sum."""
    sd = sqrt(v - b * b)
    at = np.concatenate([np.linspace(0, 1, 200, endpoint=False) ** 2 * min(max(y, 0) + 9 * sqrt(v), W), np.linspace(min(max(y, 0) + 9 * sqrt(v), W), W, 40)])
    s = (y - b * (X - b) - b * b / 2)[:, None]
    f = np.exp(-(X - b) ** 2 / 2)[:, None] / sqrt(2 * pi) * np.exp(s - at) * ndtr((at - s - sd * sd / 2) / sd)
    if not seen:
        f = np.trapezoid(f, at, axis=1)
        return float(((np.sqrt(f) - np.sqrt(f[::-1])) ** 2).sum() * (X[1] - X[0]) / 4)
    return float(np.trapezoid(((np.sqrt(f) - np.sqrt(f[::-1])) ** 2).sum(0), at) * (X[1] - X[0]) / 4)


def error_table(b, v):
    ys = np.linspace(-7 * sqrt(v), 3, 90)
    le = np.log([max(error(y, b, v), 1e-300) for y in ys])
    return lambda y: np.where(y < ys[0], -np.inf, np.interp(y, ys, le))


def solve(f, goal, lo=0.05, hi=40.0):
    """The level at which the falling function f meets goal."""
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > goal else (lo, mid)
    return hi


def normal(var, mean, cost, n=4001):
    """The log of the mean cost, as a function of the level, for a normal total of the cheaters."""
    z = np.linspace(-4, 22, n)
    lw = -z * z / 2 - log(2 * pi) / 2 + log(z[1] - z[0])
    return lambda level: float(logsumexp(lw + cost(mean + sqrt(var) * z, level)))


def accounts(r):
    """The cost of a total at a level and its goal for one attempt, in Glaze's account and in the second one."""
    tau, bound, big, n, h, b = shape(r)
    v, et = h * big * big, error_table(b, h * big * big)
    return (lambda a, x: log_lack(a, x, v), log(MOST * h / r.units)), (lambda a, x: et(a - x), log(0.5 * h / r.units))


def plain(r, cost, goal):
    """The level for forced draws, with a normal total and no widening."""
    big, n = r.big_b, shape(r)[3]
    return solve(normal(n * big * big, -n * big * big / 2, cost), goal)


def switched(r):
    """The total from which the test is off at the printed level, and log2 of the releases with no test that give the key."""
    s2, places = r.dev2 / sqrt(r.signers), N * (r.fmt.k - 1)
    return r.level / 1000 + 2 * r.big_b, log2(4 * s2 * s2 * norm.isf((1 - 0.5 ** (1 / places)) / 2) ** 2 / r.fmt.tau)


def down(x): e = 10.0 ** (floor(log(x) / log(10)) - 1); return "%g" % (floor(x / e) * e)


SHARE = {"65": 0.196, "87": 0.198}  # the share of admissible challenges; corner_prove_joint_table.py samples it
LATE = (("fixed", 0.55, 0, False), ("free", 0.8, None, False), ("cut", 1.1, 2.5, True), ("band", 0.7, 0.25, False), ("narrow", 0.7, 0.16, False))
ROOT = (("root", None, 0.25), ("root band", 0.25, 0.7), ("root narrow", 0.16, 0.7), ("root flat", 0, 1.0))


def tilted(u, lam, tau, count, rng):
    """Challenges of weight tau with mass in proportion to exp(lam <c, u>), and the log of the mean of this factor."""
    lc = np.logaddexp(lam * u, -lam * u) - log(2)
    e = np.full((N + 1, tau + 1), -np.inf); e[N, 0] = 0
    for i in range(N - 1, -1, -1):
        e[i] = e[i + 1]; e[i, 1:] = np.logaddexp(e[i + 1, 1:], lc[i] + e[i + 1, :-1])
    left, c = np.full(count, tau), np.zeros((count, N))
    for i in range(N):
        take = np.where(left > 0, lc[i] + e[i + 1, np.maximum(left - 1, 0)] - e[i, left], -np.inf)
        on = np.log(rng.random(count)) < take
        c[on, i] = np.where(rng.random(on.sum()) < 1 / (1 + exp(-2 * lam * u[i])), 1, -1)
        left -= on
    return c, e[0, tau] - (lgamma(N + 1) - lgamma(tau + 1) - lgamma(N - tau + 1))


def admissible(c, tau, bound):
    p = np.abs(spec(c)) ** 2
    return np.sqrt(((p - tau) ** 2).mean(-1)) <= bound, p


def widened(r, rho2):
    """The terms of the widened score that read no challenge."""
    t, big = r.wide, r.big_b
    return -t * rho2 / 2 + 257 / 2 * log(1 + t) - big * big / (2 * (1 + t))


def totals(r, choose, lam, rng, draws, count, share):
    """Weighted totals of the cheaters. choose(g_hat, pads) gives kappa at the roots. Pads are drawn tilted, and so are challenges."""
    tau, bound, big, n, _, _ = shape(r)
    out, lw = [], []
    for _ in range(draws):
        g, (shift, pads) = spec(rng.standard_normal((n, N))), choose.pads(n, lam, big, rng)
        kap, w0 = choose(g, pads, tau, big)
        if choose.cut:  # the ranges of the joined form, on the scale b
            unit_, co = big / r.derived[2], back(kap.astype(complex))
            co[:, 1:] = np.clip(co[:, 1:], -364 * unit_, 364 * unit_)
            kap = spec(co).real
        u = -back((kap * g).sum(0))  # kappa is real at the roots, so <kappa c, g> = <c, kappa g>
        c, lm = tilted(u, lam, tau, count, rng)
        ok, p = admissible(c, tau, bound)
        used = p @ (kap ** 2).T / 128
        ok &= (used <= big * big).all(1)
        a = c @ u - (np.sqrt(np.maximum(big * big - used, 0)) * pads).sum(1) + widened(r, (np.abs(g) ** 2).sum(1) / 128 + pads ** 2).sum()
        out.append(a[ok]); lw.append((lm - lam * (c @ u) + shift + w0)[ok] - log(count * draws * share))
    return np.concatenate(out), np.concatenate(lw)


class Choose:
    """kappa^2 has the mean m B^2 / tau. Its spread follows the part of g along the phase of the sum. In a band the relative deviation of each kappa over the roots is eps.
    Under the cut eps only weighs this part, and eps None is a free kappa."""
    def __init__(s, m, eps, cut=False): s.m, s.eps, s.cut = m, eps, cut
    def pads(s, n, lam, big, rng):
        d = lam * big * sqrt(1 - min(s.m, 0.8))
        x = rng.standard_normal(n) - d
        return float((d * x + d * d / 2).sum()), x
    def __call__(s, g, pads, tau, big):
        if s.eps == 0:
            return np.full(g.shape, big * sqrt(s.m / tau)), 0.0
        ph = g.sum(0)
        for _ in range(2 if s.eps is None or s.eps < 0.5 else 5):
            re = (g * np.conj(ph / np.abs(ph))).real / sqrt(128)
            if s.eps is not None and not s.cut:
                re = (re - re.mean(1, keepdims=True)) / re.std(1, keepdims=True)
            k = re if s.eps is None else 1 + s.eps * re
            k = k / np.sqrt((k ** 2).mean(1, keepdims=True)) * big * sqrt(s.m / tau)
            if s.eps is None:  # the phase of the leading direction of the 2 x 2 form at each root
                ph = np.sqrt((g * g).sum(0))
            else:
                ph = (k * g).sum(0)
        return k, 0.0


def level_of(r, sample, cost, goal, start, rng):
    """Fit the tilt to the level, then read the level off the weighted totals."""
    level, lam = start
    for step, (draws, count) in enumerate(((6, 300), (6, 300), (6, 300), (40, 500))):
        a, lw = sample(lam, draws, count)
        level = solve(lambda x: float(logsumexp(lw + cost(a, x))), goal)
        at = lw + cost(a, level)
        mean = float(np.exp(at - logsumexp(at)) @ a)
        if step < 3:
            lam *= min(2, max(0.5, (mean - a.mean()) / max(a.var(), 1e-9) / lam + 1))
    ess = exp(2 * logsumexp(at) - logsumexp(2 * at))
    return level, lam, ess


def long_flat(r, rho2, target, rng, draws, count, share, scale=1.0):
    """Flat latents of squared length rho2 on the part that the nonce reads, under random turns, with a flat kappa of full length. scale stretches the squared length of their sum."""
    tau, bound, big, n, _, _ = shape(r)
    out, lw = [], []
    for _ in range(draws):
        u = rng.standard_normal(N)
        u *= big * sqrt(n * rho2 * scale / tau / (u @ u))
        fixed = n * widened(r, rho2 + 1)
        lam = (target - fixed) / (tau * (u @ u) / N)
        c, lm = tilted(u, lam, tau, count, rng)
        ok, a = admissible(c, tau, bound)[0], c @ u
        out.append(a[ok] + fixed); lw.append((lm - lam * a)[ok] - log(count * draws * share))
    return np.concatenate(out), np.concatenate(lw)


COSINE = 25998000 / 2 ** 25  # the range of the joined form on the inner product


def summed(p, n):
    out = np.array([1.0])
    for _ in range(n):
        out = np.convolve(out, p)
    return out


def sphere(r, rho2):
    """Totals and log masses for latents with no peak and squared length rho2, drawn apart, under a flat kappa of full length."""
    big, n = r.big_b, shape(r)[3]
    x = np.linspace(-15.98, 15.98, 1599)
    d = np.exp(253 / 2 * np.log1p(-(x / 16) ** 2))
    m = summed(d / d.sum(), n)
    at, ok = np.arange(len(m)) * (x[1] - x[0]) + n * x[0], m > 0
    return n * widened(r, rho2 + 1) + big * sqrt(rho2 / N) * at[ok], np.log(m[ok])


def at_root(tau, bound, root, rng, count):
    """Cells of |c(zeta)|^2 / tau over admissible challenges, with log masses, by a mixture of tilts on the signs."""
    u = np.cos(pi * (2 * root + 1) / N * np.arange(N)[:, None] - 2 * pi * np.arange(16) / 16)
    lams = np.array([0, .15, .3, .45, .6, .8])
    lc, es, lw = np.concatenate([np.log(np.cosh(x * u)) for x in lams], 1), [], []
    for _ in range(count // 20000):
        at = np.argsort(rng.random((20000, N)), 1)[:, :tau]
        s = u[at, rng.integers(0, 16, 20000)[:, None]] * lams[rng.integers(0, len(lams), 20000)][:, None]
        c = np.zeros((20000, N))
        np.put_along_axis(c, at, np.where(rng.random(s.shape) < 1 / (1 + np.exp(-2 * s)), 1.0, -1.0), 1)
        q = logsumexp(np.concatenate([x * (c @ u) for x in lams], 1) - np.abs(c) @ lc, 1) - log(lc.shape[1])
        ok, p = admissible(c, tau, bound)
        es.append(p[ok, root] / tau); lw.append(-q[ok])
    es, lw = np.concatenate(es), np.concatenate(lw)
    lw, ends = lw - logsumexp(lw), np.linspace(0, 10, 81)
    cell = np.digitize(es, ends)
    return [(ends[i - 1], ends[i], float(logsumexp(lw[cell == i]))) for i in range(1, len(ends)) if (cell == i).any()]


def peaked(eps, m):
    """kappa at the common root and elsewhere, in units of B / sqrt(tau): all on the root (eps None), flat (0), or a band with its deviation on the root."""
    if eps is None:
        return sqrt(128 * m), 0.0
    lo, hi = 0.0, 20.0
    for _ in range(60):
        x = (lo + hi) / 2
        v = np.ones(128); v[0] += x
        lo, hi = (lo, x) if v.std() / v.mean() > eps else (x, hi)
    return sqrt(m / (v * v).mean()) * (1 + x), sqrt(m / (v * v).mean())


def common_root(r, kap, cells):
    """All cheaters put latents of usual length on one root. Turns give each a uniform phase, the pad entry is forced, and the ranges of the joined form hold. Cells are read at their lower ends."""
    big, n, step = r.big_b, shape(r)[3], 0.05
    cs, pz = np.cos(2 * pi * (np.arange(1024) + .5) / 1024)[:, None], np.linspace(-7, 7, 141)[None, :]
    pw = np.exp(-pz * pz / 2) / np.exp(-pz * pz / 2).sum() / 1024
    used, out, lw = lambda e: kap[1] ** 2 + (kap[0] ** 2 - kap[1] ** 2) * e / 128, [], []
    for lo, hi, w in cells:
        if used(hi) > 1 + 1e-9:
            continue
        dev = kap[0] * sqrt(2 * lo) * cs - sqrt(max(1 - used(lo), 0)) * pz
        j = np.floor((dev - r.wide * pz * pz / 2 / big) / step).astype(int)
        m = summed(np.bincount((j - j.min()).ravel(), ((np.abs(dev) <= COSINE * np.sqrt(N + pz * pz)) * pw).ravel()), n)
        a = (np.arange(len(m)) + n * (j.min() + 0.5)) * step * big + n * widened(r, N)
        ok = (m > 0) & (a > 0)
        out.append(a[ok]); lw.append(np.log(m[ok]) + w)
    return np.concatenate(out), np.concatenate(lw)
