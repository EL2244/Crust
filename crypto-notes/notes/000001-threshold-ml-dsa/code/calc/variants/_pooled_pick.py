"""The length R of the line of the pooled pick (proofs/glaze-pooled-pick.md), for pooled_pick_*.py.
room(v, K, D) is the least R, in the worse of two models, at which the mass lost per nonce stays under 2^-73: half for a weight over its interval, half for twice the excess of the sum of the intervals over R.
First model. The summed latent has squared length rho times its mean, with rho ~ chi2_d / d. Given it the K scores are independent, each a coordinate of a uniform point of a sphere in R^256,
beside a common normal part that the ranking by hints gives. The variance of a challenge is v (1 + delta) with delta = 0.035 (E - 1), E exponential and cut at 6 by the filter,
the heaviest tail that aligned spectra under the key check give. The envelope lies over the weight for all |delta| <= 0.42.
Sums are direct convolutions on a grid, each value split between its two neighbours, which only widens them in convex order."""
import numpy as np
from functools import cache
from scipy.optimize import linprog, brentq
from scipy.special import logsumexp, log_ndtr
from numpy.polynomial.hermite_e import hermeval
MU = 1.65      # keeping the best eighth by hints gives all challenges a common part of this many sixteenths of a deviation
LOSS, SPREAD, OVER = 74 * np.log(2), 0.42, 1.016
ROOM = 1.01    # the cheaters' room in their shells, as a factor on the variance of scores and not on the variance that the weights subtract
COMMON = 1.5   # the same part as measured on real challenges, for the second model
DIP = 0.92     # the mean of |c|^2 / tau at the peak of t0 under the ranking
CUT, UNITS, SHARE = 6, 32768, 0.5      # the filter's cap, units on the line, and the share of 2^-74 for the excess (it counts twice)
FIT = 1.001    # covers the gaps between the points at which the envelope is fitted
_edge = np.array([0, 0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5, 6.0])
DELTA, LMASS = 0.035 * (_edge[1:] - 1), np.log((np.exp(-_edge[:-1]) - np.exp(-_edge[1:])) / (1 - np.exp(-6)))      # each cell at its upper end
He = lambda n, x, v: v ** (n / 2) * hermeval(x / np.sqrt(v), [0] * n + [1])
def fit(v, D, hi, eps, lam):
    x = np.linspace(-1.4 * hi, hi, 400); g = 1 + SPREAD * np.linspace(-1, 1, 9)
    A = np.vstack([-np.array([He(n, x, y * v) for n in range(D + 1)]).T for y in g]); b = np.concatenate([-(FIT * OVER * np.exp(x - y * v / 2) + eps) for y in g])
    c = np.array([1.] + [0] * D) + lam * np.array([He(n, np.array([hi]), v)[0] + He(n, np.array([-hi]), v)[0] for n in range(D + 1)])
    return linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * (D + 1)).x
def power(pm, over, K, n):
    while K > 1:
        c = np.convolve(pm, pm); over = 2 * over + c[n:].sum(); pm = c[:n]; K //= 2
    return pm, over
@cache
def spread(v, K, D, d=200, n=600):
    """R, the mean a0 of the envelope, the cap on W, and the coefficients. D = 0 takes the exact weights."""
    s = np.sqrt(v); rho = np.linspace(0.8, 2.1, 9); lr = (d / 2 - 1) * np.log(rho) - d * rho / 2; lr -= logsumexp(lr)
    g0 = np.array([-2., 0, 2, 4, 6, 8, 10]); lg = -g0 * g0 / 2; lg -= logsumexp(lg)
    grid = [(r, a + b, MU / 16 * s * g) for r, a in zip(rho, lr) for g, b in zip(g0, lg) if a + b > -62]
    R = 1.6 * K + 1.2 * np.exp(9.5 * s); best = None
    for _ in range(2):
        eps = 4.1 * 1.12 * R / UNITS;      # at the R of the second model, which is up to 12% longer
        w = v * (1 + DELTA)
        hi = brentq(lambda h: np.log(K / R) + logsumexp(LMASS + log_ndtr(-(h - ROOM * w) / np.sqrt(ROOM * w)) + (ROOM - 1) * w / 2 - np.log(1 + (h - w) / w)) + LOSS, 1.5 * v, v + 17 * s)
        x = np.linspace(-12.5 * s, 12.5 * s, 801); best = None
        for lam in ((0,) if D == 0 else (1e-5, 3e-4, 2e-3)):
            a = [OVER + eps] if D == 0 else fit(v, D, hi, eps, lam)
            P = np.array([OVER * np.exp(np.minimum(x, hi) - y / 2) + eps if D == 0 else sum(a[i] * He(i, x, y) for i in range(D + 1)) for y in w])
            G = 1.6 * K * a[0] + 2.4 * np.exp(hi - v / 2) + (8 * a[2] * v * np.sqrt(51 * K) if D == 2 else 0)
            j = np.minimum(P / (G / n), n - 1.001); lo = np.floor(j).astype(int); f = j - lo; tot = np.zeros(n); over = 0
            for r, l, sh in grid:
                u2 = (x[None] - sh) ** 2 / (ROOM * w[:, None] * r * 256); lw = np.where(u2 < 1, 126.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
                m = np.exp(lw - logsumexp(lw, axis=1)[:, None] + LMASS[:, None])
                pm = np.bincount(lo.ravel(), (m * (1 - f)).ravel(), n) + np.bincount(lo.ravel() + 1, (m * f).ravel(), n)
                pm, o = power(pm, m[P > G - G / n].sum(), K, n); tot += np.exp(l) * pm; over += np.exp(l) * o
            y = np.arange(n) * G / n; t1 = np.cumsum(tot[::-1])[::-1]; t2 = np.cumsum((tot * y)[::-1])[::-1]
            ok = np.flatnonzero((t2 - y * t1 + over * 2 * G) / np.maximum(y, 1e-9) < np.exp(-LOSS) * SHARE)
            if len(ok) and (best is None or y[ok[0]] < best[0]): best = (float(y[ok[0]]), float(a[0]), float(np.exp(hi - v / 2)), [float(z) for z in a])
        if best is None: return (np.inf, 0, 0, [])
        R = best[0]
    return best


def peak(v, K, a, G, top=5.4, share=3.0, n=500, tail=False, more=(0, 0)):
    """The least R in a second model: the spectrum is flat but for one pair of roots at the cap, where t0 is largest. It mixes over the energy of the latent at the peak and
    elsewhere. The common part has 1.5 sixteenths, grows with the latent and holds three times its mean share at the peak (the cap on t0), where the ranking lowers |c|^2 to 0.92 tau."""
    m2, h = more      # further peaks, their number and height: they add to the energy elsewhere and to the common part, and not to the variance that is subtracted
    s, rest = np.sqrt(v), (128 - top - m2 * h) / (127 - m2)
    E2 = np.arange(1.5, 45, 3) if m2 else np.zeros(1); l3 = (m2 - 1) * np.log(E2) - E2 if m2 else np.zeros(1); l3 = l3 - logsumexp(l3)
    A = (np.arange(16) + 0.5) * CUT / 16; la = -A / DIP; la -= logsumexp(la)
    ph, x = np.cos(np.pi * (np.arange(12) + .5) / 12), np.linspace(-16 * s, 16 * s, 481) * (1.5 if tail else 1)
    vb = v * rest * (128 - A) / 128
    P = np.array([sum(a[i] * He(i, x, y) for i in range(len(a))) for y in vb + v * top * A / 128])
    j = np.minimum(P / (G / n), n - 1.001); lo = np.floor(j).astype(int); f = j - lo; big = P > G - 2 * G / n
    E = np.arange(8., 260, 8) if tail else np.arange(1., 60, 2); lE = 8 - E if tail else -E - logsumexp(-E)      # for a tail each cell counts at its upper end
    rho = np.linspace(1, 3, 9) if tail else np.linspace(0.76, 1.9, 11); lr = 126 * np.log(rho) - 127 * rho; lr -= logsumexp(lr)
    g0 = np.array([-2., 0, 2, 4, 6, 8]); lg = -g0 * g0 / 2; lg -= logsumexp(lg)
    tot, over = np.zeros(n), 0
    for e, l0 in zip(E, lE):
        for r, l1, e2 in ((r, l1 + l, e2) for r, l1 in zip(rho, lr) for e2, l in zip(E2, l3)):
            for g, l2 in zip(g0, lg):
                if l0 + l1 + l2 < (-250 if tail else -60):
                    continue
                sh = np.sqrt(ROOM * v * top * e / 64 * A)[:, None] * ph[None] + COMMON / 16 * s * g * np.sqrt(rest * r + (top * e + h * e2) * share / 128)
                u2 = (x[None, None] - sh[:, :, None]) ** 2 / (ROOM * (vb[:, None, None] * r * (127 - m2) / 127 + v * h * e2 / 128) * 254)
                lw = np.where(u2 < 1, 125.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
                m = np.exp(lw - logsumexp(lw, axis=2)[:, :, None]).mean(axis=1) * np.exp(la)[:, None]
                pm, o = power(np.bincount(lo[~big], (m * (1 - f))[~big], n) + np.bincount(lo[~big] + 1, (m * f)[~big], n), m[big].sum(), K, n)
                tot += np.exp(l0 + l1 + l2) * pm; over += np.exp(l0 + l1 + l2) * o
    if tail:
        return float(np.log2(over + 1e-300))
    y = np.arange(n) * G / n; t1 = np.cumsum(tot[::-1])[::-1]; t2 = np.cumsum((tot * y)[::-1])[::-1]
    ok = np.flatnonzero((t2 - y * t1 + over * G) / np.maximum(y, 1e-9) < np.exp(-LOSS) * SHARE)
    return float(y[ok[0]]) if len(ok) else np.inf


@cache
def room(v, K, D):
    """The larger R of the two models, with the envelope of the first."""
    R, a0, cap, a = spread(v, K, D)
    return max(R, peak(v, K, a, 1.7 * R)), a0, cap, a


def far(v, K, D, times=4, d=200, n=900):
    """log2 of a bound on the chance that the sum of the intervals passes times R, in the worse of the two models."""
    R, _, _, a = room(v, K, D)
    return tail(v, K, D, a, times * R, 5.4, d, n)


def tail(v, K, D, a, G, top, d=200, n=900, more=(0, 0)):
    s = np.sqrt(v); w = v * (1 + DELTA)
    rho = np.linspace(0.8, 3.8, 16); lr = (d / 2 - 1) * np.log(rho) - d * rho / 2; lr -= logsumexp(lr)
    x = np.linspace(-22 * s, 22 * s, 1201); P = np.array([sum(a[i] * He(i, x, y) for i in range(D + 1)) for y in w])
    j = np.minimum(P / (G / n), n - 1.001); lo = np.ceil(j).astype(int); out = []
    for r, l in zip(rho, lr):
        for g in (0., 4, 8, 12):
            u2 = (x[None] - MU / 16 * s * g) ** 2 / (ROOM * w[:, None] * r * 256); lw = np.where(u2 < 1, 126.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
            m = np.exp(lw - logsumexp(lw, axis=1)[:, None] + LMASS[:, None]); big = P > G - 2 * G / n
            out.append(l - max(g - 4, 0) ** 2 / 2 + np.log(power(np.bincount(lo[~big], m[~big], n), m[big].sum(), K, n)[1] + 1e-300))
    return max(float(logsumexp(out) / np.log(2)), peak(v, K, a, G, top=top, n=300, tail=True, more=more))
