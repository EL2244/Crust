"""Certificates for Theorem 1 of proofs/lower-bounds/reject-term.md: local tests beside a joint term that no test reads.

The axis is mirrored, so an untested score has mean -nu. A certificate is a polynomial P = q^2 + (eight low terms), in the
orthonormal Hermite basis with P_0 = 1, and numbers tau and mu. Put Psi = T^-1 P, h = (1 - tau (Psi - 1))_+ / |.| and
ell = mu |.| / tau. Then omega = 1 - mu (1 - x - T min(Psi, 1 + 1/tau)), where x = ((1 + eps) |(1 - tau (Psi - 1))_+| - 1) / tau.

A fresh library: python3 _reject_term.py PART PARTS   for each PART below PARTS, then   python3 _reject_term.py join PARTS
"""
import json
import math
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.special import gammaln

np.seterr(all="ignore")
LN2, LEVEL, FREE, ROOT = math.log(2), 204, 8, math.sqrt(2 * math.pi)
S, s = np.arange(-17, 17, 0.04) + 0.02, np.arange(-9.5, 13, 0.05) + 0.025  # grids for the view and for the score
WS = np.exp(-S * S / 2) * 0.04 / ROOT
RHO, LD, NU0, A0 = [0.4 * 1.3**k for k in range(28)], list(range(-16, -80, -2)), 0.12, 204.0
degree = lambda rho: 30 if rho < 1.2 else 22 if rho < 12 else 16 if rho < 60 else 10


def hermite(x, n):
    h = [np.ones_like(x), x]
    for j in range(1, n):
        h.append((x * h[j] - math.sqrt(j) * h[j - 1]) / math.sqrt(j + 1))
    return np.array(h[:n + 1])


HS, Hs = hermite(S, 60), hermite(s, 60)


@lru_cache(None)
def products(n):
    c = np.zeros((2 * n + 1, n + 1, n + 1))
    for j in range(2 * n + 1):
        for a in range(n + 1):
            for b in range(n + 1):
                t, odd = divmod(a + b + j, 2)
                if not odd and t >= max(a, b, j):
                    c[j, a, b] = math.exp(0.5 * (gammaln(a + 1) + gammaln(b + 1) + gammaln(j + 1)) - gammaln(t - a + 1) - gammaln(t - b + 1) - gammaln(t - j + 1))
    return c


@lru_cache(4)
def kernel(v):
    sd = math.sqrt(1 - v)
    return np.exp(-((S[None, :] - math.sqrt(v) * s[:, None]) / sd) ** 2 / 2) * 0.04 / (sd * ROOT)


def excess(y, b):
    """(1 - y)_+^(1 + b) - 1 + (1 + b) y and its derivative, without cancellation."""
    lo = np.minimum(y, 1 - 1e-15)
    ln = np.log1p(-lo)
    x = b * ln
    g = np.where(np.abs(y) < 1e-3, y * y * (0.5 + y / 6 + y * y / 12), (1 - lo) * ln + lo)
    e = np.where(np.abs(x) < 1e-3, x * x * (0.5 + x / 6 + x * x / 24), np.expm1(x) - x)
    return np.where(y < 1, b * g + (1 - lo) * e, (1 + b) * y - 1), np.where(y < 1, -(1 + b) * np.expm1(x), 1 + b)


def polynomial(z, grad=False):
    n = len(z) - FREE - 3
    x = np.clip(z[:n + 1], -300, 30)
    q = np.exp(x - x.max())
    half = products(n) @ q
    p = half @ q
    d = ((2 * half * q[None, :]) - np.outer(p / p[0], 2 * half[0] * q)) / p[0] if grad else None
    p = p / p[0]
    p[1:FREE + 1] += z[n + 1:n + 1 + FREE]
    return p, d


def omega(p, lt, lm, v, a, eps):
    """omega on the grid s, and ell, for the noise operator at sqrt(v), the order a and the budget eps."""
    b, t = 1 / (a - 1), math.exp(lt)
    psi = (p[1:] * v ** (-np.arange(1, len(p)) / 2)) @ HS[1:len(p)]
    norm = math.log1p(WS @ excess(t * psi, b)[0]) / (1 + b)
    x, over = math.expm1(math.log1p(eps) + norm) / t, t * psi > 1
    cut = p @ Hs[:len(p)] - kernel(v)[:, over] @ (psi[over] - 1 / t)
    return 1 - math.exp(lm) * (1 - x - cut), math.exp(lm + norm) / t


def value(z, nu, v, a, eps, soft=0.0):
    """ln k(nu) and its gradient in z = (ln q, low terms, ln tau, ln mu)."""
    p, dp0 = polynomial(z, True)
    g = HS[:len(p)] * (v ** (-np.arange(len(p)) / 2))[:, None]
    g[0] = 0
    b, t, mu = 1 / (a - 1), math.exp(min(max(z[-2], -90), 5)), math.exp(min(z[-1], 5))
    psi = p @ g
    e, de = excess(t * psi, b)
    m = WS @ e
    total = min(math.log1p(eps) + math.log1p(m) / (1 + b), 600)
    x, kk, over = math.expm1(total) / t, math.exp(total) / (1 + b) / (1 + m), t * psi > 1
    k0 = kernel(v)[:, over]
    cut = p @ Hs[:len(p)] - k0 @ (psi[over] - 1 / t)
    om, w = 1 - mu * (1 - x - cut), np.exp(-(s + nu) ** 2 / 2) * 0.05 / ROOT
    pos, on = (soft * np.logaddexp(0, om / soft), 1 / (1 + np.exp(-om / soft))) if soft else (np.maximum(om, 0), 1.0 * (om > 0))
    k, u = w @ pos, w * on
    back = u @ k0
    gp = mu * (u.sum() * kk * (g @ (WS * de)) + Hs[:len(p)] @ u - g[:, over] @ back)
    tail = [mu * (u.sum() * (kk * (WS @ (de * psi)) - x) - back.sum() / t), mu * (u @ (x + cut - 1))]
    return math.log(k), np.concatenate([gp @ dp0, gp[1:FREE + 1], tail]) / k


def improve(z, nu, v, a, eps, steps=250, softs=(0.02, 0.003, 0.0)):
    for soft in softs:
        z = minimize(value, z, args=(nu, v, a, eps, soft), jac=True, method="L-BFGS-B", options=dict(maxiter=steps, maxfun=2 * steps, ftol=1e-13, gtol=1e-9)).x
    return -value(z, nu, v, a, eps)[0], z


def square(nu, v, ld, n, starts=None):
    """The dual in chi squared for a square q^2, as in dealt_noise_bound.py: ln M and ln q."""
    c, j, k = products(n), np.arange(2 * n + 1), np.arange(n + 1)
    w, r, root = (-1.0) ** j * np.exp(j * math.log(nu) - 0.5 * gammaln(j + 1)), np.exp(-j * math.log(v)), 2.0 ** (ld / 2)
    r[0] = 0

    def f(a):
        q = np.exp(np.clip(a, -300, 30) - np.clip(a, -300, 30).max())
        half = c @ q
        p, dp = half @ q, 2 * half * q[None, :]
        top, size = w @ p, math.sqrt(r @ (p * p))
        low = p[0] - root * size
        if low <= 1e-12 * p[0] or top <= 0:
            return 10 + math.log(root * size / p[0]), ((r * p) @ dp) / size**2 - dp[0] / p[0]
        return math.log(top / low), (w @ dp) / top - (dp[0] - root * ((r * p) @ dp) / size) / low
    starts = starts or [k * math.log(th / 2) - 0.5 * gammaln(k + 1) - d * k * k for th in (0.3, 1, 2, 4, 6) for d in (0, 0.05, 0.2)]
    rough = sorted((minimize(f, a, jac=True, method="L-BFGS-B", options=dict(maxiter=300)) for a in starts), key=lambda x: x.fun)
    fine = min((minimize(f, x.x, jac=True, method="L-BFGS-B", options=dict(maxiter=5000, maxfun=10000, ftol=1e-15, gtol=1e-11)) for x in rough[:2]), key=lambda x: x.fun)
    return -fine.fun, np.clip(fine.x, -300, 30)


def start(x, v, a, eps):
    """A certificate from ln q, with tau where the budget and the quadratic term of the norm are level."""
    z = np.concatenate([x, np.zeros(FREE + 2)])
    p = polynomial(z)[0]
    z[-2] = 0.5 * math.log(2 * eps * (a - 1) / (p[1:] ** 2 @ v ** -np.arange(1.0, len(p))))
    return z


def build(part, parts):
    """Finds rows of certificates afresh (those whose index is part modulo parts). It writes lib<part>.json."""
    out = {}
    for i, rho in enumerate(RHO):
        if i % parts != part:
            continue
        v, last = 1 / (1 + rho), None
        for ld in LD:
            eps = 2.0**ld * (A0 - 1) / 2
            chi, x = square(NU0, v, ld, degree(rho))
            best = (-9, None)
            for z in [start(x, v, A0, eps)] + ([last - 0.35 * (np.arange(len(last)) == len(last) - 2)] if last is not None else []) \
                    + [start(square(NU0, v, ld + 3, degree(rho), [x])[1], v, A0, eps)]:
                best = max(best, improve(z, NU0, v, A0, eps), key=lambda r: r[0])
                if best[0] > chi - 0.006 * NU0:
                    break
            last = best[1]
            out["%d,%d" % (i, ld)] = [round(chi, 6), round(best[0], 6), [round(float(y), 7) for y in x], [round(float(y), 7) for y in last]]
        print(i, round(rho, 2), [(round(out["%d,%d" % (i, l)][0] / NU0, 3), round(out["%d,%d" % (i, l)][1] / NU0, 3)) for l in (-20, -30, -40, -50, -70)], flush=True)
        json.dump(out, open("lib%d.json" % part, "w"))


def join(parts):
    """Joins lib0.json and on into library.json, in the form of _reject_term.json. Each entry is tuned again from its neighbours of
    equal degree, and the best one stays. A library only starts the searches, whose results are evaluated on their own."""
    found = {k: np.array(x[3]) for part in range(parts) if Path("lib%d.json" % part).exists() for k, x in json.load(open("lib%d.json" % part)).items()}
    for key in list(found):
        i, ld = map(int, key.split(","))
        v, eps = 1 / (1 + RHO[i]), 2.0**ld * (A0 - 1) / 2
        near = [found.get("%d,%d" % (i + a, ld + b)) for a, b in ((0, 2), (0, -2), (1, 0), (-1, 0))]
        tuned = [improve(z, NU0, v, A0, eps) for z in near if z is not None and len(z) == len(found[key])]
        found[key] = max([(-value(found[key], NU0, v, A0, eps)[0], found[key])] + tuned, key=lambda r: r[0])[1]
    json.dump({"rho": [round(r, 4) for r in RHO], "z": {k: [round(float(y), 7) for y in z] for k, z in found.items()}}, open("library.json", "w"))


# ---- the library, and a smooth model of it that guides the search ----
from scipy.interpolate import CubicSpline, RectBivariateSpline
from scipy.special import log_ndtr, ndtr

TAU, D = 49, np.array([1280.0, 1536.0])
H = D / (2 * TAU)
NUS = np.geomspace(0.012, 0.6, 22)
ALPHA = [1, 1.35, 1.54, 1.68, 1.79, 1.88, 1.96, 2.04, 2.12, 2.21, 2.31, 2.43, 2.6, 2.85, 3.2, 3.8, 5, 8, 16, math.inf]  # orders in units of level / bits
line = lambda pts, n: np.array([[r1 ** (1 - u / n) * s1 ** (u / n), r2 ** (1 - u / n) * s2 ** (u / n)] for (r2, r1), (s2, s1) in zip(pts, pts[1:]) for u in range(n)] + [pts[-1][::-1]])
HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63)]
GATES = [(1.40, 7.9), (1.45, 7.43), (1.475, 7.2), (1.70, 5.13), (2.65, 2.65)]  # level with a stock key at 0.6 bit lost
widen = lambda bits: 1 + 0.0315 * (bits - 0.6)
tail_k = lambda om, nus: np.exp(-(s[None, :] + np.atleast_1d(nus)[:, None]) ** 2 / 2) @ np.maximum(om, 0) * 0.05 / ROOT


@lru_cache(None)
def library():
    return json.loads((Path(__file__).resolve().parent / "_reject_term.json").read_text())


RHO = library()["rho"] if (Path(__file__).resolve().parent / "_reject_term.json").exists() else RHO


@lru_cache(None)
def slopes():
    """-ln k(nu) / nu for each entry of the library, at its own order and budget."""
    out = np.zeros((len(LD), len(RHO), len(NUS)))
    for i, rho in enumerate(RHO):
        for j, ld in enumerate(LD):
            z = np.array(library()["z"]["%d,%d" % (i, ld)])
            out[j, i] = -np.log(np.minimum(tail_k(omega(polynomial(z)[0], z[-2], z[-1], 1 / (1 + rho), A0, 2.0**ld * (A0 - 1) / 2)[0], NUS), 1)) / NUS
    return CubicSpline(LD[::-1], out[::-1], axis=0)


@lru_cache(4096)
def model(ld):
    return RectBivariateSpline(np.log(RHO), np.log(NUS), slopes()(min(max(ld, LD[-1]), LD[0])))


def orders(kind, lq):
    """(a_1, eps, eta) for intervals of orders that cover all proofs of this kind: ('R', bits) or ('X', chi squared times Q)."""
    q, b0 = 2.0**lq, 2.0 ** (-20 - lq)
    if kind[0] == "X":
        r = math.sqrt(2 * (q * math.log1p(kind[1] / q) - math.log(b0)) / q)
        return [(2.0, math.expm1(math.log1p(kind[1] / q + b0 / q) / 2), r / (1 - r))]
    bits, out = kind[1], []
    need = lambda al: bits * LN2 if al == math.inf else ((al - 1) * LEVEL * LN2 - math.log(b0)) / (al * LEVEL / bits - 1)
    for lo, hi in zip(ALPHA, ALPHA[1:]):
        r = math.sqrt(2 * max(need(lo), need(hi)) / q)
        out.append((lo * LEVEL / bits, math.expm1((bits * LN2 * (1 - 1 / hi) + b0) / q), r / (1 - r)))
    return out


best_ld = lambda kind, lq: max(math.log2(2 * e / (a - 1)) for a, e, _ in orders(kind, lq))


def on_line(ln_count, passes=30, lq=37.0):
    """The line: the cap 2^lq at which Q times the count is 2^44, to a hundredth of a bit, and ln of the count there. ln_count(lq) grows with lq."""
    seen = {}
    while lq not in seen and len(seen) < passes:
        seen[lq] = ln_count(lq)
        gap = lq + seen[lq] / LN2 - 44
        if abs(gap) < 0.007:
            break
        slope = min(max((gap - last[1]) / (lq - last[0]), 1), 2) if len(seen) > 1 else 1
        last, lq = (lq, gap), max(round(lq - gap / slope, 2), 16.0)
    return min(seen.items(), key=lambda x: abs(x[0] + x[1] / LN2 - 44))


# ---- lengths: E exp(-theta sqrt(G)) as a mixture over a normal Z of E exp(-theta^2 G / 2 Z^2) ----
LZ = np.arange(-9, 2.4, 0.06)
WZ = 2 * np.exp(LZ - np.exp(2 * LZ) / 2) * 0.06 / ROOT
WIDE = np.concatenate([[0], np.geomspace(1e-4, 300, 90)])


def laplace(theta, r, b, keys="gauss", filtered=False):
    """The largest ln E exp(-theta sqrt(G)) over key widths, with E^0_b = 1 and r = (1 + theta_b) d_b / (Q E^0_b)."""
    beta = WIDE if keys == "gauss" else np.zeros(1)
    net = np.maximum(1 - np.sqrt(r * (beta / (1 + beta) if keys == "gauss" else beta + (keys == "concave"))), 0) ** 2
    if keys == "gauss" and 0 < r < 1:  # add the width at which the net shift is least
        beta, net = np.append(beta, r / (1 - r)), np.append(net, (1 - r) ** 2)
    xi = theta * theta / 2 * np.exp(-2 * LZ)[None, :] * (1 + beta)[:, None]
    ln = -(H[b] * net)[:, None] * np.log1p(xi / H[b])
    if filtered:
        ln = np.minimum(ln, -xi * net[:, None] + 2.706 * xi * xi / D[b])
    return float(np.log(np.exp(ln) @ WZ).max())


@lru_cache(None)
def length_model(b, keys, filtered):
    th, u = np.geomspace(0.01, 90, 26), np.linspace(0.02, 1, 26)
    tb = [[-laplace(t, 1 - x * x, b, keys, filtered) / t for x in u] for t in th]
    return RectBivariateSpline(np.log(th), u, tb)


def tune(z, nu, v, a, eps):
    """The best tau and mu for the polynomial of z."""
    p, b, w = polynomial(z)[0], 1 / (a - 1), np.exp(-(s + nu) ** 2 / 2) * 0.05 / ROOT
    psi, top = (p[1:] * v ** (-np.arange(1, len(p)) / 2)) @ HS[1:len(p)], p @ Hs[:len(p)]

    def at(lt):
        t = math.exp(lt)
        over = t * psi > 1
        gap = 1 - math.expm1(min(math.log1p(eps) + math.log1p(WS @ excess(t * psi, b)[0]) / (1 + b), 600)) / t - top + kernel(v)[:, over] @ (psi[over] - 1 / t)
        mus = np.exp(z[-1] + np.linspace(-0.12, 0.12, 25))
        ks = np.maximum(1 - mus[:, None] * gap[None, :], 0) @ w
        return math.log(ks.min()), lt, math.log(mus[int(np.argmin(ks))])
    mid = 0.5 * math.log(2 * eps * (a - 1) / (WS @ psi**2))
    best = min(at(lt) for lt in (z[-2], mid - 0.3, mid, mid + 0.3))
    for step in (0.2, 0.1, 0.04):
        best = min(best, at(best[1] - step), at(best[1] + step))
    return best[0], np.append(z[:-2], best[1:])


def certify(nu, rho, kind, lq, polish=25):
    """A certificate for each interval of orders, tuned from the library: (ln k(nu), order, eps, eta, z)."""
    v, row, found, pool = 1 / (1 + rho), int(np.argmin(np.abs(np.log(RHO) - math.log(rho)))), [], []
    for a, eps, eta in sorted(orders(kind, lq), key=lambda o: -o[1] / (o[0] - 1)):
        ld = math.log2(2 * eps / (a - 1))
        tries = pool or [np.array(library()["z"]["%d,%d" % (row, l)]) for l in sorted(LD, key=lambda l: abs(l - ld - 0.3))[:2]]
        best = min((tune(z, nu, v, a, eps) for z in tries), key=lambda y: y[0])
        if not found or best[0] > found[0][0] + 5e-4:
            g, z = improve(best[1], nu, v, a, eps, polish * (1 if found else 2), (0.003, 0.0))
            best = min(best, (-g, z), key=lambda y: y[0])
            pool = pool[:1] + [best[1]]
        found.append((best[0], a, eps, eta, best[1]))
    return found


class Case:
    """t signers, cap 2^lq, a kind of proof, widths, hard pairs, the factor m of the sharing, and the class of keys."""

    def __init__(c, t, lq, kind, widths, pts=HARD, scale=1.0, m=1.0, keys="gauss", keep=1.0, filtered=False, blocks=(0, 1)):
        c.t, c.lq, c.kind, c.m, c.keys, c.keep, c.filtered, c.blocks = t, lq, kind, m, keys, keep, filtered, blocks
        c.unit = TAU * D * scale**2 / np.array(widths, float) ** 2
        c.x2, c.x1 = np.log([p[0] for p in pts]), np.log([p[1] for p in pts])
        c.angles = np.linspace(0.12, 1.5, 16) if len(blocks) == 2 else np.array([math.pi / 2])
        c.powers = (1.0,) if keep == 1 else (8.0, 20.0, 50.0, 120.0)
        c.split = 2.0 if len(blocks) == 2 else 1.0

    def energy(c, parts, x2):
        """Squared shifts of the hard pair in deviations of a piece, for pieces of 1 / parts of the variance."""
        return c.unit * np.exp(2 * np.array([np.interp(x2, c.x2, c.x1), x2])) * parts

    def directions(c, theta):
        e = np.stack([np.cos(c.angles), np.sin(c.angles)])
        if len(c.blocks) == 2:
            w = e / np.sqrt(1 + theta)[:, None]
            e = np.concatenate([e, w / np.hypot(*w), np.eye(2)], axis=1)
        return e

    def rough(c, theta, x2, parts=None, full=False):
        """The model's -ln of what one party keeps, at the best direction."""
        theta = np.asarray(theta, float)
        e0 = c.energy(c.t + theta if parts is None else parts, x2)
        u = np.sqrt(np.maximum(1 - (1 + theta) * D / (2.0**c.lq * e0) * (c.keys != "free"), 0))
        e = c.directions(theta)
        noise = (e * e).T @ theta
        root, rho, mdl = np.sqrt(c.m * e0), np.log(np.clip(noise, RHO[0], RHO[-1])), model(round(best_ld(c.kind, c.lq), 2))
        best = (0.0, 0, 1.0)
        for r in c.powers:
            nu = np.maximum((root * u) @ e, 1e-4)
            k = 1.2 * np.maximum(mdl.ev(rho, np.log(np.clip(nu, NUS[0], NUS[-1]))), 0.2)
            a = [length_model(b, c.keys, c.filtered).ev(np.log(np.clip(c.split * r * k * e[b] * root[b], 0.01, 90)), max(u[b], 0.02)) * min(1, u[b] / 0.02) for b in (0, 1)]
            nu = np.maximum(sum(e[b] * root[b] * a[b] for b in (0, 1)), 1e-6)
            f = np.where(noise <= RHO[-1], np.minimum(nu, NUS[-1]) * mdl.ev(rho, np.log(np.clip(nu, NUS[0], NUS[-1]))) + math.log(c.keep) / r, 0)
            i = int(np.argmax(f))
            best = max(best, (float(f[i]), i, r))
        return best if full else best[0]

    def search(c):
        """The shares of the term and the hard pair that serve a proof best, on the model."""
        g = lambda y: (np.exp(np.clip(y[:2], math.log(RHO[0]), math.log(30000 if len(c.blocks) == 2 else RHO[-1]))), float(np.clip(y[2], c.x2[0], c.x2[-1])))
        f = lambda y: c.rough(*g(y))
        starts = sorted(([math.log(r * k), math.log(r), x] for r in (0.5, 1.5, 4, 9, 20, 50, 150) for k in (1, 30) for x in np.unique(np.linspace(c.x2[0], c.x2[-1], 5))), key=f)[:3]
        y = min((minimize(f, y, method="Nelder-Mead", options=dict(xatol=0.02, fatol=2e-5, initial_simplex=np.array(y) + np.vstack([np.zeros(3), np.diag([0.3, 0.3, 0.08])]))) for y in starts), key=lambda r: r.fun).x
        return g(y)

    def lengths(c, mid, e, root, r):
        """Slopes K near mid, each with ln of the product over blocks in the theorem."""
        return [(k, min(sum(laplace(c.split * p * k * e[b] * root[b], r[b], b, c.keys, c.filtered) for b in c.blocks if e[b] > 0) / (c.split * p) - math.log(c.keep) / p for p in c.powers))
                for k in mid * np.array([1.0, 1.08, 1.16, 1.25, 1.35, 1.5, 1.7, 2.0, 2.5])]

    @staticmethod
    def keeps(ks, nus, table):
        """The least c_0 + c_1 prod(...) over majorants c_0 + c_1 exp(-K nu) of k(min(nu, nubar))."""
        low = int(np.argmin(ks))
        return min([1.0] + [ks[top] + ((ks[:top + 1] - ks[top]) * np.exp(k * nus[:top + 1])).max() * (1 + 1e-4) * math.exp(min(ln, 50))
                            for top in {low, max(low * 2 // 3, 2)} for k, ln in table])

    def exact(c, theta, x2, parts=None, polish=25):
        """The theorem at these shares and this pair: the largest varrho over all intervals of orders, with its certificates."""
        theta = np.asarray(theta, float)
        e0 = c.energy(c.t + theta if parts is None else parts, x2)
        r = (1 + theta) * D / (2.0**c.lq * e0) * (c.keys != "free")
        f, i, _ = c.rough(theta, x2, parts, True)
        if f <= 0:
            return 1.0, []
        e, root = c.directions(theta)[:, i], np.sqrt(c.m * e0)
        rho = max(float(e * e @ theta), RHO[0])
        v, nu0, nus = 1 / (1 + rho), float(np.clip((root * np.sqrt(np.maximum(1 - r, 0))) @ e, 0.01, 0.6)), np.arange(0, 1.5, 0.005)
        found = certify(nu0, rho, c.kind, c.lq, polish)
        worst, seen, table = 0.0, None, None
        for ln, a, eps, eta, z in found:
            om, ell = omega(polynomial(z)[0], z[-2], z[-1], v, a, eps)
            ks = tail_k(om, nus)
            table = table or c.lengths(float(np.interp(nu0, nus, -np.gradient(np.log(ks), nus))), e, root, r)
            k = c.keeps(ks, nus, table) * (1 + eta) / (1 - eta) / (1 - 2.0 ** (-19 - c.lq) * (1 + ell + ell * eps))
            if k > worst:
                worst, seen = k, (z, v, a, eps, nu0, e)
        return min(worst, 1.0), seen

    def plain(c, x2, parts=None):
        """The theorem with no term, where h takes two values: -ln of what one party keeps, at the worst interval of orders."""
        e0 = c.energy(c.t if parts is None else parts, x2)
        r, root, out = D / (2.0**c.lq * e0) * (c.keys != "free"), np.sqrt(c.m * e0), []
        u = np.sqrt(np.maximum(1 - r, 0))
        size = np.hypot(*(root * u * np.isin((0, 1), c.blocks)))
        if size < 1e-6:
            return 0.0
        e = root * u * np.isin((0, 1), c.blocks) / size
        for cut, lm, eta in masses(c.kind, c.lq):
            hz = np.exp(-(cut + size) ** 2 / 2 - log_ndtr(-cut - size)) / ROOT
            i = int(np.argmax(lm - log_ndtr(-cut - 0.98 * size)))
            gain = max(lm[i] - log_ndtr(-cut[i] - size) - hz[i] * size + math.log(c.keep) / p
                       - sum(laplace(c.split * p * hz[i] * e[b] * root[b], r[b], b, c.keys, c.filtered) for b in c.blocks) / (c.split * p) for p in c.powers)
            out.append(gain - math.log((1 + eta) / (1 - eta)))
        return max(min(out), 0.0)

    def count(c, polish=25):
        theta, x2 = c.search()
        k, c.seen = c.exact(theta, x2, polish=polish)
        c.theta, c.pair = theta, x2
        return 1 / min(1.0, k**c.t + c.t * 2.0 ** (-19 - c.lq))

    def no_term(c):
        f = lambda x: c.plain(float(x))
        xs = np.unique(np.concatenate([c.x2, (c.x2[1:] + c.x2[:-1]) / 2]))
        i = int(np.argmin([f(x) for x in xs]))
        return math.exp(c.t * min(f(x) for x in np.linspace(xs[max(i - 1, 0)], xs[min(i + 1, len(xs) - 1)], 7)))


@lru_cache(256)
def masses(kind, lq):
    """For each interval of orders, ln of the least real mass of a tail of simulated mass Phibar(cut)."""
    cut, out = np.arange(0.05, 9.8, 0.02), []
    g = ndtr(-cut)
    for a, eps, eta in orders(kind, lq):
        lo, hi = np.zeros_like(g), np.ones_like(g)
        for _ in range(50):
            mid = (lo + hi) / 2
            over = g * mid**a + np.expm1(a * np.log1p(-g * mid) + (1 - a) * np.log1p(-g)) > math.expm1(a * math.log1p(eps))
            lo, hi = np.where(over, mid, lo), np.where(over, hi, mid)
        out.append((cut, np.log(np.maximum(g * lo - 2.0 ** (-19 - lq), 1e-300)), eta))
    return out


# ---- several widths on the second block ----
@lru_cache(None)
def gamma_model():
    th, sh = np.geomspace(1e-3, 60, 30), np.geomspace(0.01, 40, 30)
    tb = [[-math.log(np.exp(-k * np.log1p(t * t / 2 * np.exp(-2 * LZ) / k)) @ WZ) / t for k in sh] for t in th]
    return RectBivariateSpline(np.log(th), np.log(sh), tb)


class Staged(Case):
    """Response blocks (places, deviation): first z, then groups of places of w. The term has one variance on all groups but
    those in own, which take a share of their own. The budget of the second key block is shared among its groups."""

    def __init__(c, t, lq, bits, blocks, m=1.0, own=(), pts=GATES, level=True):
        super().__init__(t, lq, ("R", bits), (1, 1), pts, 1.0, m)
        c.n, c.sd, c.own, c.scale = np.array([b[0] for b in blocks], float), np.array([b[1] for b in blocks], float), list(own), widen(bits) if level else 1.0
        c.tied = [b for b in range(1, len(blocks)) if b not in own]

    def shares(c, theta):
        """theta on each block, from theta on z, on the finest tied group and on the free groups."""
        out = np.full(len(c.n), float(theta[-1]))
        g = c.sd[c.tied].min() ** 2 * theta[1] / (c.t + theta[1])
        out[0], out[c.tied] = theta[0], c.t * g / (c.sd[c.tied] ** 2 - g)
        return out

    def energy(c, th, x2):
        rho = np.exp(2 * np.array([np.interp(x2, c.x2, c.x1)] + [x2] * (len(c.n) - 1))) * c.scale**2
        return TAU * c.n * rho * (c.t + th) / c.sd**2

    def directions(c, th, e0):
        u = np.sqrt(np.maximum(1 - (1 + th) * c.n / (2.0**c.lq * e0), 0.01))
        e = np.concatenate([(np.sqrt(e0) * w)[:, None] / (1 + th[:, None] * np.array([0, 0.01, 0.02, 0.035, 0.06, 0.1, 0.17, 0.3, 0.6, 1.5, 5])) for w in (u, u * 0 + 1)], axis=1)
        e = np.concatenate([e, e * np.append(0.6, np.ones(len(th) - 1))[:, None], e * np.append(0, np.ones(len(th) - 1))[:, None]], axis=1)
        return e / np.sqrt((e * e).sum(axis=0))

    def rough(c, theta, x2, full=False):
        th = c.shares(theta)
        e0 = c.energy(th, x2)
        e, q = c.directions(th, e0), 2.0**c.lq
        noise, part, net, wide = (e * e).T @ th, e * np.sqrt(e0)[:, None], [], []
        for group, d in ((slice(0, 1), D[0]), (slice(1, None), D[1])):
            whole, hint = part[group].sum(axis=0), np.sqrt(d / q * ((e[group] ** 2) * (1 + th[group])[:, None]).sum(axis=0))
            r = np.minimum(hint / np.maximum(whole, 1e-12), 0.999) ** 2
            net.append(np.maximum(part[group] - np.sqrt(r) * d / q * e[group] ** 2 * (1 + th[group])[:, None] / np.maximum(hint, 1e-12), 0) * (hint < whole) / np.sqrt(1 - r))
            wide.append(part[group] / np.sqrt(1 - r))
        net, wide = np.concatenate(net) * math.sqrt(c.m), np.concatenate(wide) * math.sqrt(c.m)
        rho, mdl = np.log(np.clip(noise, RHO[0], RHO[-1])), model(round(best_ld(c.kind, c.lq), 2))
        k = 1.2 * np.maximum(mdl.ev(rho, np.log(np.clip(net.sum(axis=0), NUS[0], NUS[-1]))), 0.2)
        w = wide / np.sqrt(c.n)[:, None] + 1e-9
        shape = np.clip(c.n[:, None] / (2 * TAU) * (net / np.maximum(wide, 1e-12)) ** 2, 0.01, 40)
        nu = (net * gamma_model().ev(np.log(np.clip(k * net * w.sum(axis=0) / w, 1e-3, 60)), np.log(shape))).sum(axis=0)
        f = np.where(noise <= RHO[-1], np.minimum(nu, NUS[-1]) * mdl.ev(rho, np.log(np.clip(nu, NUS[0], NUS[-1]))), 0)
        i = int(np.argmax(f))
        return (float(f[i]), e[:, i], float(net[:, i].sum())) if full else float(f[i])

    def product(c, k, e, th, e0):
        """ln of the product over blocks, by Hoelder's inequality, at the key widths and the split of the budget that serve a proof best on a grid."""
        on, q = e > 0, 2.0**c.lq
        w = e * np.sqrt(e0 / c.n)
        p, total = w.sum() / np.maximum(w, 1e-300), 0.0
        for group, d in (([0], D[0]), (list(range(1, len(e))), D[1])):
            group = [b for b in group if on[b]]
            if not group:
                continue
            base = e[group] ** 2 * (1 + th[group])
            r = min(d / q * base.sum() / (e[group] @ np.sqrt(e0[group])) ** 2, 0.9999)
            beta = np.concatenate([[0], r / (1 - r) * np.geomspace(0.05, 20, 17), np.geomspace(0.01, 300, 10)])
            tilts = np.array(np.meshgrid(*[[0.0] if j == 0 else [-1.5, -0.6, -0.2, 0, 0.2, 0.6, 1.5] for j in range(len(group))])).reshape(len(group), -1)
            split = base[:, None] * np.exp(tilts * (r > 1e-3))
            split = np.unique(np.round(split / split.sum(axis=0), 9), axis=1)
            ln = 0.0
            for j, b in enumerate(group):
                keep = np.maximum(1 - np.sqrt((1 + th[b]) * d / q / e0[b] * split[j][None, :] * (beta / (1 + beta))[:, None]), 0) ** 2
                h = c.n[b] / (2 * TAU)
                xi = (p[b] * k * e[b]) ** 2 * c.m * e0[b] / 2 * np.exp(-2 * LZ[::2])[None, :] * (1 + beta)[:, None]
                ln = ln + np.log(np.exp(-(h * keep)[:, :, None] * np.log1p(xi / h)[:, None, :]) @ (2 * WZ[::2])) / p[b]
            total += float(np.max(ln))
        return total

    def exact(c, theta, x2, polish=25):
        th = c.shares(theta)
        e0, (f, e, nu0) = c.energy(th, x2), c.rough(theta, x2, True)
        if f <= 0:
            return 1.0
        rho, nus, worst, table = max(float(e * e @ th), RHO[0]), np.arange(0, 1.5, 0.005), 0.0, None
        nu0 = float(np.clip(nu0, 0.01, 0.6))
        for ln, a, eps, eta, z in certify(nu0, rho, c.kind, c.lq, polish):
            om, ell = omega(polynomial(z)[0], z[-2], z[-1], 1 / (1 + rho), a, eps)
            ks = tail_k(om, nus)
            table = table or [(k, c.product(k, e, th, e0)) for k in float(np.interp(nu0, nus, -np.gradient(np.log(ks), nus))) * np.array([1.0, 1.1, 1.2, 1.33, 1.5, 1.75, 2.2])]
            worst = max(worst, c.keeps(ks, nus, table) * (1 + eta) / (1 - eta) / (1 - 2.0 ** (-19 - c.lq) * (1 + ell + ell * eps)))
        return min(worst, 1.0)

    def bytes(c, theta):
        """Proposition 2 (a) of reject-capped.md on the noise of the pieces."""
        left = c.sd[1:] ** 2 * c.t / (c.t + c.shares(theta)[1:])
        return float(c.n[1:] @ np.log2(8380417 * np.sqrt(c.t / (2 * math.pi * math.e * left)))) / 8


# ---- certificates in several scores, in chi squared ----
def square_many(nu, th, ld, warm=None, steps=400):
    """The dual for a square of a polynomial in one score for each block: ln M and ln q."""
    order = np.argsort(th, kind="stable")
    nu, th = np.asarray(nu, float)[order], np.asarray(th, float)[order]
    n, top = len(nu), [5 if t > 45 else 7 if t > 14 else 9 if t > 5 else 12 if t > 1.6 else 15 for t in th]
    if warm is None or warm.shape != tuple(j + 1 for j in top):
        f, x, e = max((square(e @ nu, 1 / (1 + e * e @ th), ld, 14, [np.arange(15) * math.log(g) - 0.5 * gammaln(np.arange(15) + 1) - 0.05 * np.arange(15) ** 2 for g in (0.5, 2)]) + (e,)
                       for k in (0, 0.03, 0.1, 0.4) for e in [nu / (1 + k * th) / np.linalg.norm(nu / (1 + k * th))]), key=lambda y: y[0])
        idx = np.indices([j + 1 for j in top])
        tot = idx.sum(axis=0)
        warm = np.where(tot <= 14, x[np.minimum(tot, 14)], -60.0) + 0.5 * gammaln(tot + 1) + sum(idx[b] * math.log(max(e[b], 1e-9)) - 0.5 * gammaln(idx[b] + 1) for b in range(n))
    else:
        steps = steps // 5
    cs, w, r = [products(j) for j in top], 1.0, 1.0
    for b in range(n):
        j = np.arange(2 * top[b] + 1).reshape([-1 if i == b else 1 for i in range(n)])
        w, r = w * (-1.0) ** j * np.exp(j * math.log(max(nu[b], 1e-9)) - 0.5 * gammaln(j + 1)), r * np.exp(j * math.log(1 + th[b]))
    r.flat[0], root, one = 0, 2.0 ** (ld / 2), np.zeros(r.shape)
    one.flat[0] = 1
    size = [j + 1 for j in top]

    def forward(q):  # the coefficients of q^2; the first block has the highest degree
        flat = q.reshape(size[0], -1)
        a = np.einsum("jar,as->jrs", np.tensordot(cs[0], flat, (1, 0)), flat, optimize=True).reshape([-1] + size[1:] + size[1:])
        for b in range(1, n):
            a = np.moveaxis(np.tensordot(a, cs[b], ((b, n), (1, 2))), -1, b)
        return a

    def backward(g, q):
        for b in range(n - 1, 0, -1):
            g = np.moveaxis(np.tensordot(g, cs[b], (b, 0)), (-2, -1), (b, n))
        flat = q.reshape(size[0], -1)
        return np.tensordot(cs[0], g.reshape(g.shape[0], flat.shape[1], -1) @ flat.T, ((0, 2), (0, 2))).reshape(q.shape)

    def f(y):
        y = np.clip(y, -300, 30).reshape(warm.shape)
        q = np.exp(y - y.max())
        p = forward(q)
        num, norm = (w * p).sum(), math.sqrt((r * p * p).sum())
        low = p.flat[0] - root * norm
        if low <= 1e-12 * p.flat[0] or num <= 0:
            return 10 + math.log(root * norm / p.flat[0]), (2 * q * backward(r * p / norm**2 - one / p.flat[0], q)).ravel()
        return math.log(num / low), (2 * q * backward(w / num - (one - root * r * p / norm) / low, q)).ravel()
    fit = minimize(f, warm.ravel(), jac=True, method="L-BFGS-B", options=dict(maxiter=steps, maxfun=2 * steps, ftol=1e-12, gtol=1e-8))
    return max(-fit.fun, 0.0), np.clip(fit.x, -300, 30).reshape(warm.shape)


def merged(nu, th, ld):
    """ln M, shifts and shares from certificates in two scores: the blocks are cut by their share of the term, and each part is read along one direction."""
    order, best = np.argsort(th), (0.0, None, None)
    for cut in range(1, len(nu)):
        parts = order[:cut], order[cut:]
        if th[parts[1]].min() < 1.5 * th[parts[0]].max() + 0.3:
            continue
        for k in (0.0, 0.04) if len(nu) > 2 else (0.0,):
            e = [nu[g] / (1 + k * th[g]) / np.linalg.norm(nu[g] / (1 + k * th[g])) for g in parts]
            pair = [x @ nu[g] for x, g in zip(e, parts)], [x * x @ th[g] for x, g in zip(e, parts)]
            best = max(best, (square_many(*pair, ld)[0], *pair), key=lambda y: y[0])
    return best


def spread(c, theta, x2, credit=True, damp=None):
    """For eight ways to spend the hints: net shifts by block, the same less the discount for lengths, and the model's values
    for a certificate in one score and for a test on one score."""
    th = c.shares(theta)
    e0, q, ks = c.energy(th, x2), 2.0**c.lq, np.array([0, 0.01, 0.02, 0.035, 0.06, 0.1, 0.17, 0.3, 0.6, 1, 5])
    paid = 1 + th * credit  # hints count against piece and term, or against the piece
    th = damp(th) if damp else th
    e = np.sqrt(e0)[:, None] / (1 + (paid - 1)[:, None] * ks[[0, 2, 4, 5, 6, 7, 8, 9] if c.lq < 31 and credit else [4]])
    net, wide = [], []
    for group, d in ((slice(0, 1), D[0]), (slice(1, None), D[1])):
        whole, hint = (e[group] * np.sqrt(e0[group])[:, None]).sum(axis=0), np.sqrt(d / q * ((e[group] ** 2) * paid[group][:, None]).sum(axis=0))
        r = np.minimum(np.minimum(hint / whole, whole / hint), 0.998) ** 2
        net.append(np.maximum(np.sqrt(e0[group])[:, None] - np.sqrt(r) * d / q * e[group] * paid[group][:, None] / hint, 0) / np.sqrt(1 - r))
        wide.append(np.sqrt(e0[group])[:, None] / np.sqrt(1 - r))
    net, wide, mdl = np.concatenate(net) * math.sqrt(c.m) + 1e-9, np.concatenate(wide) * math.sqrt(c.m), model(round(best_ld(c.kind, c.lq), 2))
    at = lambda nu, rho: np.where(rho <= RHO[-1], np.minimum(nu, NUS[-1]) * mdl.ev(np.log(np.clip(rho, RHO[0], RHO[-1])), np.log(np.clip(nu, NUS[0], NUS[-1]))), 0)
    size = np.sqrt((net * net).sum(axis=0))
    up = at(size, np.minimum(1 / ((net / size) ** 2 / (1 + th)[:, None]).sum(axis=0) - 1, RHO[-1]))
    w = net / size * wide / np.sqrt(c.n)[:, None] + 1e-9
    less = net * gamma_model().ev(np.log(np.clip(1.2 * up / size * net * net / size * w.sum(axis=0) / w, 1e-3, 60)), np.log(np.clip(c.n[:, None] / (2 * TAU) * (net / wide) ** 2, 0.01, 40)))
    f = less[:, :, None] / (1 + th[:, None, None] * ks)
    f = f / np.sqrt((f * f).sum(axis=0))
    low = at((f * less[:, :, None]).sum(axis=0), (f * f * th[:, None, None]).sum(axis=0)).max(axis=1)
    return th, net, less, low, up


def two_scores(nu, th, kind, lq):
    """-ln k(nu) of a certificate in two scores at the worst interval of orders, for shifts of these lengths."""
    order = np.argsort(th, kind="stable")
    nu, th = np.asarray(nu, float)[order], np.asarray(th, float)[order]
    big, fine, worst = np.arange(-13, 13, 0.08) + 0.04, np.arange(-8.5, 11, 0.1) + 0.05, 9.0
    wb, v = np.exp(-big * big / 2) * 0.08 / ROOT, 1 / (1 + th)
    ker = [np.exp(-((big[None, :] - math.sqrt(x) * fine[:, None]) ** 2) / (2 - 2 * x)) * 0.08 / (math.sqrt(1 - x) * ROOT) for x in v]
    w = [np.exp(-(fine + x) ** 2 / 2) * 0.1 / ROOT for x in nu]
    polys = []
    for more in (0.0, 1.5, 3.0):
        q = np.exp(square_many(nu, th, best_ld(kind, lq) + more)[1])
        p = np.einsum("jab,kcd,ac,bd->jk", products(q.shape[0] - 1), products(q.shape[1] - 1), q, q, optimize=True)
        p = p / p[0, 0]
        h = [hermite(big, n - 1) * (x ** (-np.arange(n) / 2))[:, None] for n, x in zip(p.shape, v)]
        polys.append((h[0].T @ p @ h[1] - 1, hermite(fine, p.shape[0] - 1).T @ p @ hermite(fine, p.shape[1] - 1)))
    for a, eps, eta in orders(kind, lq):
        b, best = 1 / (a - 1), 9.0
        for psi, top in polys:
            def at(lt):
                t = math.exp(lt)
                gap = 1 - math.expm1(min(math.log1p(eps) + math.log1p(wb @ excess(t * psi, b)[0] @ wb) / (1 + b), 600)) / t - top + ker[0] @ np.maximum(psi - 1 / t, 0) @ ker[1].T
                return min(math.log(w[0] @ np.maximum(1 - mu * gap, 0) @ w[1]) for mu in (0.97, 1.0, 1.02, 1.04, 1.06, 1.09, 1.12, 1.16))
            mid = 0.5 * math.log(2 * eps * (a - 1) / (wb @ psi**2 @ wb))
            best = min(best, *(at(mid + d) for d in (-0.6, -0.25, 0, 0.3)))
        worst = min(worst, -best - math.log((1 + eta) / (1 - eta)))
    return worst


if __name__ == "__main__":
    import sys
    join(int(sys.argv[2])) if sys.argv[1] == "join" else build(int(sys.argv[1]), int(sys.argv[2]))
