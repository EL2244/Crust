"""The chain of earned_names_inputs.py: the chance that an attempt signs, after each reply, from public values and messages alone."""
from math import erfc, pi, sqrt

import numpy as np
from numba import njit

from _rime_capped_parts import CELL, ML, Q, times, weigh
from _rime_earned_public import ONE, centre

EXTRA, SPAN = 1 / 30, 60
LAM = 2.0 ** (1 - np.arange(24) / 2)
PSI = np.expm1(LAM) - LAM


@njit
def within(x, h, sd): return 1.0 if abs(x) + 9 * sd < h else (erfc((x - h) / (sd * 1.4142135623730951)) - erfc((x + h) / (sd * 1.4142135623730951))) / 2


@njit
def add(f, p0, p1):
    if p1 > 1e-13:
        for j in range(len(f) - 1, 0, -1):
            f[j] = f[j] * p0 + f[j - 1] * p1
        f[0] *= p0
    elif p0 < 1.0:
        f *= p0


@njit
def box(z, sd, top):
    p = 1.0
    for x in z:
        p *= within(x, top, sd)
    return p


@njit
def hints(delta, sd, omega, skip):
    """The chances of 0 to omega hints with no place out of reach, over the places that skip does not mark."""
    f = np.zeros(omega + 1)
    f[0] = 1.0
    for i in range(len(delta)):
        if not skip[i]:
            p0 = within(delta[i], CELL / 2, sd[i])
            add(f, p0, within(delta[i], CELL, sd[i]) - p0)
    return f


@njit
def forecast(f, v0, R, D, nd, fine, sd):
    """G after the digits of the first k parties, for each k: means over the digits of the others, place by place. R holds partial sums, and D[m] the masses of a sum of m digits."""
    T, out, w = len(R) - 1, np.empty(len(R)), len(D[0]) // 2
    g = np.empty((len(R), len(f)))
    for k in range(T + 1):
        g[k] = f
    t0, t1 = np.empty(4 * SPAN + 1), np.empty(4 * SPAN + 1)
    for i in range(len(v0)):
        lo, hi = max(R[:, i].min() - w, -2 * SPAN), min(R[:, i].max() + w, 2 * SPAN)
        for a in range(lo, hi + 1):
            c = (a + nd // 2) % nd - nd // 2
            x = ((v0[i] + c * fine) % (Q - 1) + CELL // 2) % CELL - CELL // 2 + (a - c) * fine
            t0[a + 2 * SPAN] = within(x, CELL / 2, sd)
            t1[a + 2 * SPAN] = within(x, CELL, sd) - t0[a + 2 * SPAN]
        for k in range(T + 1):
            p0, p1 = 0.0, 0.0
            for t in range(-w, w + 1):
                m = D[T - k, t + w]
                if m > 1e-15:
                    a = min(max(R[k, i] + t, lo), hi) + 2 * SPAN
                    p0 += m * t0[a]
                    p1 += m * t1[a]
            add(g[k], p0, p1)
    for k in range(T + 1):
        out[k] = g[k].sum()
    return out


@njit
def chance(u, e, places, va, vb, fine, most):
    """The chance to keep of a nonce. Only the store of sessions reads it, to draw the coin again."""
    w, keep = np.empty(17), 0.0
    for i in places:
        keep += np.log(weigh(u[i] + e[i] * vb / va, vb * (va - vb) / va, fine, w)[1] / most)
    return min(1.0, np.exp(keep))


def ideal(r):
    """Masses of sums of ideal digits, and the ideal chance to keep of one party."""
    v, t = r.va - r.vb, np.arange(-30, 31)
    one = np.exp(-(t * r.fine) ** 2 / (2 * v)) / sqrt(2 * pi * v)
    keep, D = (one.sum() * sqrt(2 * pi * r.vb * v / r.va) / r.most2) ** r.nb, [np.eye(1, 61, 30)[0]]
    for _ in range(r.T):
        D.append(np.convolve(D[-1], one / one.sum(), "same"))
    return np.array(D), keep


def variances(r, I):
    var = np.repeat([r.vw, r.va], [256, r.n2 - 256])
    var[I] = r.vb
    return var


def before(k, v0, u, I, digits):
    """M^T times the mean of G after the digits of the first 0 to T parties, given that all keep."""
    r, D, skip = k.row, k.once(ideal_of, k.row.number)[0], np.zeros(k.row.n2, bool)
    skip[I], more = True, (r.ps.tau - 1) * ((k.t0.astype(float) ** 2).mean() + k.wide[1])
    sd = np.sqrt((r.T + EXTRA) * variances(r, I) + more)
    f = hints(centre(v0 % (Q - 1), CELL).astype(float), sd, r.ps.omega, skip)
    R = np.cumsum([np.zeros(r.nb, np.int64)] + [np.zeros(r.nb, np.int64) if d is None else d for d in digits], axis=0)
    return forecast(f, v0[I], R, D, r.nd, r.fine, sd[I[0]]) * box(u.astype(float), sqrt((r.T + EXTRA) * r.v1 + (r.ps.tau - 1) * k.wide[0]), r.ps.gamma1 - r.ps.beta)


def ideal_of(number):
    from _rime_earned_public import row
    return ideal(row(number))


def phi(k, u, delta, I, x, s):
    """The mean of pass at x plus a normal of covariance s Sigma(I)."""
    r, t = k.row, k.row.ps.tau - 1
    return box(u + x[:r.n1], sqrt(s * r.v1 + t * k.wide[0]), r.ps.gamma1 - r.ps.beta) * hints(delta - x[r.n1:], np.sqrt(s * variances(r, I) + t * k.wide[1]), r.ps.omega, np.zeros(r.n2, bool)).sum()


def shift(c, x): return times(c - ONE, np.rint(x * 1024).astype(np.int64)) / 1024
def gap(k, o, points, w1, c): return ML.centred((o + sum(points) + times(c - ONE, k.t0) - CELL * w1) % Q).astype(float)
def residue(k, point, t, c, z): return ML.centred((point + times(c - ONE, t) - k.image(z)) % Q)
def far(k, I, z, rho): return abs(z).max() >= k.row.ps.gamma1 - k.row.ps.beta or (rho.astype(float) ** 2 > 196 * variances(k.row, I)).any()


def after(k, u, delta, I, c, phis, zbar):
    """pi before the responses and after those of the first 1 to T parties."""
    T, centres = k.row.T, [-shift(c, p) for p in phis]
    return np.array([phi(k, u, delta, I, sum(zbar[:a], np.zeros(len(centres[0]))) + sum(centres[a:], np.zeros(len(centres[0]))), T - a + EXTRA) for a in range(len(zbar) + 1)])


def value(p): return 1 - np.prod(1 - p)


@njit
def first(p, alive, q, b, cap):
    """Attempts come by falling p. Each live one passes a coin of bias b, and then one of bias q in each of two copies. The first cap that pass are asked in turn until one signs.
    Gives the means of U and of -R/4, for the number R that is asked, and their variances over the first coins."""
    f, g = np.zeros((4, cap + 1, cap + 1)), np.zeros((2, cap + 1))      # moments of products P and counts R: PP, PR, RP, RR; P, R
    f[0, 0, 0] = g[0, 0] = 1.0
    for j in range(len(p)):
        if alive[j]:
            h = f * (1 - b + b * (1 - q) ** 2)
            for x in range(cap + 1):
                for y in range(cap + 1):
                    pp, pr, rp, rr = f[0, x, y], f[1, x, y], f[2, x, y], f[3, x, y]
                    if pp + rr > 0:
                        for s in range(1, 4):
                            m, n, w = s & 1 and x < cap, s & 2 and y < cap, b * q * (q if s == 3 else 1 - q)
                            a1, a2, x1, y1 = 1 - p[j] if m else 1.0, 1 - p[j] if n else 1.0, x + 1 if m else x, y + 1 if n else y
                            h[0, x1, y1] += w * a1 * a2 * pp
                            h[1, x1, y1] += w * a1 * (pr + (pp if n else 0.0))
                            h[2, x1, y1] += w * a2 * (rp + (pp if m else 0.0))
                            h[3, x1, y1] += w * (rr + (pr if m else 0.0) + (rp if n else 0.0) + (pp if m and n else 0.0))
            f = h
            for x in range(cap - 1, -1, -1):
                mp, mr = g[0, x] * b * q, g[1, x] * b * q
                g[0, x] -= mp
                g[1, x] -= mr
                g[0, x + 1] += mp * (1 - p[j])
                g[1, x + 1] += mr + mp
    return np.array([1 - g[0].sum(), -g[1].sum() / 4]), np.array([f[0].sum() - g[0].sum() ** 2, (f[3].sum() - g[1].sum() ** 2) / 16])


def both(p):
    """U and -R/4 for attempts that are asked in turn until one signs."""
    left = np.cumprod(np.append(1.0, 1 - p))
    return np.array([1 - left[-1], -left[:-1].sum() / 4])
