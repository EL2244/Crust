"""A Markov chain on two key parts and k challenges, for hidden-directions-chain.py.

The state holds u and u' as 128 x 22 standard normal coordinates (10 of the first block and 12 of the second at each pair of roots) and k challenges of 49 signs.
Copy i of the chain has weight exp(tilt_i sum(rho_c) + sum(ln G(rho_c)) - stiff_i (H - centre_i)^2 / 2), where the middle term may be off and
H = 128 <u, u'>_0 / (|u| |u'|) is the overlap at root 0 in the metric of the shift. Neighbouring copies swap.
The overlap at each other root, and at root 0 too if no copy is held there, stays within 2 in size.
These weights read only the directions of u and u'. The length of a key part is independent of its direction, so the key check enters as the chance
that a length passes it in the given direction.
"""
from math import exp, log, pi, sqrt

import numpy as np
from numba import njit
from scipy.stats import chi2

N, TAU, R, SPLIT, WIDE = 256, 49, 128, 10, 22
FILTER = 1 + 4097 / TAU ** 2
PASS = chi2.logcdf(R * WIDE * np.linspace(0, 2, 8001)[1:], R * WIDE)  # ln Pr[|u|^2 <= 2816 z] at z = 1/4000, 2/4000, ...


@njit
def forms(a, b, first, second):
    aa = bb = ab = 0.0
    for d in range(WIDE):
        w = first if d < SPLIT else second
        aa, bb, ab = aa + w * a[d] * a[d], bb + w * b[d] * b[d], ab + w * a[d] * b[d]
    return aa, bb, ab


@njit
def passes(total, squares, length):
    """ln of the chance that a key part in this direction has mean(h) + (64 / 49) sd(h) <= 1.44."""
    at = 4000 * 1.44 * length / (R * WIDE) / (total / R + 64 / TAU * sqrt(max(0.0, squares / R - (total / R) ** 2))) - 1
    i = min(int(at), len(PASS) - 2)
    return PASS[i] + min(1.0, at - i) * (PASS[i + 1] - PASS[i])


@njit
def score(p, tilt, lng):
    """tilt sum(rho) + sum(ln G(rho)), with ln G read from a table on (0, 1]."""
    out = 0.0
    for c in range(p.shape[1]):
        rho = p[2, c] / sqrt(p[0, c] * p[1, c])
        out += tilt * rho
        if len(lng):
            if rho <= 0:
                return -np.inf
            at = rho * (len(lng) - 1)
            i = min(int(at), len(lng) - 2)
            out += lng[i] + (at - i) * (lng[i + 1] - lng[i])
    return out


@njit
def run(k, tilt, stiff, centre, lng, ratio, checked, flat, seed, burn, sweeps):
    """Rows (rho_c1, ..., rho_ck, plain cosine, H) for each sweep and copy, and the least rate of swaps."""
    np.random.seed(seed)
    n, first, second = len(tilt), ratio / (SPLIT * ratio + WIDE - SPLIT), 1 / (SPLIT * ratio + WIDE - SPLIT)
    cos, sin = np.empty((N, R)), np.empty((N, R))
    for p in range(N):
        for r in range(R):
            cos[p, r], sin[p, r] = np.cos(pi * p * (2 * r + 1) / N), np.sin(pi * p * (2 * r + 1) / N)
    u, h, x, p = np.empty((n, 2, R, WIDE)), np.empty((n, 3, R)), np.ones((n, k, R)), np.empty((n, 3, k))
    place, sign, re, im = np.empty((n, k, N), np.int64), np.empty((n, k, TAU)), np.empty((n, k, R)), np.empty((n, k, R))
    for i in range(n):
        u[i] = np.random.standard_normal((2, R, WIDE))
        if len(lng):
            u[i, 1] = 0.4 * u[i, 0] + sqrt(0.84) * u[i, 1]
        for r in range(R):
            h[i, 0, r], h[i, 1, r], h[i, 2, r] = forms(u[i, 0, r], u[i, 1, r], first, second)
        for c in range(0 if flat else k):
            while True:
                place[i, c], sign[i, c] = np.random.permutation(N), np.where(np.random.random(TAU) < 0.5, 1.0, -1.0)
                re[i, c], im[i, c] = sign[i, c] @ cos[place[i, c, :TAU]], sign[i, c] @ sin[place[i, c, :TAU]]
                x[i, c] = (re[i, c] ** 2 + im[i, c] ** 2) / TAU
                if (x[i, c] ** 2).mean() <= FILTER:
                    break
    start = 1 if stiff[0] else 0
    who, step, swaps, out = np.arange(n), np.full((n, 2), 0.3), np.zeros(n), np.empty((sweeps, n, k + 2))
    a, b, new, xr, xi, xx, value, overlap = np.empty(WIDE), np.empty(WIDE), np.empty((3, k)), np.empty(R), np.empty(R), np.empty(R), np.empty(n), np.empty(n)
    for sweep in range(burn + sweeps):
        for w in range(n):
            i = who[w]
            if sweep % 50 == 0 and not flat:
                for c in range(k):
                    re[i, c], im[i, c] = sign[i, c] @ cos[place[i, c, :TAU]], sign[i, c] @ sin[place[i, c, :TAU]]
            p[i] = h[i] @ x[i].T
            t0, t1, s0, s1 = h[i, 0].sum(), h[i, 1].sum(), (h[i, 0] ** 2).sum(), (h[i, 1] ** 2).sum()
            l0, l1, most = (u[i, 0] ** 2).sum(), (u[i, 1] ** 2).sum(), np.abs(h[i, 2, start:]).max()
            now = score(p[i], tilt[w], lng) - stiff[w] * (R * h[i, 2, 0] / sqrt(t0 * t1) - centre[w]) ** 2 / 2
            now += passes(t0, s0, l0) + passes(t1, s1, l1) if checked else 0.0
            for move in range(3 * R + (60 if stiff[w] else 0)):
                r, kind, prior = move % R if move < 3 * R else 0, np.random.randint(5 if move >= 2 * R else 2), 0.0
                s = step[w, 1 if r == 0 else 0]
                if kind == 4:  # both parts at this root times one factor
                    t = 0.3 * s * (2 * np.random.random() - 1)
                    a[:], b[:] = exp(t) * u[i, 0, r], exp(t) * u[i, 1, r]
                    prior = 2 * WIDE * t - (exp(2 * t) - 1) * ((u[i, 0, r] ** 2).sum() + (u[i, 1, r] ** 2).sum()) / 2
                else:  # a fresh share of noise in u, u', their sum or their difference
                    for d in range(WIDE):
                        y, z, g = u[i, 0, r, d], u[i, 1, r, d], np.random.standard_normal()
                        if kind < 2:
                            a[d], b[d] = (sqrt(1 - s * s) * y + s * g, z) if kind == 0 else (y, sqrt(1 - s * s) * z + s * g)
                        else:
                            e = 1.0 if kind == 2 else -1.0
                            change = (sqrt(1 - s * s) - 1) * (y + e * z) / 2 + s * g / sqrt(2.0)
                            a[d], b[d] = y + change, z + e * change
                aa, bb, ab = forms(a, b, first, second)
                n0, n1 = t0 + aa - h[i, 0, r], t1 + bb - h[i, 1, r]
                q0, q1, took = s0 + aa * aa - h[i, 0, r] ** 2, s1 + bb * bb - h[i, 1, r] ** 2, 0.0
                m0, m1 = l0, l1
                for d in range(WIDE):
                    m0, m1 = m0 + a[d] ** 2 - u[i, 0, r, d] ** 2, m1 + b[d] ** 2 - u[i, 1, r, d] ** 2
                for c in range(k):
                    new[0, c], new[1, c], new[2, c] = p[i, 0, c] + x[i, c, r] * (aa - h[i, 0, r]), p[i, 1, c] + x[i, c, r] * (bb - h[i, 1, r]), p[i, 2, c] + x[i, c, r] * (ab - h[i, 2, r])
                then = score(new, tilt[w], lng) - stiff[w] * (R * (ab if r == 0 else h[i, 2, 0]) / sqrt(n0 * n1) - centre[w]) ** 2 / 2
                then += passes(n0, q0, m0) + passes(n1, q1, m1) if checked else 0.0
                room, was = 2 * sqrt(n0 * n1) / R, h[i, 2, r]
                if r >= start and abs(ab) > room:
                    then = -np.inf
                elif most > room:  # most is an upper bound, so look again
                    h[i, 2, r] = ab
                    then = then if np.abs(h[i, 2, start:]).max() <= room else -np.inf
                    h[i, 2, r] = was
                if log(np.random.random()) < then - now + prior:
                    most = max(most, abs(ab)) if r >= start else most
                    u[i, 0, r], u[i, 1, r], p[i], now, took = a, b, new, then, 1.0
                    h[i, 0, r], h[i, 1, r], h[i, 2, r], t0, t1, s0, s1, l0, l1 = aa, bb, ab, n0, n1, q0, q1, m0, m1
                if sweep < burn:
                    step[w, 1 if r == 0 else 0] = min(1.0, s * exp(0.004 * (took - 0.35)))
            for c in range(0 if flat else k):
                here = score(p[i, :, c:c + 1], tilt[w], lng)
                for move in range(12):  # one sign moves to a free place, or turns
                    j, to, e = np.random.randint(TAU), np.random.randint(TAU - 1, N), 1.0 if np.random.random() < 0.5 else -1.0
                    to = j if to == TAU - 1 else to
                    old, q, square, p0, p1, p2 = place[i, c, j], place[i, c, to], 0.0, 0.0, 0.0, 0.0
                    for r in range(R):
                        xr[r] = re[i, c, r] + e * cos[q, r] - sign[i, c, j] * cos[old, r]
                        xi[r] = im[i, c, r] + e * sin[q, r] - sign[i, c, j] * sin[old, r]
                        xx[r] = (xr[r] * xr[r] + xi[r] * xi[r]) / TAU
                        square, p0, p1, p2 = square + xx[r] * xx[r], p0 + xx[r] * h[i, 0, r], p1 + xx[r] * h[i, 1, r], p2 + xx[r] * h[i, 2, r]
                    if square <= R * FILTER:
                        new[0, 0], new[1, 0], new[2, 0] = p0, p1, p2
                        there = score(new[:, :1], tilt[w], lng)
                        if log(np.random.random()) < there - here:
                            re[i, c], im[i, c], x[i, c], here = xr, xi, xx, there
                            p[i, 0, c], p[i, 1, c], p[i, 2, c] = p0, p1, p2
                            place[i, c, j], place[i, c, to], sign[i, c, j] = q, old, e
            value[i], overlap[i] = (p[i, 2] / np.sqrt(p[i, 0] * p[i, 1])).sum(), R * h[i, 2, 0] / sqrt(h[i, 0].sum() * h[i, 1].sum())
        for w in range(sweep % 2, n - 1, 2):
            i, j = who[w], who[w + 1]
            gain = (tilt[w] - tilt[w + 1]) * (value[j] - value[i])
            gain += stiff[w] * ((overlap[i] - centre[w]) ** 2 - (overlap[j] - centre[w]) ** 2) / 2
            gain += stiff[w + 1] * ((overlap[j] - centre[w + 1]) ** 2 - (overlap[i] - centre[w + 1]) ** 2) / 2
            if log(np.random.random()) < gain:
                who[w], who[w + 1] = j, i
                swaps[w] += 2 / (burn + sweeps)
        for w in range(n if sweep >= burn else 0):
            i = who[w]
            out[sweep - burn, w, :k] = p[i, 2] / np.sqrt(p[i, 0] * p[i, 1])
            out[sweep - burn, w, k] = (u[i, 0] * u[i, 1]).sum() / sqrt((u[i, 0] ** 2).sum() * (u[i, 1] ** 2).sum())
            out[sweep - burn, w, k + 1] = overlap[i]
    return out, swaps[:-1].min()


def unbias(energy):
    """Log weights that undo the biases of all copies (the multistate form of Bennett's method). energy[s, i] is the bias of copy i at sample s."""
    copies = energy.shape[1]
    own = energy.reshape(-1, copies, copies)
    up, down = own[:, np.arange(copies - 1), np.arange(1, copies)] - own[:, np.arange(copies - 1), np.arange(copies - 1)], own[:, np.arange(1, copies), np.arange(copies - 1)] - own[:, np.arange(1, copies), np.arange(1, copies)]
    total = lambda v, axis: np.log(np.exp(v - v.max(axis, keepdims=True)).sum(axis)) + v.max(axis)
    free = np.concatenate([[0], np.cumsum(total(up / 2, 0) - total(down / 2, 0))])
    for _ in range(60):
        weight = -total(energy - free, 1)
        free = total(energy + weight[:, None], 0)
        free -= free[0]
    return weight - total(weight, 0)
