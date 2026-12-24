"""Tables with matched moments for section 3 of proofs/lower-bounds/hidden-directions.md: attempts, bands, bytes and the count by entropy.

Run: python3 hidden-matched.py

A table R lies under M times the envelope min(1, e^(Bx - B^2/2)), has mass 1 under the Gaussian and no Hermite coefficient
of orders 1 to 2j - 2. At the least M it is 0 on j - 1 bands and meets the envelope elsewhere. A linear program on a grid
gives the ends of the bands roughly and Newton's method exactly. The polynomial P of degree 2j - 2 with these ends as roots
is positive where the table meets its envelope, so E P = E R P <= M E (envelope P_+) for every table, with equality here.
"""
from math import e, log, log2, pi, sqrt

import mpmath as mp
import numpy as np
from numpy.polynomial.hermite_e import hermeroots
from scipy.optimize import brentq, linprog
from scipy.special import ndtr

mp.mp.dps = 60
ROOM, BYTES, ERROR = 1.2, 4416, mp.mpf(2) ** -64
KEY = ((1280, 6.3, 124000), (1536, 1.41, 24500))  # coefficients, deviation of the shortest hard key part, width of the nonce
B0 = sqrt(49 * sum(n * s * s / w**2 for n, s, w in KEY))
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def hermite(x, n):
    h = [x * 0 + 1, x]
    for k in range(1, n):
        h.append(x * h[k] - k * h[k - 1])
    return h[:n + 1]


def moments(a, b, shift, n):
    """The integrals of He_0 to He_n against phi(x - shift) over [a, b]; He_k(y + shift) = sum C(k, i) shift^(k - i) He_i(y)."""
    edge = lambda y: [mp.mpf(y > 0)] + [0] * n if mp.isinf(y) else [mp.ncdf(y)] + [-mp.npdf(y) * h for h in hermite(y, n)[:n]]
    d = [v - u for u, v in zip(edge(a - shift), edge(b - shift))]
    return [sum(mp.binomial(k, i) * shift ** (k - i) * d[i] for i in range(k + 1)) for k in range(n + 1)]


def kept(ends, b, n):
    """The same against phi times the envelope, which is phi(x - b) under b / 2 and phi(x) above, outside the bands."""
    cuts, out = [-mp.inf] + list(ends) + [mp.inf], [0] * (n + 1)
    for lo, hi in zip(cuts[::2], cuts[1::2]):
        for u, v, s in ((lo, min(hi, b / 2), b), (max(lo, b / 2), hi, 0)):
            if u < v:
                out = [x + y for x, y in zip(out, moments(u, v, mp.mpf(s), n))]
    return out


def on_grid(j, b, step=0.01):
    """The linear program: 1 / M and the ends of the bands."""
    x = np.arange(-11, 11, step) + step / 2
    w = np.exp(-np.where(x < b / 2, x - b, x) ** 2 / 2) * step / sqrt(2 * pi)
    h = np.array(hermite(x, 2 * j - 2))
    h /= np.sqrt(np.cumprod(np.maximum(np.arange(2.0 * j - 1), 1)))[:, None]
    scale = np.sqrt(w)  # the unknowns are the table times the root of its weight
    r = linprog(-scale, A_eq=h[1:] * scale, b_eq=np.zeros(2 * j - 2), bounds=np.c_[0 * w, scale], method="highs")
    dual = 1 + r.eqlin.marginals @ h[1:]
    return -r.fun, x[1:][np.diff(dual > 0)] - step / 2


def solve(j, b, start):
    b, t, n = mp.mpf(b), mp.matrix(list(start)), 2 * j - 2
    for _ in range(60):
        f, jac = mp.matrix(kept(t, b, n)[1:]), mp.matrix(n, n)
        for i in range(n):
            h, w = hermite(t[i], n), mp.npdf(t[i] - (b if t[i] < b / 2 else 0)) * (-1) ** i
            for k in range(n):
                jac[k, i] = w * h[k + 1]
        d = mp.lu_solve(jac, f)
        t -= d * min(1, 0.05 / mp.norm(d, mp.inf))
        if mp.norm(d, mp.inf) < mp.mpf(10) ** -30:
            return 1 / kept(t, b, n)[0], list(t)
    raise ArithmeticError((j, b))


def dual(ends, b):
    """E P / E (envelope P_+) for the polynomial with these roots, by quadrature."""
    p = lambda x: mp.fprod(x - t for t in ends)
    cuts = [-40] + ends + [40]
    low = sum(mp.quad(lambda x: p(x) * mp.npdf(x - (b if x < b / 2 else 0)), sorted({u, v, min(max(b / 2, u), v), max(u, v - 8), min(v, u + 8)})) for u, v in zip(cuts[::2], cuts[1::2]))
    return mp.quad(lambda x: p(x) * mp.npdf(x), range(-40, 41, 4)) / low


def cut(b):
    """The least M of the plain cut at the error 2^-64."""
    b = mp.mpf(b)
    deficit = lambda k: (lambda m: mp.ncdf(-k) - 2 * mp.sqrt(m) * mp.exp(-b * b / 8) * mp.ncdf(-k - b / 2) + m * mp.ncdf(-k - b))(mp.exp(k * b + b * b / 2))
    k = brentq(lambda k: float(mp.log(deficit(mp.mpf(k)) / ERROR)), 5, 10, xtol=1e-12)
    return float(mp.exp(k * b + b * b / 2))


def divergence(m, ends, b):
    """E R ln R: ln M, and the exponent of the envelope under b / 2."""
    cuts = [-mp.inf] + ends + [mp.inf]
    low = [moments(u, min(v, b / 2), mp.mpf(b), 1) for u, v in zip(cuts[::2], cuts[1::2]) if u < b / 2]
    return float(mp.log(m) + m * sum(b * x[1] - b * b / 2 * x[0] for x in low))


JS, TS, M, ENDS, GRID = (3, 5, 6, 7, 8, 9, 10, 11, 14), (9, 13, 17), {}, {}, {}
for j in JS:
    for t in TS:
        b = ROOM * B0 * sqrt(t)
        p, start = on_grid(j, b)
        m, ENDS[j, t] = solve(j, b, start)
        M[j, t], GRID[j, t] = float(m), 1 / p
row = lambda name, f, form: print(name.ljust(34) + " | ".join(form % f(j) for j in JS))
b17 = ROOM * B0 * sqrt(17)
print("b0 = %.5f" % B0)
print("j".ljust(34) + " | ".join(str(j) for j in JS))
row("slope at T = 17", lambda j: log(M[j, 17]) / b17, "%.2f")
for t in TS:
    row("attempts at T = %d" % t, lambda j: M[j, t] ** t, "%.1f")
for t in TS:
    row("MB a signer at T = %d" % t, lambda j: M[j, t] ** t * BYTES / 1e6, "%.3g")
row("log2 accepts, 2^64 signatures", lambda j: 64 + 16 * log2(M[j, 17]), "%.1f")
row("mass of the bands at T = 17", lambda j: sum(ndtr(float(v)) - ndtr(float(u)) for u, v in zip(ENDS[j, 17][::2], ENDS[j, 17][1::2])), "%.2f")
for t in TS:
    row("slope less largest root, T = %d" % t, lambda j: log(M[j, t]) / (ROOM * B0 * sqrt(t)) - max(hermeroots([0] * j + [1])), "%.3f")
print("plain cut at the worst shift: slope %.2f; attempts %s; %.0f MB" % (log(cut(b17)) / b17, ", ".join("%.0f" % cut(ROOM * B0 * sqrt(t)) ** t for t in TS), cut(b17) ** 17 * BYTES / 1e6))

entropy = sum(n * log(s * sqrt(2 * pi * e)) for n, s, _ in KEY)
print("entropy of the key part: %.0f nats" % entropy)
D = {(j, t): divergence(mp.mpf(M[j, t]), ENDS[j, t], ROOM * B0 * sqrt(t)) for j in JS for t in TS}
for t in TS:
    row("divergence, nats, T = %d" % t, lambda j: D[j, t], "%.2f")
    row("entropy over it, T = %d" % t, lambda j: round(entropy / D[j, t], -2), "%.0f")

check("the plain cut at the mean shift returns 75, 1,890 and 83,700", all(abs(cut(B0 * sqrt(t)) ** t / x - 1) < 0.005 for t, x in zip(TS, (75, 1890, 83700))))
check("the program on the grid returns each count within 0.01%", all(abs((GRID[k] / M[k]) ** k[1] - 1) < 1e-4 for k in M))
check("the polynomial on the ends meets M at T = 17", all(abs(dual(ENDS[j, 17], b17) / M[j, 17] - 1) < 1e-9 for j in JS))
check("control: with one end moved by 0.05 it gives less", all(dual([ENDS[j, 17][0] - 0.05] + ENDS[j, 17][1:], b17) < M[j, 17] * (1 - 1e-7) for j in (3, 7)))
raise SystemExit(bool(bad))
