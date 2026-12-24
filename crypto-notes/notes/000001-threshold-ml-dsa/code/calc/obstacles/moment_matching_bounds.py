"""The whole masked-sum bound for the table of proofs/moment-matching.md, and smaller numbers of that file.

Run: python3 moment_matching_bounds.py

Inputs: the table W of moment_matching.py (read from that file), B = 0.0175, alpha = 128, epsilon = 2^-110, eps_theta
= 2^-57 and varpi^2 = 0.045. All in double precision. For h = 2 to 11 the script prints the main term L of Theorem 1
and its undamped part r = h, and for h = 4 to 11 the bound (3). It takes the least admissible envelopes: Dbar_r is the
running maximum over |x| of |E delta(x + sqrt(1 - r/h) zeta)|, and Rbar that of R, on a grid of step 0.005. The lower
value holds for every choice of cut points, since a point y past y_0 lies in a piece whose term is at least 4h
Phibar(y) g(y). The upper value is that of the best evenly spaced cut points tried, with the tail cut at y = 45, past
which the terms are below 2^-1000. The grids move both values by about 0.01 bit. Then it prints the chi-square
distance of one answer at the bound (1) on the shift, what the bound on pair masks gives for masks of seven bytes modulo q on 3840
coordinates (and the true value for one pair), and the lower bound on the slope that the first part of Proposition 5 gives at this B with the best
polynomial of degree below j. Last come b_0 and the attempts that the step joining Propositions 5 and 6 asks for.
"""
import re
from math import comb, exp, expm1, factorial, floor, log, log1p, log2, pi, sqrt

import numpy as np
from numpy.polynomial import hermite_e as herme
from numpy.polynomial.legendre import leggauss
from scipy.special import log_ndtr, ndtr

tab = re.search(r'TABLE = """(.*?)"""', open("moment_matching.py").read(), re.S).group(1)
W = np.array([1.0] * 60 + [int(w, 16) / 2.0**64 for line in tab.split("\n") if line.strip() for w in line.split()[1:]])
assert len(W) == 202
B, alpha, eps, eps_theta, varpi2 = 0.0175, 128.0, 2.0**-110, 2.0**-57, 0.045
e = np.array([-np.inf] + [-10 + k / 10 for k in range(201)] + [np.inf])   # cell k of the score is [e[k], e[k+1])


def dPhi(a, b):
    """Phi(b) - Phi(a), without cancellation in the upper tail."""
    return np.where(a > 0, ndtr(-a) - ndtr(-b), ndtr(b) - ndtr(a))


p = float(np.sum(W * dPhi(e[:-1], e[1:])))
c = W * exp(-B * B / 2) / p          # R(u) = c_k e^(Bu) on cell k shifted by B


def smoothed(x, s):
    """E delta(x + s zeta), cell by cell in closed form."""
    if s == 0:
        return c[np.clip(np.searchsorted(e, x - B, side="right") - 1, 0, 201)] * np.exp(B * x) - 1
    out = []
    for i in range(0, len(x), 3000):
        u = x[i:i + 3000, None]
        out.append(np.exp(B * u + B * B * s * s / 2) * dPhi((e[:-1] + B - u) / s - B * s, (e[1:] + B - u) / s - B * s) @ c - 1)
    return np.concatenate(out)


# Hermite coefficients to order 60 by Gauss-Legendre quadrature on each cell, and the chi-square distance in closed form.
gx, gw = leggauss(40)
J = 60
Rh = np.zeros(J + 1)
for k in range(202):
    cuts = np.linspace(max(e[k], -40.0), min(e[k + 1], 40.0), 2 if 0 < k < 201 else 201)
    for a1, b1 in zip(cuts[:-1], cuts[1:]):
        t = (a1 + b1) / 2 + (b1 - a1) / 2 * gx
        wt = (b1 - a1) / 2 * gw * np.exp(-t * t / 2) / sqrt(2 * pi)
        He = [np.ones_like(t), t + B]
        for j in range(1, J):
            He.append((t + B) * He[j] - j * He[j - 1])
        Rh += W[k] * np.array([He[j] @ wt / sqrt(factorial(j)) for j in range(J + 1)]) / p
chi2 = exp(B * B) * float(np.sum(W**2 * dPhi(e[:-1] - B, e[1:] - B))) / p**2 - 1
rest = chi2 - float(np.sum(Rh[1:] ** 2))   # the squared coefficients above order 60

# The rounding envelope: R+ - R- lives in windows of half-width eps_theta round the 201 edges.
jump = np.abs(np.diff(W)) * np.exp(B * (e[1:-1] + B) - B * B / 2) / p
D0 = 2 * eps_theta * float(np.sum(np.abs(np.diff(W)) * np.exp(-e[1:-1] ** 2 / 2))) / sqrt(2 * pi) / p
print("table: D_0/eps_theta = %.3f" % (D0 / eps_theta))

X = np.arange(0, 60.0001, 0.005)
z = np.arange(0, 12, 0.002)
wz = 2 * np.exp(-z * z / 2) / sqrt(2 * pi) * 0.002
wz[0] /= 2
Y = np.arange(0, 45.0001, 0.02)
Rbar = np.maximum.accumulate(np.maximum(smoothed(X, 0), smoothed(-X, 0))) + 1


def Psi(d):
    """Psi(1 + d)."""
    small = np.abs(alpha * d) < 1e-3
    with np.errstate(divide="ignore"):
        val = np.expm1(alpha * np.log1p(d)) - alpha * d
    return np.where(small, alpha * (alpha - 1) / 2 * d**2, val)


def main_term(h):
    N = [sqrt(float(np.sum((r / h) ** np.arange(1, J + 1) * Rh[1:] ** 2)) + (r / h) ** (J + 1) * rest) for r in range(h + 1)]
    return N, sum(comb(h, r) * N[r] ** r for r in range(1, h + 1))


def whole(h):
    """Lower and upper values of (3), its leading term, and the first cut point. e_1 is 1 in double precision."""
    N, L = main_term(h)
    d = [2 * eps_theta * float(np.sum(jump)) / sqrt(2 * pi * (1 - r / h)) for r in range(h)]   # the supremum of T_rho(R+ - R-)
    d.append(sqrt(2 * eps_theta * float(np.sum(jump**2)) / sqrt(2 * pi)))
    LD = 2 * sum(comb(h, r) * comb(r, k) * N[r] ** (r - k) * d[r] ** k for r in range(1, h + 1) for k in range(1, r + 1))
    l1m = expm1(h * (log1p(2 * eps / (1 - eps)) - log1p(-D0)))   # l_1 - 1
    assert L + LD / 2 <= 1 and D0 <= 0.4
    Lp = sqrt(L * L + 6.1 * eps) + LD + 2 * l1m
    T1 = np.zeros_like(Y)
    for r in range(1, h + 1):
        s = sqrt(1 - r / h)
        Dbar = np.maximum.accumulate(np.maximum(np.abs(smoothed(X, s)), np.abs(smoothed(-X, s)))) + 1e-15
        T1 += comb(h, r) * np.array([np.interp(y / sqrt(h) + sqrt(r / h) * z, X, Dbar) ** r @ wz for y in Y])
    T2 = np.array([np.interp(y / sqrt(h) + z, X, Rbar) ** h @ wz for y in Y]) - 1
    Dp = np.minimum(T1, T2) * (1 + l1m) + l1m
    g = np.maximum(Psi(Dp), Psi(-np.minimum(1, T1 + l1m)))
    lead = alpha**2 / 2 * np.exp(alpha * Dp) * Lp**2
    tail = 4 * h * np.exp(log_ndtr(-Y))
    low = float(np.min(lead + np.maximum.accumulate((tail * g)[::-1])[::-1]))
    up, i = min((lead[i] + float(tail[i:-step:step] @ g[i + step::step]), i) for i in range(200, 700, 2) for step in (5, 10, 25))
    return low, up, alpha**2 / 2 * Lp**2, Y[i]


for h in range(2, 12):
    N, L = main_term(h)
    line = "h = %d: log2 L^2 = %.1f, of the term r = h alone %.1f" % (h, log2(L * L), 2 * h * log2(N[h]))
    if h >= 4:
        low, up, lead, y0 = whole(h)
        line += "; log2 of (3) from %.1f to %.1f (y_0 = %.1f), leading term %.1f" % (log2(low), log2(up), y0, log2(lead))
    print(line)

xs = np.arange(-12, 12.0001, 0.001)
alone = float(smoothed(sqrt(1 - varpi2) * xs, sqrt(varpi2)) ** 2 @ np.exp(-xs * xs / 2)) * 0.001 / sqrt(2 * pi)
print("one answer alone: log2 chi^2 = %.1f at b = B, %.1f at the bound (1)" % (log2(chi2), log2(alone)))

q, coords = 8380417, 3840
eo = pow(2, 56, q) / 2.0**56
print("masks: 2^56 mod q = %d, log2 eps_o = %.1f" % (pow(2, 56, q), log2(eo)))
for h in (2, 3):
    top, x2 = (expm1(coords * log1p(x ** (h - 1))) for x in (q * eo, q * eo * eo))
    print("masks, h = %d: log2 of the bound on E L^128 - 1 = %.1f" % (h, log2(alpha**2 / 2 * exp(alpha * top) * x2)))
rest = pow(2, 56, q)   # at h = 2 the ratio takes two values, 1 + (q - rest) / 2^56 on rest residues and 1 - rest / 2^56 on the others
print("masks, h = 2: log2 of E L^128 - 1, to second order = %.1f" % log2(coords * comb(128, 2) * rest * (q - rest) / 2.0**112))

# ln M is at least -ln of the least eigenvalue of the matrix E h_a(Z + B) h_b(Z + B), a, b < j.
nodes, weights = herme.hermegauss(80)
for m in (20, 18, 16, 14, 12):
    j = m // 2 + 1
    Hm = np.array([herme.hermeval(nodes + B, [0] * a + [1]) / sqrt(factorial(a)) for a in range(j)])
    least = np.linalg.eigvalsh((Hm * weights / sqrt(2 * pi)) @ Hm.T).min()
    print("m = %d: x_j = %.3f, slope at least %.3f" % (m, max(herme.hermeroots([0] * j + [1])), (-log(least) - B * B / 2) / B))

# The joining step: T ln M is at least about x_j b_0 T sqrt(Upsilon) at T = 2f + 1. b_0 is that of the row with f = 10:
# T V = 5.0e8, a challenge of weight 60, and a missed part of variances 2.56 and 0.28 in the two blocks.
b0 = sqrt(60 * (1792 * 2.56 / 32 + 2048 * 0.28) / 5.0e8)
print("b_0 = %.4f" % b0)
for f, m in ((10, 14), (16, 12), (33, 10)):
    T, j = 2 * f + 1, m // 2 + 1
    ups = (1 + sqrt((T - 1) * f / (T - f))) ** 2 / T
    print("f = %d, m = %d: attempts at least %.1f" % (f, m, floor(10 * exp(max(herme.hermeroots([0] * j + [1])) * b0 * T * sqrt(ups))) / 10))
