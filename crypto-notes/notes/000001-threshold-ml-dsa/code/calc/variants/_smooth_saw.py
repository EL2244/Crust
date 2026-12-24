# python3 _smooth_saw.py: the saw of degree 64, by a linear program: the least sup error of saw(t) - t on [-H, -L0] (scaled by 2^22), with values
# in [-1.2, -0.1065] and slope at most 8 on a grid of the rest of the circle. Writes _smooth_saw.txt: the constant term, then the cosine and sine
# coefficients for j = 1..64, so that saw(t) = c0 + sum_j c_j cos(2 pi j t) + s_j sin(2 pi j t).
# Control: degree 24 with a gap of 0.35 gives a worse error. The error, range and slope are sampled and printed.
import numpy as np
from scipy.optimize import linprog
from math import exp, log2, pi
def fit(J, H, L0, os, slope, S, lo=1.2, n=1200):
    t = -(H + L0) / 2 + (H - L0) / 2 * np.cos(np.linspace(0, pi, 8 * J)); g = np.linspace(-L0, 1 - H, int(n * (1 - H + L0)) + 2)
    j = np.arange(1, J + 1)
    B = lambda x: np.hstack([np.ones((len(x), 1)), np.cos(2 * pi * np.outer(x, j)), np.sin(2 * pi * np.outer(x, j))])
    D = lambda x: np.hstack([np.zeros((len(x), 1)), -2 * pi * j * np.sin(2 * pi * np.outer(x, j)), 2 * pi * j * np.cos(2 * pi * np.outer(x, j))])
    Bt, Bg, Dg = B(t), B(g), D(g); m = 2 * J + 1; o = lambda k: np.ones((k, 1)); z = lambda k: np.zeros((k, 1))
    A = np.vstack([np.hstack([Bt * S, -o(len(t))]), np.hstack([-Bt * S, -o(len(t))]), np.hstack([Bg, z(len(g))]), np.hstack([-Bg, z(len(g))]), np.hstack([Dg, z(len(g))]), np.hstack([-Dg, z(len(g))])])
    b = np.concatenate([t * S, -t * S, np.full(len(g), -L0 + os), np.full(len(g), lo), np.full(2 * len(g), slope)])
    c = np.zeros(m + 1); c[-1] = 1
    r = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * m + [(0, None)], method="highs-ipm")
    return r.x[:m]
def check(w, J, L0, H):
    j = np.arange(1, J + 1); x = np.linspace(0, 1, 200001)
    C, S_ = np.cos(2 * pi * np.outer(x, j)), np.sin(2 * pi * np.outer(x, j)); v = w[0] + C @ w[1:J + 1] + S_ @ w[J + 1:]
    tt = np.linspace(-H, -L0, 200001); vt = w[0] + np.cos(2 * pi * np.outer(tt, j)) @ w[1:J + 1] + np.sin(2 * pi * np.outer(tt, j)) @ w[J + 1:]
    dv = -(S_ @ (2 * pi * j * w[1:J + 1])) + C @ (2 * pi * j * w[J + 1:])
    return -v.max(), -v.min(), log2(abs(vt - tt).max()), abs(dv).max()
lam = 1 / 5.5; Lp = 0.1065
for J, gap, osn in ((24, .35, .08), (64, .32, .04)):
    os_ = osn * lam; L0 = Lp + os_; H = 1 - gap + L0
    w = fit(J, H, L0, os_ * 0.995, 8, 2.0 ** 22); Lq, Hq, eps, sl = check(w, J, L0, H)
    print("degree %d: L0 %.4f H %.4f, values in [-%.4f, -%.4f], error on [-H, -L0] 2^%.2f, slope at most %.2f, pass rate of the arc %.4f" % (J, L0, H, Hq, Lq, eps, sl, exp(-L0 / lam) - exp(-H / lam)))
open("_smooth_saw.txt", "w").write("%.17g 0\n" % w[0] + "".join("%.17g %.17g\n" % (w[i], w[J + i]) for i in range(1, J + 1)))
