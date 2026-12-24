"""Figures for proofs/lower-bounds/reject-gap.md: row (e) against row (a) from T = 2 on, by a second quadrature, and the tail of h.

Run: python3 reject-gap-small.py
"""
import math
import numpy as np
from scipy import optimize, special

N, TAU, EPS = 256, 49, 2.0 ** -64
w = np.array([6.3 ** 2 / 124000 ** 2, 1.41 ** 2 / 24500 ** 2])
total = 5 * w[0] + 6 * w[1]
b0, w = math.sqrt(TAU * N * total), w / total
# h over its mean is w1 G5 + w2 G6 for gamma variables of orders 5 and 6, integrated by Gauss-Laguerre rules.
(x1, p1), (x2, p2) = special.roots_genlaguerre(70, 4), special.roots_genlaguerre(70, 5)
XS = (w[0] * x1[:, None] + w[1] * x2[None, :]).ravel()
LP = (np.log(p1 / 24)[:, None] + np.log(p2 / 120)[None, :]).ravel()
print(f"b0 {b0:.7f}; the rule's mass {np.exp(LP).sum():.6f} and mean {(np.exp(LP) * XS).sum():.6f}")


def J(x, par, k, b2):
    t = par * XS / k
    return special.logsumexp(LP - k * np.log1p(-t) - np.log1p(k * t) + x * (b2 / 128) * XS * k * (k + 1) * (1 - t) / (2 * (1 + k * t)))


def log_m(par, k, b2, points):
    """ln M for the flat form at every challenge that passes the filter."""
    square = 1 + 64 ** 2 / TAU ** 2
    grid = np.linspace(0, math.sqrt(128 * square), points)
    values, step = np.array([J(x, par, k, b2) for x in grid]), grid[1]
    r = optimize.linprog([1, 1, square + step * step / 4], A_ub=-np.c_[np.ones_like(grid), grid, grid * grid], b_ub=-values,
                         bounds=[(None, None), (None, None), (0, None)])
    return (128 * r.fun - math.log(EPS) - 2 - 2 * math.log(k)) / k


weights, squares = [11 / 140] * 5 + [17 / 168] * 6, [N * TAU * 6.3 ** 2 / 124000 ** 2] * 5 + [N * TAU * 1.41 ** 2 / 24500 ** 2] * 6
GAMMA = math.prod((1 - 2 * TAU * a / N) ** a for a in weights)
b7 = math.sqrt(math.prod((s / a) ** a for a, s in zip(weights, squares)))
print(f"Gamma {GAMMA:.7f}; b0 by condition 7 {b7:.7f}")


def key_free(t, scale=1.0):
    """ln(1/p) by the theorem of the Gaussian file at the best cut-off."""
    best = 0
    for k in np.arange(5, 9.5, 0.002):
        x = math.sqrt(EPS) * (1 + math.sqrt((k + 1 / k) * math.sqrt(2 * math.pi) * math.exp(k * k / 2)))
        if x < 1:
            best = max(best, t * (min(2, (k + k / (k * k + 2)) * math.sqrt(GAMMA * t) * b7 * scale) + 2 * math.log(1 - x)))
    return best


print("T | shaped piece: attempts, k, alpha, mean t | bound | bound with the piece's wider variance, and that factor | shaped under bound, %")
for t in (2, 3, 5, 7, 9, 13, 17):
    b2 = b0 * b0 * t
    _, k, par = min((log_m(par, k, b2, 120), k, par) for k in (round(x / math.sqrt(b2)) for x in (9.5, 9.75, 10, 10.25, 10.5))
                    for par in (0.28, 0.30, 0.32, 0.34, 0.36))
    v, mean_t = t * log_m(par, k, b2, 400), par / k
    wider = 1 + mean_t * max(w) / (1 - 3 * mean_t)
    print(f"{t} | {math.exp(v):.4f}, {k}, {math.sqrt(mean_t * TAU / b2):.2f}, {mean_t:.5f} | {math.exp(key_free(t)):.4f} | "
          f"{math.exp(key_free(t, wider ** -0.5)):.4f}, {wider:.5f} | {100 * (1 - math.exp(v - key_free(t))):.2f}", flush=True)

chernoff = lambda y: min(-s * y - 5 * math.log(1 - s * w[0]) - 6 * math.log(1 - s * w[1]) for s in np.linspace(0.01, 0.9999, 4000) / w[1])
print("log2 of the chance that some h passes 8 and 12 times its mean, at most:", *(round(7 + chernoff(y) / math.log(2), 2) for y in (8, 12)))
