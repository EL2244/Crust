"""Figures for proofs/lower-bounds/reject-gap.md, section 2: rows (g) and (h), the Renyi budget and keys with smaller caps.

Run: python3 reject-gap-priced.py
"""
import functools
import math
from mpmath import mp, quad
from _gap_bounds import cuts, psi_squared

mp.dps = 30
B0, GAMMA, D, W_MIN = 0.020277, 0.96465, 2816, 11 / 140      # b0 and Gamma are rounded down
SIZES = (3, 5, 7, 9, 13, 17)
phi = lambda x: math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
V = lambda k: (k + 1 / k) / phi(k)
L = lambda k: k + k / (k * k + 2)
closed = lambda k, c=2, c2=3: 1 + (c + c2 / k ** 2) / (k * phi(k))      # the closed bound on the squared norm of psi


def x_of(k, eps, budget, q, norm):
    return math.sqrt(eps) * (1 + math.sqrt(V(k))) + math.sqrt(budget / (4 * q)) * (1 + math.sqrt(norm(k)))


def bound(t, eps, budget, q, low=6.0, norm=psi_squared, stops=False):
    """ln(1/p) by Theorem 13 at the best cut-off from 'low' on. With budget 0 it is the theorem of the Gaussian file.
    With 'stops' it is Theorem 7 of reject-counts.md, for a cap that stops at Q passes."""
    pairs = ((k, x_of(k, eps, budget, q, norm if budget else lambda _: 0)) for k in cuts(low))
    kappa = lambda k: min(2, L(k) * math.sqrt(GAMMA * t) * B0)
    if stops:
        return max([0.0] + [-2 * t * math.log(math.exp(-kappa(k) / 2) + x) for k, x in pairs])
    return max([0.0] + [t * (kappa(k) + 2 * math.log1p(-x)) for k, x in pairs if x < 1])


def cut_for(level):
    """A cut-off K of at least 2.5 with L(K) >= level, by Newton's method from above on a convex cubic."""
    k = level
    for _ in range(4):
        k -= (k ** 3 - level * k * k + 3 * k - 2 * level) / (3 * k * k - 2 * level * k + 3)
    k = max(2.5, k + 1e-9)
    assert L(k) >= level
    return k


@functools.cache
def worst_party(level, eps, steps, cover):
    """The largest x_j, and the B_j near it, at kappa = level sqrt(Gamma T) b0. With 'cover' it holds for every B_j: on a step of
    the grid the range of kappa is read at the lower end and the budget at the upper end, and B' = 2^14 serves all above."""
    grid = [0.0] + [2 ** (i / steps) for i in range(-4 * steps, 14 * steps + 1)]
    ends = list(zip(grid, grid[1:] + [grid[-1] + D])) if cover else list(zip(grid, grid))
    return max((x_of(cut_for(level / (1 + a / 256) ** (W_MIN / 2)), eps, b, 2.0 ** 64, closed), a) for a, b in ends)


def gaussian_keys(t, eps, steps=256, cover=True):
    best = (0.0, 0.0)
    for level in (7.5 + i / 100 for i in range(101)):
        x, at = worst_party(level, eps, steps, cover)
        if x < 1:
            best = max(best, (t * (level * math.sqrt(GAMMA * t) * B0 + 2 * math.log1p(-x)), at))
    return best


def show(name, values):
    print(f"{name}:", " ".join(f"{math.exp(v):.6g}" for v in values), f"| slope at 17: {values[-1] / (17 ** 1.5 * B0):.3f}")


Q = 2.0 ** 64
print("closed bound on the squared norm of psi, K = 2.5 to 9.45:", all(psi_squared(k) <= closed(k) for k in cuts(2.5)),
      "| control, 1.9 in place of 2 + 3/K^2:", all(psi_squared(k) <= closed(k, 1.9, 0) for k in cuts(2.5)))
start = mp.mpf("2.5")
print("integral of exp(y^2/2) up to 2.5:", mp.nstr(quad(lambda y: mp.exp(y * y / 2), [0, start]), 5),
      "| (1/K + 2/K^3) exp(K^2/2) there:", mp.nstr((1 / start + 2 / start ** 3) * mp.exp(start ** 2 / 2), 5))
print("T =", *SIZES)
show("key-free, error 2^-64", [bound(t, 1 / Q, 0, Q) for t in SIZES])
show("row (g), any key", [bound(t, 1 / Q, D, Q) for t in SIZES])
show("   with error 0", [bound(t, 0, D, Q) for t in SIZES])
show("   control, V in place of the squared norm of psi", [bound(t, 1 / Q, D, Q, norm=V) for t in SIZES])
show("row (h), Gaussian keys, every B_j", [gaussian_keys(t, 1 / Q)[0] for t in SIZES])
print("   worst B_j near:", *(f"{gaussian_keys(t, 1 / Q)[1]:.3g}" for t in SIZES))
show("   with error 0", [gaussian_keys(t, 0.0)[0] for t in SIZES])
show("   at the points of the grid only, which bounds nothing between them", [gaussian_keys(t, 1 / Q, cover=False)[0] for t in SIZES])
show("   control, steps of a factor 2", [gaussian_keys(t, 1 / Q, steps=1)[0] for t in SIZES])
for bits in (64, 40, 30, 24):
    q = 2.0 ** bits
    show(f"Q = 2^{bits}, hints, any key, error 1/Q", [bound(t, 1 / q, D, q, 0.5) for t in SIZES])
    show(f"Q = 2^{bits}, Renyi budget of 192 ln 2 nats", [bound(t, 192 * math.log(2) / q, 0, q, 0.5) for t in SIZES])
    show(f"Q = 2^{bits}, both", [bound(t, 192 * math.log(2) / q, D, q, 0.5) for t in SIZES])
    stops = [bound(17, eps / q, budget, q, 0.5, stops=True) for eps, budget in ((1, D), (192 * math.log(2), 0), (192 * math.log(2), D))]
    print("   the three at T = 17, for a cap that stops at Q passes:", *(f"{math.exp(v):.6g}" for v in stops))
