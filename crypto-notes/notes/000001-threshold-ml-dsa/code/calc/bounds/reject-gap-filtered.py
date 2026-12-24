"""Figures for proofs/lower-bounds/reject-gap.md: row (e), and a check of the draw of a.

Run: python3 reject-gap-filtered.py
"""
import math
import numpy as np
from scipy import optimize
import _gap_shaped as S


def filtered(kind, par, k, b2, bound):
    """ln of the mean of m_k over keys, at every challenge that passes the filter with the given bound."""
    square = 1 + bound * bound / 49 ** 2                         # the mean of x^2 over the root pairs is at most this
    grid = np.linspace(0, math.sqrt(128 * square), 187)
    t, step = S.shape(kind, par, k), grid[1]
    values = np.array([S.J(x, t, k, b2) for x in grid])
    # J lies under its chords, and a chord lies under A + Bx + Cx^2 + C step^2 / 4 if its ends lie under A + Bx + Cx^2.
    r = optimize.linprog([1, 1, square + step * step / 4], A_ub=-np.c_[np.ones_like(grid), grid, grid * grid], b_ub=-values,
                         bounds=[(None, None), (None, None), (0, None)])
    return 128 * r.fun


print("share of 4,000 challenges that pass the filter:", ((S.spectra(4000, 9) ** 2).mean(1) <= 1 + 64 ** 2 / 49 ** 2).mean())
for kind, lengths, pars in (("plain", (6, 6.5, 7, 7.5, 8), (0,)), ("flat", (9.5, 10, 10.5), (0.28, 0.32, 0.36))):
    row = []
    for t in (3, 5, 7, 9, 13, 17):
        b2 = S.b0 ** 2 * t
        b = math.sqrt(b2)
        v = min(S.log_m(filtered(kind, par, k, b2, 64), k) for k in (round(x / b) for x in lengths) for par in pars)
        row.append(f"{math.exp(t * v):.5g} ({v / b:.3f})")
    print(f"{kind}, T = 3, 5, 7, 9, 13, 17:", " ".join(row), flush=True)

# The draw of a at T = 17, with each draw weighed by its chance to be kept.
rng, N = np.random.default_rng(2), 256


def negacyclic(p):
    return np.array([np.concatenate([-p[N - i:], p[:N - i]]) for i in range(N)]).T


u = np.vstack([np.rint(rng.normal(size=(5, N)) * 6.3), np.rint(rng.normal(size=(6, N)) * 1.41)])
widths = [124000 / 17 ** 0.5] * 5 + [24500 / 17 ** 0.5] * 6
H = sum(negacyclic(p).T @ negacyclic(p) / s ** 2 for p, s in zip(u, widths))
h, alpha2, h_max = np.linalg.eigvalsh(H), 4.19 ** 2, 2.6 * S.b0 ** 2 * 17 / 49
a = rng.normal(size=(100000, N)) / math.sqrt(1 / alpha2 - h_max)
form = ((a @ H) * a).sum(1)
keep = np.exp(-0.5 * (h_max * (a * a).sum(1) - form))
print(f"t: mean {alpha2 * h.mean():.5f}, largest {alpha2 * h.max():.5f}; h_max covers the key: {h.max() <= h_max}")
rate = keep.mean() * math.exp(0.5 * np.log1p(-alpha2 * h).sum())
print(f"rate of kept draws {rate:.4f}, predicted {(1 - alpha2 * h_max) ** 128:.4f}")
print(f"mean of a^T H a: kept draws {(form * keep).sum() / keep.sum():.5f}, predicted {(h / (1 / alpha2 - h)).sum():.5f}, all draws (control) {form.mean():.5f}")
