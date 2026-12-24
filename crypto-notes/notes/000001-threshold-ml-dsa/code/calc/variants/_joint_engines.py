"""The dual bound of section 5 in proofs/lower-bounds/joint-engines.md, by sums on grids in long doubles."""
from math import log2

import numpy as np

LD = np.longdouble
STEP = LD("0.001")
assert np.finfo(LD).nmant >= 63


def kernel(g, x, ab):
    a, b = np.exp(-(g - x) ** 2 / (2 * ab)), np.exp(-(g + x) ** 2 / (2 * ab))
    c = 2 * np.sqrt(2 * LD("3.14159265358979323846264338") * ab)
    return (a + b) / c, (a * (g - (g - x) / ab) + b * (g - (g + x) / ab)) / c


def bounds(gam, tau, x, psi, top, spoil=False):
    """What one score, found at the end point x, shows of the mass at the ends for each X = 0, STEP, ... up to top: a bound, 0 if no distribution on [-X, X] reaches the level, and 1 from x + 0.3 on."""
    gam, level = LD(float(gam)), LD(2) ** LD(tau)
    al, best = gam / (1 + gam), np.ones(round(top / STEP) + 1)
    h, n = LD("0.3") * np.sqrt(1 - al), min(len(best), round((x + 0.3) / STEP))
    g = h * np.arange(len(psi), dtype=LD)
    if spoil:
        psi = psi * (1 + LD("0.001") * np.cos(g)) + 8 * np.sqrt(level) * g
    wg, t1, t2 = np.where(g == 0, h, 2 * h), [], []
    for xs in np.array_split(STEP * np.arange(n, dtype=LD), 10):
        k, a = kernel(g[None, :], (xs * np.sqrt(al))[:, None], 1 - al)
        t1.append(2 * (a @ (wg * psi)))
        t2.append(k @ (wg * psi * psi))
    t1, t2 = np.concatenate(t1), np.concatenate(t2)
    for sc in 0.25 * 1.03 ** np.arange(94):
        hh = LD(sc) * t1 - LD(sc) ** 2 * t2
        low = np.minimum.accumulate(hh)
        best[:n] = np.minimum(best[:n], np.where(low > level, 0, np.where(hh > low, (level - low) / np.where(hh > low, hh - low, 1), 1)).astype(float))
    return best


def covered(gam, tau, rows, spoil=False):
    """Each score bounds the mass at the ends for each X near its own and below. Gives the least X with a bound over zero, log2 of the largest bound up to the last stored X, and of the bound there."""
    best = np.min([bounds(gam, tau, x, psi, rows[-1][0], spoil) for x, psi in rows], axis=0)
    return float(STEP * np.argmax(best > 0)), log2(best.max()), log2(best[-1])
