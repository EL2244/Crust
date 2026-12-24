"""The damping of a term whose signs a public matrix with orthonormal rows mixes, by the fixed point for such frames."""
import math

import numpy as np

LN2 = math.log(2)
XS, WS = np.polynomial.hermite_e.hermegauss(80)
WS = WS / WS.sum()
mmse = lambda g: 1 - WS @ np.tanh(g + math.sqrt(g) * XS)


def mixed(n, th, k, start=1.0):
    """gamma_2, and the bits that the view carries per sign, for k signs under orthonormal rows on groups of n places with shares th, at the fixed point that start leads to."""
    n, th, g2 = np.asarray(n, float), np.asarray(th, float), start
    for _ in range(2000):
        g1 = max(k / ((n / (th + g2)).sum() + (k - n.sum()) / g2) - g2, 1e-12)
        new = 1 / max(mmse(g1), 1e-300) - g1
        if new > 1e6:
            return 1e6, 1.0
        if abs(new - g2) < 1e-9:
            break
        g2 = (g2 + new) / 2
    m, one = mmse(g1), g1 - WS @ (np.logaddexp(g1 + math.sqrt(g1) * XS, -g1 - math.sqrt(g1) * XS) - LN2)
    return g2, (k * (one - g1 * m / 2) + ((n * np.log(th + g2)).sum() + (k - n.sum()) * math.log(g2)) / 2 + k * (math.log(m) + 1 - g2 * m) / 2) / (k * LN2)
