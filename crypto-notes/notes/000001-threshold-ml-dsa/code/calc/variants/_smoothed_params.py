"""The smoothed rounding: prices, the fit of hints and of z, the counted budget, and the dual sum of one row of A."""
import importlib
import sys
from functools import lru_cache
from math import erfc, exp, lgamma, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import erf

sys.path[:0] = [str(Path(__file__).resolve().parents[1] / x) for x in ("short-keys", "margins")]
lwe, theta = importlib.import_module("_coresvp").lwe, importlib.import_module("_theta")
dual_sum, log_theta = theta.dual_sum, theta.log_theta
q, G, STAT = 8380417, 523776.0, 160
rng = np.random.default_rng(7)
k9 = lambda a1, a2: exp(sum(n * log(1 + 2 * exp(-2 * pi**2 * a * a / 81)) for a, n in ((a1, 1280), (a2, 1536))))
bits = lru_cache(None)(lambda a1, a2: min(x["bits"] for x in lwe(1280, log2(q), [(a1, 1280), (a2, 1536)], "classical").values()))

# hints: given c t0, a coefficient needs a hint with chance E|c t0 + noise| / G; the count is a sum of such coins
def _ct0(n=60):
    out = []
    for _ in range(n):
        t0 = rng.integers(-4095, 4097, (6, 256)); c = np.zeros(256); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        w = np.exp(1j * np.pi * np.arange(256) / 256)
        out.append(np.real(np.fft.ifft(np.fft.fft(t0 * w) * np.fft.fft(c * w)) / w).ravel())
    return np.array(out)
CT0 = _ct0()
@lru_cache(None)
def fit(s):
    m = CT0; p = (s * sqrt(2 / pi) * np.exp(-m * m / (2 * s * s)) + m * erf(m / (s * sqrt(2)))) / G
    th = 2 * np.pi * np.arange(256) / 256
    cf = np.exp(np.stack([np.log(1 - p + p * np.exp(1j * a)).sum(1) for a in th], 1))
    return float(np.real(np.fft.fft(cf, axis=1))[:, :56].sum(1).mean() / 256)
norm_ok = lambda s, room=524092: (1 - erfc(room / (s * sqrt(2)))) ** 1280

@lru_cache(None)
def counted(L, stat=STAT):
    """The budget that L attempts pass at no root, but for a chance of 2^-stat."""
    f = lambda th: (log(128) + stat * log(2) - L * log(1 - 49 * th)) / th
    return minimize_scalar(f, bounds=(1e-9, 0.02), method="bounded", options={"xatol": 1e-12}).fun

def row_theta(s, test=True):
    """log2 of the mean over A of the dual sum of one row, on matrices with no slot in which a whole row vanishes."""
    t = []
    for k in range(1, 257):
        g, tail = log_theta(k, s); t.append(lgamma(257) - lgamma(k + 1) - lgamma(257 - k) - 4 * k * log(q) + (min(5 * g, log(5) + tail + 4 * g) if test else 5 * g))
    m = max(t); return (m + log(sum(exp(x - m) for x in t))) / log(2)
