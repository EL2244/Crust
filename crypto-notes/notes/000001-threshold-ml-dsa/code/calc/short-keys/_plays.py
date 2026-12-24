"""Sessions with honest signers and with T - 1 signers who stay just inside the response test. Rates are in percent."""
import math

import numpy as np
from scipy.stats import norm

from _ring import ROOTS, challenges, coefficients, fails, values
from _rows import Q, width

PLAYS = [("gauss", 0, True), ("flat", 0, True), ("t0", 15, True), ("t0", 24, True), ("t0", 48, True), ("t0", 1, False)]


def noise(rng, k, row, scale=1.0):
    """The second nonces of k honest signers with their rounding errors, for 100 sessions."""
    step = Q / 2 ** row["b"]
    x = rng.normal(0, scale * width(row["y2"]) * math.sqrt(k), (100, row["set"].k, 256))
    if k > 8:
        return x + rng.normal(0, step * math.sqrt(k / 12), x.shape)
    return x + sum(rng.uniform(-step / 2, step / 2, x.shape) for _ in range(k))


def honest(rng, low, row, signers, makers, scale=1.0):
    bad, p = 0, row["set"]
    for i in range(0, len(low), 100):  # a new key for each 100 sessions
        key = rng.normal(0, width(row["s2"]) * math.sqrt(makers), (p.k, 256)) - rng.integers(-4095, 4097, (p.k, 256))
        gap = coefficients(values(challenges(rng, 100, p.tau))[:, None] * values(key)[None]) + noise(rng, signers, row, scale)
        bad += fails(low[i : i + 100], gap, p).sum()
    return 100 * bad / len(low)


def shape(rng, kind, m, t0):
    if kind == "gauss":
        return rng.normal(0, 1, t0.shape)
    if kind == "flat":
        return rng.choice([-1.0, 1.0], t0.shape)
    v = values(t0)  # equal energy on the m strongest roots of t0, in its direction
    power, w = (np.abs(v) ** 2).sum(0), np.zeros_like(v)
    for j in np.argsort(-power[:128])[:m]:
        w[:, j] = v[:, j] / np.sqrt(power[j])
        w[:, 255 - j] = np.conj(w[:, j])
    return coefficients(w)


def largest(rng, form, row, spectral):
    """The longest multiple of form, moved to the grid of the commitment, that passes the test."""
    step = Q / 2 ** row["b"]
    off, unit = rng.uniform(0, step, form.shape), form / np.sqrt((form**2).sum())
    lo, hi = 0, row["e_norm"] * 1.01
    for _ in range(18):
        x = np.round(((lo + hi) / 2 * unit - off) / step) * step + off
        ok = np.abs(x).max() <= row["e_sup"] and (x**2).sum() <= row["e_norm"] ** 2
        ok = ok and (not spectral or (np.abs(values(x)) ** 2).sum(0).max() <= row["e_root"] * 128 * row["v0"])
        lo, hi = ((lo + hi) / 2, hi) if ok else (lo, (lo + hi) / 2)
    return np.round((lo * unit - off) / step) * step + off


def cheated(rng, low, row, play, rotate=True):
    (kind, m, spectral), t, bad, p = play, row["t"], 0, row["set"]
    for i in range(0, len(low), 100):
        t0 = rng.integers(-4095, 4097, (p.k, 256)).astype(float)
        forms = [values(largest(rng, shape(rng, kind, m, t0), row, spectral)) for _ in range(min(t - 1, 8))]
        spins = rng.integers(0, 512, (100, t - 1)) * rotate
        total = sum((ROOTS[None] ** spins[:, j : j + 1])[:, None] * forms[j % len(forms)][None] for j in range(t - 1))
        key = values(rng.normal(0, width(row["s2"]), (p.k, 256)) - t0)
        gap = coefficients(values(challenges(rng, 100, p.tau))[:, None] * key[None] + total) + noise(rng, 1, row)
        bad += fails(low[i : i + 100], gap, p).sum()
    return 100 * bad / len(low)


def spikes(row):
    """Union bound on the chance that z leaves its range when T - 1 signers put all allowed energy into spikes of the best height."""
    p0 = row["set"]
    spread, best = math.sqrt(width(row["y1"]) ** 2 + p0.tau * width(row["s1"]) ** 2), 0
    for h in np.linspace(0.3, 1, 15) * row["z_sup"]:
        p, law = min(256, int(row["z_poly"] ** 2 // h**2)) / 512, np.array([1.0])
        for _ in range(row["t"] - 1):
            law = np.convolve(law, [p, 1 - 2 * p, p])
        best = max(best, 512 * p0.l * (law * norm.sf((p0.z_max - (np.arange(len(law)) - row["t"] + 1) * h) / spread)).sum())
    return 100 * best
