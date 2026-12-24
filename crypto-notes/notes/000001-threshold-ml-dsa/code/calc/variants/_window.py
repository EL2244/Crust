"""The capped window on an ideal rounding: margins by the tilt, attempts, and the life of a key.

Run: python3 _window.py   (prints the rows of rung 3 that _window_rows.json stores)
"""
import importlib
import json
import sys
from functools import lru_cache
from math import cosh, erfc, exp, lgamma, log, log1p, log2, pi, sqrt
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "margins"))
lwe = importlib.import_module("_coresvp").lwe
q, TAU = 8380417, 49
LC = lgamma(257) - lgamma(50) - lgamma(208)          # ln C(256, 49)
lse = lambda xs: max(xs) + log(sum(exp(x - max(xs)) for x in xs))
lch = lambda n, k: lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)

@lru_cache(None)
def log_moment(n, th):
    """ln of a bound on E exp(th |v_1 + ... + v_n|^2 / 2) for independent signed challenges."""
    if n == 1: return TAU * th / 2
    if n == 2: return TAU * th + lse([lch(49, k) + lch(207, 49 - k) - LC + k * log(cosh(th)) for k in range(50)])
    ec = [lse([lch(k, i) - k * log(2) + th * ((k - 2 * i) ** 2 - k) / 2 for i in range(k + 1)]) for k in range(n + 1)]
    f = lambda p: 256 * lse([lch(n, k) + k * log(p) + (n - k) * log1p(-p) + ec[k] for k in range(n + 1)]) - n * UP[p]
    return n * TAU * th / 2 + min(f(p) for p in UP)

UP = {p: lse([lch(256, k) + k * log(p) + (256 - k) * log1p(-p) for k in range(49, 257)]) for p in [x / 256 for x in range(36, 54, 2)]}
gap = lambda lam, m: log(1.002 * 16 / q) - lam * (m + 1) - log1p(-exp(-lam))   # ln of the sum over gaps D > m of (16/q) exp(-lam D)

def check_level(a, lam, fail):
    """chi: a polynomial of 256 draws has all |s| <= 5a and a mean of cosh(lam s) under chi, but for a chance of fail (values rounded up on a grid)."""
    R, G = int(5 * a), 64
    x = np.arange(-8 * R, 8 * R + 1); w = np.exp(-x * x / (2 * a * a)); w /= w.sum()
    keep = abs(x) <= R
    v = np.ceil((np.cosh(lam * x[keep]) - 1) * G).astype(int)
    size = 1 << 17
    one = np.zeros(size); np.add.at(one, v, w[keep])
    cdf = np.cumsum(np.fft.irfft(np.fft.rfft(one) ** 256, size))
    return 1 + int(np.argmax(cdf >= 1 - fail)) / (256 * G)

def tilt(a, m, lq_att, bits, fail=0.03, many=None):
    """Returns (ln K, K0, lam_c, chi, D1) for 2^lq_att attempts and an added error under 2^-bits, or None."""
    LQ, s2 = lq_att * log(2), 49 * a * a
    best = None
    for lam_c in [min(m / s2 * x, 1.2 / a) for x in (0.8, 0.9, 1.0, 1.1)]:
        chi = check_level(a, lam_c, fail)
        one = log(512) + gap(lam_c, m) + TAU * log(chi)                    # one attempt, one polynomial, any key that passes
        K0 = next((k for k in range(1, 60) if log(6) + (k + 1) * (LQ + one) - lgamma(k + 2) < -((many or bits) + 2) * log(2)), None)
        if K0 is None: continue
        D1 = next(d for d in range(m, 5000) if LQ + log(3072) + gap(lam_c, d) + TAU * log(chi) < -(bits + 2) * log(2))
        xi = 3071 * log1p(1.002 * 16 * (D1 - m) / q)
        terms = [0.0]
        for n in range(1, K0 + 1):
            terms.append(min(n * (LQ + log(512) + gap(l, m) + xi) - lgamma(n + 1) + log_moment(n, a * a * l * l)
                             for l in [m / s2 * x / 20 for x in range(4, 23)]))
        lk = 6 * lse(terms) - 6 * log1p(-fail)
        if best is None or lk < best[0]: best = (lk, K0, lam_c, chi, D1)
    return best

def crowd(a, m, lq_att, bits=128):
    """The least r such that more than r false lifts in one attempt have chance under 2^-(bits+2) in all."""
    f = lambda r: lq_att * log(2) + 0.2 + lch(3072, r) + r * min(gap(l, m) + a * a * l * l * 320 for l in [m / (640 * a * a) * x / 10 for x in range(8, 30)])
    return next(r for r in range(1, 99) if f(r + 1) < -(bits + 2) * log(2))

def margin(a, lq_att, bits=128, cap=log(1.5), many=None, top=56):
    """The least margin, between 28 and top widths, at which ln K stays under cap, with the values of tilt there."""
    lo, hi = int(28 * a), int(top * a)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        r = tilt(a, mid, lq_att, bits, many=many)
        lo, hi = (lo, mid) if r and r[0] <= cap else (mid, hi)
    return hi, tilt(a, hi, lq_att, bits, many=many)

ripple = lambda s, step: 2 * sum(exp(-2 * pi ** 2 * s * s * p * p / step ** 2) for p in range(1, 9))
price = lambda a1, a2: min(v["bits"] for v in lwe(1280, log2(q), [(a1, 1280), (a2, 1536)], "classical").values())
window = lambda m, ero: (1 - (32 * m + ero) / q) ** 1536
norm_ok = lambda s: (1 - erfc(524092 / s / sqrt(2))) ** 1280

SIG, SS, R2 = 120000.0, 64.0, log(2 * 2 * 2816 / 0.2) / (2 * pi ** 2)      # widths of y and s1; r^2 of the split
widen = lambda a0: sqrt(a0 * a0 + 1 / (1 / R2 - 1 / (a0 * a0)))
full_life = lambda a1, sig=SIG, ss=SS: sig * sig * (1 / a1 ** 2 - 1 / ss ** 2) / 49

def partner(a2, bits):
    """The least width of the first part that keeps the price at bits."""
    lo, hi = 0.8, 12.0
    for _ in range(13):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if price(mid, a2) >= bits else (mid, hi)
    return hi

if __name__ == "__main__":
    level = price(sqrt(20 / 3), sqrt(20 / 3)) + 1
    for a20 in (1.7, 2.0, 2.3, 2.6, 3.0, 3.5, 4.0, 5.0):
        a10 = partner(a20, level); a1, a2 = widen(a10), widen(a20)
        print(json.dumps({"a10": round(a10, 3), "a20": a20, "a1": round(a1, 3), "a2": round(a2, 3), "full_life": round(full_life(a1)), "m": {lq: margin(a2, lq)[0] for lq in range(19, 28)}}), flush=True)
