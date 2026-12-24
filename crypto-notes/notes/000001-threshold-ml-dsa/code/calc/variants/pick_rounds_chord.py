"""The line of a pick whose intervals take a chord in place of the weight (proofs/lower-bounds/pick-rounds.md, section 6).

Run: python3 pick_rounds_chord.py   (about two minutes)

The chord is the envelope of proofs/glaze-pooled-pick.md at degree 1: affine in xi, and over 1.016 exp(xi - v/2) plus 4.1 units between its ends, for all v within 42% of the mean.
Scores follow the two models of _pooled_exact.py, on the narrower key at 17 of 25 (v = 0.043, as in pooled_mirror_line.py). As in the prices of the pick, the excess of the sum of K intervals over R
and the mass of weights over their intervals may each lack 2^-74, and both ends are searched on a grid of 0.01 for the least R. A chord turns negative under its lower end, which counts as lack here and
breaks the floor that the proof of the pick asks of an envelope. A second case adds the low part and the factor of the exp masks of the mirrored pick. No second test inside an interval is priced.
Controls: the lack at 0.97 R must pass 2^-73, and a sum over the lengths of the intervals on a grid of their own must return R at K = 8.
"""
import numpy as np
from scipy.optimize import brentq
from _pooled_exact import OVER, VD, cells, excess, levers, line, power, pp

V, LO, HI = 0.043, -1.2, 3.0      # for the upper tail of the sum, scores under LO count as LO


def binned(value, m, lo, h, n):
    j = np.clip((value - lo) / h, 0, n - 1.001)
    a = np.floor(j).astype(int)
    return np.bincount(a.ravel(), (m * (1 + a - j)).ravel(), n) + np.bincount(a.ravel() + 1, (m * (j - a)).ravel(), n)


def models(vd):
    """For each model: xi, the weight, and a generator of (chance, masses)."""
    x, both = cells(V, False)
    k, dx = np.arange(len(x)), x[1] - x[0]
    blur = np.exp(-((k[:, None] - k[None]) * dx)**2 / (2 * vd)) / np.exp(-(np.arange(-len(x), len(x)) * dx)**2 / (2 * vd)).sum() if vd else np.eye(len(x))
    return [(x[None] + 0 * w[:, None], np.exp(x[None] - w[:, None] / 2 - vd / 2), lambda draw=draw: ((np.exp(l), m @ blur) for l, m in draw())) for w, draw in both]


def price(K, step, vd, over, units, true):
    """over: the factor of the envelope; units: its margin as a share of R; true: the factor on the weight that an interval must hold."""
    n, laws = int((HI - LO) / step) + 2, []
    for xi, W, draw in models(vd):
        one, total = 0, 0
        for p, m in draw():
            one, total = one + p * m, total + p * power(binned(xi, m, LO, step, n), 0, K, K * n)[0]
        y = K * LO + np.arange(len(total)) * step
        laws.append((xi, true * W, one, y, np.log(np.maximum(excess(y, total), 1e-300))))
    top = lambda t: over * np.exp(t - (1 - pp.SPREAD) * V / 2 - vd / 2)
    chord = lambda a, b: (top(a) - a * (top(b) - top(a)) / (b - a), (top(b) - top(a)) / (b - a))
    high = lambda c, s, R: max(s * np.exp(np.interp((R - K * (c + units * R)) / s, y, e)) / R for *_, y, e in laws)
    under = lambda c, s, R: max(K * (one * np.maximum(W - c - units * R - s * xi, 0)).sum() / R for xi, W, one, *_ in laws)
    found = []
    for a in np.arange(-2.4, -1.7, 0.01):
        for b in np.arange(1.8, 2.3, 0.01):
            R = brentq(lambda R: np.log2(high(*chord(a, b), R)) + 74, 2.5 * K, 0.95 * K * top(b))
            found += [(R, a, b)] if under(*chord(a, b), R) < 2.0**-74 else []
    R, a, b = min(found)
    (c, s), t = chord(a, b), np.linspace(a, b, 999)
    assert -2.39 < a < -1.72 and 1.81 < b < 2.28 and (c + s * t >= top(t) - 1e-12).all()
    mean, weight = min((one * (c + units * R + s * xi)).sum() for xi, W, one, *_ in laws), min((one * W).sum() / true for xi, W, one, *_ in laws)
    return R, a, b, top(b), mean, weight, [np.log2(high(c, s, x) + under(c, s, x)) for x in (R, 0.97 * R)], lambda xi: np.maximum(c + units * R + s * xi, 0)


def recount(K, vd, P, G, n=1500):
    out = []
    for xi, _, draw in models(vd):
        total = sum(p * power(binned(P(xi), m, 0, G / n, n), 0, K, n)[0] for p, m in draw())
        y = np.arange(n) * G / n
        out.append(y[np.flatnonzero(excess(y, total) / np.maximum(y, 1e-9) < 2.0**-74)[0]])
    return max(out)


ok = True
print("K, case | ends; weight at the upper end | mean interval over the mean weight | R; the line on exact weights; ratio | shares of the line: above the sum, pass, fail inside an interval | log2 of the lack at R; control, at 0.97 R")
for K, rank, step in ((8, 4, 0.01), (16, 4, 0.015), (32, 2, 0.02)):
    exact = max(line(V, K, rank))
    for name, vd, *rest in (("no low part", 0, pp.OVER, 4.1 / pp.UNITS, 1), ("exp masks", VD, OVER, 0, OVER)):
        R, a, b, cap, mean, weight, lack, P = price(K, step, vd, *rest)
        print(f"{K}, {name} | {a:.2f}, {b:.2f}; {cap:.1f} | {mean / weight:.1f} | {R:.0f}; {exact:.1f}; {R / exact:.1f} | {1 - K * mean / R:.2f}, {K * weight / R:.2f}, {K * (mean - weight) / R:.2f} | {lack[0]:.1f}; {lack[1]:.1f}", flush=True)
        ok = ok and lack[0] < -73 < lack[1]
        if K == 8:
            again = recount(K, vd, P, 1.5 * R)
            print(f"   a sum over the lengths of the intervals gives R = {again:.1f} for {R:.1f}", flush=True)
            ok = ok and abs(again / R - 1) < 0.005
print("ok   both controls hold" if ok else "FAIL a control")
raise SystemExit(0 if ok else 1)
