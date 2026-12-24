"""Rows that meet all conditions of proofs/ogive.md, section 5, but the second (the cap on the loss, and under a joint test the least order), and what their releases show.

Run: python3 ogive_low_rows.py   (about four minutes)
A model with no messages: nonces are real-valued, at full length, and the cheater sums conj(c) z over the releases of the hidden group. 3 of 5 on stock pieces.
"""
from itertools import combinations
from math import exp, log, log2, sqrt

import numpy as np
from scipy.stats import norm

import _committees as cm
from _few import key_check, least_level, mean_cost

B, V, n, failed = 0.0877, 1296e5, 256, []
cm.STEP = log(2) / 16


def check(name, holds):
    print(("ok    " if holds else "FAILS ") + name, flush=True)
    failed.extend([name] * (not holds))


nom, tilts = key_check(np.array([[3 if u == i else (0 if u in s else 1) for u in range(5)] for s in combinations(range(5), 3) for i in s]), None, 150)
b0 = sqrt(2 * nom / (576 * V))
local = lambda m, count=2.0**68: min(count * max(h * exp(m * (1 - h)) for h in (1, 2, 3)) * mean_cost(b0, o, nu, m, V) for nu, o in tilts) / 4096


def joint(level, order):
    """The loss with no pad at 2^70 attempts: Rime's mean over challenges, with the weight of three scores in place of G, up to the length B. It takes true lengths at all known counts."""
    out = []
    for nu, o in tilts:
        r = sqrt(2 * 2048 / 112896)
        top = min(o / nu + r * (4 - o / nu) + (1 - r) * 0.01 / nu, B * B / b0**2)
        out.append(8 * exp(o + 0.01) * max(cm.clip(b0 * sqrt(x), level, 3, order) * exp(-nu * (x - top / 160)) for x in top * np.arange(40, 161) / 160))
    return min(out)


def others(kind, x, order):
    """The conditions that read the level or M: range, q(c) and h_k at the order of the row under a joint test, and those of Rime's Lemma 10 at a shift of 0.11 under local tests."""
    if kind == "local":
        s, m = 0.11 / sqrt(1 - 1183**2 / V), 0.11**2 / 2 - x
        return x > 0 and m * norm.cdf(m / s) + s * norm.pdf(m / s) <= 0.5 and exp(x + 0.11**2) <= 6
    (lo, hi), ((k, mass), delta, _) = cm.ranges(B, x, 3)[:2], cm.lack(B, x, 3)
    peak = k[np.logaddexp.accumulate(mass[::-1])[::-1] > -200 * log(2)][-1]
    top = np.log1p(exp(delta[np.logaddexp.accumulate(mass) > -200 * log(2)][0]))
    return hi <= 127 - 16 * -(lo // 16) and exp(-cm.STEP * peak - x / 3) / (1 + exp(delta[k == peak][0])) >= 0.008 and order * top / log(2) < 130


twist = np.exp(1j * np.pi * np.arange(n) / n)
F, back = lambda x: np.fft.fft(x * twist, axis=-1), lambda X: (np.fft.ifft(X, axis=-1) / twist).real
rng = np.random.default_rng(1)
pieces = rng.integers(-4, 5, (5, 11, n)).astype(float)
shares = [pieces[m] + (pieces[3] + pieces[4]) / 3 for m in range(3)]      # the cheater lacks piece 0
X, sigma = [F(x) for x in shares], np.repeat([sqrt(32 * V), sqrt(V)], [5, 6])[:, None]


def releases(kind, level, attempts, batch=1000):
    """Releases kept, the share of the shift that they keep (computed on the drawn challenges, and as seen, with its standard error), and the correlation of a plain sum with the hidden share."""
    total, kept, slope, size, over, passed = np.zeros((6, n), complex), 0, 0.0, 0.0, 0.0, 0.0
    for _ in range(attempts // batch):
        c = np.zeros((batch, n))
        np.put_along_axis(c, np.argsort(rng.random((batch, n)), 1)[:, :49], rng.choice([-1.0, 1.0], (batch, 49)), 1)
        C = F(c)
        v = back(C[:, None, :] * X[0][None]) / sigma
        y, square = rng.standard_normal(v.shape), (v * v).sum((1, 2))
        theta, spread = -(y * v).sum((1, 2)) - square / 2, square.copy()
        for x in X[1:] * (kind == "joint"):      # the known groups add their scores
            u = ((back(C[:, None, :] * x[None]) / sigma)**2).sum((1, 2))
            theta, spread = theta + np.sqrt(u) * rng.standard_normal(batch) - u / 2, spread + u
        ok = rng.random(batch) < np.exp(np.minimum(theta - level, 0))
        high = norm.sf((level + spread / 2) / np.sqrt(spread))      # the mean of <z, v> times the chance of a pass is |v|^2 P(score > level)
        over, passed = over + square @ high, passed + square @ (high + exp(-level) * norm.cdf((level - spread / 2) / np.sqrt(spread)))
        z = (y + v)[ok]
        slope, size, kept, total = slope + (z * v[ok]).sum(), size + square[ok].sum(), kept + ok.sum(), total + (np.conj(C[ok])[:, None, :] * F(z[:, 5:])).sum(0)
    return kept, over / passed, slope / size, size**-0.5, np.corrcoef(back(total).ravel(), shares[0][5:].ravel())[0, 1]


def weighted(level, count=400):
    """log2 of the live places after which a sum that weights each release by the known counts errs by 0.15 in each value."""
    c = np.zeros((900, n))
    np.put_along_axis(c, np.argsort(rng.random((900, n)), 1)[:, :49], rng.choice([-1.0, 1.0], (900, 49)), 1)
    C = F(c)
    C = C[(back(C * np.conj(C))[:, 1:128]**2).sum(1) <= 1250][:count]
    u, grid, known = cm.STEP, np.linspace(-9, 9, 1441), np.arange(-60, 80)
    signal, passed, w = np.zeros(len(known)), np.zeros(len(known)), norm.pdf(grid) * (grid[1] - grid[0])
    for a, b, d in np.array([((back(C[:, None, :] * x[None]) / sigma)**2).sum((1, 2)) for x in X]).T:
        k, mass = cm.add(cm.law(sqrt(b), level / 3), cm.law(sqrt(d), level / 3))
        chance, inside = np.zeros(len(known)), (k >= known[0]) & (k <= known[-1])
        chance[k[inside] - known[0]] = np.exp(mass[inside]) / count
        theta = -a / 2 + sqrt(a) * grid
        low = np.floor(x := (level / 3 - theta) / u)
        stay, both = (np.exp(-u * (x - low)) - exp(-u)) / (1 - exp(-u)), [np.exp(-u * (known[:, None] + low + e)) for e in (0, 1)]
        mix = lambda f: stay * f(both[0]) + (1 - stay) * f(both[1])
        passed += chance * (mix(lambda y: np.minimum(1, y)) @ w)
        signal += chance * (mix(lambda y: np.maximum(0, y - 1)) * (theta - a / 2) @ w) / a
    return log2(V / (49 * 0.15**2) / (signal[passed > 1e-300]**2 / passed[passed > 1e-300]).sum())


orders = lambda x: [a for a in range(2, 257) if others("joint", x, a)]      # the orders at which a level meets the other conditions
most, floor = max(orders(0.05)), next(x for x in np.arange(5, 127) / 100 if others("joint", x, 64))
check(f"no pad: the level 0.05 meets the other conditions at orders up to {most}, and in steps of 0.01 the order 64 needs a level of {floor:.2f} or more", most < 64 and floor > 0.05)
for kind, name, rows in (("local", "three pairs, ln M", ((least_level(lambda x: local(x) > 0.5), 0), (log(1.01), 0))), ("joint", "no pad, level", ((1.259, 96), (0.05, most)))):
    for low, (x, order) in enumerate(rows):
        (kept, share, seen, error, r), loss = releases(kind, x, 120000), joint(x, order) if order else local(x)
        text = (f"{name} {x:.3f}{f', order {order}' if order else ''}: loss 2^{log2(loss):.1f} nat; {kept} releases keep {share:.2f} of the shift (seen {seen:.2f}, standard error {error:.2f}); "
                f"a plain sum correlates at {r:.2f} with the hidden share")
        fits = others(kind, x, order) and abs(seen - share) < 3 * error
        if low:
            check(f"{text}; an error of 0.15 in each value takes 2^{log2(V / (49 * share**2 * 0.15**2)):.1f} releases", fits and loss > 0.5 and r > 0.15)
        else:
            check(text, fits and loss <= 0.5 and abs(r) < 0.08)
one = least_level(lambda x: local(x, 2.0**64) > 0.5)
check(f"no pad, the cap read on one score at 2^64 admits the level {one:.2f}, which meets the other conditions at orders up to {max(orders(one))}; at the order 64 the loss is 2^{log2(joint(one, 64)):.0f} nat at 2^70; "
      f"a sum weighted by the known counts takes 2^{(a := weighted(one)):.0f} live places, and 2^{(b := weighted(1.259)):.0f} at the level 1.259", others("joint", one, 64) and joint(one, 64) > 32 and a < 64 and b > 70)
raise SystemExit(bool(failed))
