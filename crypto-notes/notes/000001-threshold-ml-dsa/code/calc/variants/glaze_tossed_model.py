#!/usr/bin/env python3
"""A small exact model of the two new draws in proofs/glaze-tossed-proof.md.
Run: python3 glaze_tossed_model.py   (from code/calc/variants; needs numpy; seconds)

Part 1 lists all coefficients of a degree test over a field of 7 elements and compares the proposal of Lemma B3 (a) with the bad set.
Part 2 lists the releases of one attempt of a block with tossed positions, and compares real and simulated masses point by point. The normaliser Z' cancels in
this comparison, so the simulated masses are also summed, with the terms that it drops.
Each part has controls that must fail.
"""
from itertools import combinations, product
from math import comb, exp, log

import numpy as np

np.seterr(invalid="ignore", divide="ignore")
rng = np.random.default_rng(7)
p, n, d0, rows, eta = 7, 7, 1, 2, 3
inv = lambda x: pow(int(x) % p, p - 2, p)
SETS = list(combinations(range(n), d0 + 2))


def divided(values, s):
    """The divided difference of each line of values on the set s. It is zero exactly if the line fits degree d0 there."""
    w = [np.prod([inv(a - b) for b in s if b != a]) % p for a in s]
    return values[:, list(s)] @ np.array(w) % p


def test_part(leaves, masks, sets):
    """The chance of the bad set, and the least ratio of the proposal to p_0 / eps_deg on it."""
    gammas = np.array(list(product(range(p), repeat=rows)))
    bad, mu = np.zeros((p ** rows,) * eta, bool), np.zeros((p ** rows,) * eta)
    for s in SETS:
        dr, dm = divided(leaves, s), divided(masks, s)
        if not dr.any():
            mu += (s in sets) / len(sets) / mu.size
            continue
        hit = [(gammas @ dr + dm[j]) % p == 0 for j in range(eta)]
        cube = hit[0][:, None, None] & hit[1][None, :, None] & hit[2][None, None, :]
        bad |= cube
        mu += (s in sets) / len(sets) * cube / cube.sum()
    eps = comb(n, d0 + 2) * float(p) ** -eta
    return bad.mean(), eps, (mu[bad] * mu.size * eps).min(), mu.sum()


print("1. the degree test: chance of the bad set | eps_deg | least ratio on it (at least 1) | control: a proposal on half of the sets")
ok = True
for turn in range(4):
    leaves, masks = rng.integers(0, p, (rows, n)), rng.integers(0, p, (eta, n))
    if turn == 3:
        leaves[:, :4] = (leaves[:, :1] + np.outer(leaves[:, 1], np.arange(4))) % p
    chance, eps, least, total = test_part(leaves, masks, SETS)
    control = test_part(leaves, masks, SETS[::2])[2]
    ok &= chance <= eps and least >= 1 - 1e-9 and abs(total - 1) < 1e-9 and control < 1
    print("%.4f | %.4f | %.3f | %.3f" % (chance, eps, least, control))
half = comb(4096, 10) / comb(8192, 10)
print("   a test sent after the toss of rotations: leaves on two witnesses, half each, pass ten positions with chance 2^%.1f" % (log(half) / log(2)))

# Part 2. The nonce y is normal on a grid, the key shifts it by s, the score is ln phi(y + s) / phi(y), and E is geometric on the same grid.
B, step, level, x0, K = 0.5, 1 / 16, 2.0, 2.0, 2
y = np.arange(-160, 161) * step / B
phi = lambda x: np.exp(-x * x / 2)
norm = phi(y).sum()
theta = np.arange(160, -161, -1) * step - B * B / 2
v = np.arange(-200, 400) * step - B * B / 2
gap = np.rint((v[:, None] - theta[None, :]) / step)
c = 1 - exp(-step)
real = phi(y)[None, :] / norm * np.where(gap >= 0, c * np.exp(-gap * step), 0)
f, q, f_inf = real.sum(1), phi(y + B) / norm, c * np.exp(-v)
lack = np.where(v >= level, f_inf - f, 0)
g = np.where(v >= -x0, f_inf, 0)
leaves, d, ell, agree = 16, 4, 2, (0, 1, 2)
coins = list(combinations(range(leaves), ell))
bad = np.array([set(x) <= set(agree) for x in coins])
mu = np.array([set(x) <= set(range(d)) for x in coins]) / comb(d, ell)
eps, pc = comb(d, ell) / comb(leaves, ell), 1 / len(coins)
Zb = 1 + K * lack.sum()


def worst(weight):
    """The largest ratio of real to simulated mass over all releases of attempt 0, with the other total summed out of both sides by
    dropping terms of the simulated mass. A true proof releases in the window, and a false one at any total from -x0 on if the coin is bad."""
    Z = Zb + weight * K * eps * g.sum()
    plain = (f + lack)[:, None] * q[None, :] * pc / Z
    freed = plain[None] + weight * eps * mu[bad][:, None, None] * (g[:, None] * q[None, :])[None] / Z
    tied = (real * pc / plain)[v >= level].max()
    free = ((real * pc)[None] / freed)[:, v >= -x0].max()
    return Z, tied, free, real[None] * pc, freed, plain


print("2. one block: weight of the new draw | Z' | largest ratio at a tied release | at a freed release | holds")
for weight in (1.0, 0.5, 0.0):
    Z, tied, free, *_ = worst(weight)
    holds = max(tied, free) <= Z * (1 + 1e-9)
    ok &= holds == (weight == 1.0)
    print("%.1f | %.4f | %.4f | %.4g | %s" % (weight, Z, tied, free, holds))
Z, *_, freed, plain = worst(1.0)
dropped = (K - 1) * (lack.sum() + eps * g.sum()) + eps * mu[~bad].sum() * g.sum()
total, short = plain.sum() * len(coins) + (freed - plain).sum() + dropped / Z, Zb + eps * g.sum()
ok &= abs(total - 1) < 1e-9 < abs(total * Z / short - 1)
print("   the compared masses and the dropped terms sum to %.6f; control, with one attempt in the weight %.3f" % (total, total * Z / short))
low, side = (v >= -x0) & (v < 0), y + B > 1
for weight in (1.0, 0.0):
    Z, _, _, a, b, _ = worst(weight)
    r, s = bad.sum() * a[0][np.ix_(low, side)].sum(), b[:, low][:, :, side].sum()
    ok &= (r <= Z * s) == (weight == 1.0)
    print("   event: bad coin, total under 0, response over one deviation; weight %.0f: real %.3e, Z' times simulated %.3e" % (weight, r, Z * s))
print("   mass under the cut, times eps: %.2e" % (f[v < -x0].sum() * eps))
print("all as expected" if ok else "MISSED")
