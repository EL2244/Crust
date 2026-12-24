"""Figures for proofs/lower-bounds/reject-gap.md: direct checks of Theorem 12, row (f) on three larger samples, two on new seeds, and the gain on equal roots.

Run: python3 reject-gap-checks.py
"""
import math
import numpy as np
from scipy import optimize, special
import _gap_shaped as S

rng, N, TAU = np.random.default_rng(11), 256, 49


def negacyclic(p):
    return np.array([np.concatenate([-p[N - i:], p[:N - i]]) for i in range(N)], dtype=float).T


# The moment of part (1) at k = 2, on three polynomials.
u, widths = rng.integers(-4, 5, size=(3, N)), np.repeat([1800.0, 1000.0, 1000.0], N)
U, W = np.vstack([negacyclic(p) for p in u]), 1 / widths ** 2
H = U.T @ (W[:, None] * U)
h, k = np.linalg.eigvalsh(H), 2
alpha2 = 0.03 / h.mean()
t = alpha2 * h
c = np.zeros(N)
c[rng.choice(N, TAU, replace=False)] = rng.choice((-1, 1), TAU)
B = H @ (np.eye(N) - alpha2 * H) @ np.linalg.inv(np.eye(N) + k * alpha2 * H)
formula = -k / 2 * np.log1p(-t).sum() - 0.5 * np.log1p(k * t).sum() + k * (k + 1) / 2 * c @ B @ c
unshaped = k * (k + 1) / 2 * c @ H @ c
g = ((rng.normal(size=(400000, 3 * N)) * widths - U @ c) * W) @ U
log_ratio = -g @ c - 0.5 * c @ H @ c - 0.5 * alpha2 * (g * g).sum(1) - 0.5 * np.log1p(-t).sum()
simulated = special.logsumexp(k * log_ratio) - math.log(len(log_ratio))
print(f"ln m_2: simulated {simulated:.4f}, formula {formula:.4f}, unshaped formula (control) {unshaped:.4f}")
assert abs(simulated - formula) < 0.01 < abs(simulated - unshaped)

# The sampler of part (5): y = y0 + a u, with a of precision 1 / alpha^2 - H, has E |g|^2 = tr H (1 - alpha^2 H)^-1.
values, basis = np.linalg.eigh(H)
a = rng.normal(size=(50000, N)) @ ((basis / np.sqrt(1 / alpha2 - values)) @ basis.T)  # a symmetric root, free of the choice of basis
g = ((rng.normal(size=(len(a), 3 * N)) * widths + a @ U.T) * W) @ U
print(f"mean of |g|^2: sampled {(g * g).sum(1).mean():.3f}, predicted {(h / (1 - t)).sum():.3f}, unshaped (control) {h.sum():.3f}")

FLAT = {3: (276, 0.284), 5: (216, 0.289), 7: (184, 0.292), 9: (163, 0.295), 13: (136, 0.298), 17: (120, 0.301)}      # T: k, k t at the mean of h
for seed in (1, 2, 3):
    sample, row = S.spectra(4000, seed), []
    for size in (9, 13, 17):
        k, par = FLAT[size]
        m, v = S.mean("flat", par, k, S.b0 ** 2 * size, sample)
        row.append(f"T = {size}: {math.exp(size * S.log_m(m, k)):.5g} (deviation {v.std():.2f}, worst {math.exp(size * S.log_m(v.max(), k)):.5g})")
    print(f"seed {seed}:", "; ".join(row))
print("alpha at T = 3, 5, 7, 9, 13, 17:", *(f"{math.sqrt(par / k * TAU / (S.b0 ** 2 * size)):.2f}" for size, (k, par) in FLAT.items()))
print("2 ln(ek) at T = 3 and 17:", *(f"{2 + 2 * math.log(FLAT[size][0]):.1f}" for size in (3, 17)), "; 64 ln 2 =", round(64 * math.log(2), 1))

# Why it gains: all 128 pairs of roots take the mean of h and an equal share of the shift b, and x is k t.
moment = lambda x, k, b: 128 * (-k * math.log1p(-x / k) - math.log1p(x)) + k * (k + 1) * b * b * (1 - x / k) / (2 * (1 + x))
least = lambda k, b: optimize.minimize_scalar(moment, bounds=(0, 1), args=(k, b), method="bounded", options={"xatol": 1e-10}).fun
share = 8 ** 2 / 2 / 128
pair = optimize.minimize_scalar(lambda x: x - math.log1p(x) + share / (1 + x), bounds=(0, 1), method="bounded", options={"xatol": 1e-10})
print(f"at kb = 8: {share:.2f} nats a pair; gain {64 * share ** 2:.1f} nats to leading order, {128 * (share - pair.fun):.2f} at the best k t = {pair.x:.2f}")
for size in FLAT:
    b = S.b0 * math.sqrt(size)
    plain, k0 = min((S.log_m(moment(0, k, b), k), k) for k in range(40, 500))
    shaped, k1 = min((S.log_m(least(k, b), k), k) for k in range(40, 500))
    fixed, wrong = S.log_m(least(k0, b), k0), S.log_m(moment(1, k0, b), k0)
    print(f"T = {size}: plain at k = {k0}, kb = {k0 * b:.2f}, parts {moment(0, k0, b):.1f} and {k0 * plain - moment(0, k0, b):.1f} nats; gain {k0 * (plain - fixed):.2f}, so ln M falls by {1 - fixed / plain:.1%} at this k,"
          f" by {1 - shaped / plain:.1%} at k = {k1}; control, k t = 1: by {1 - wrong / plain:.1%}")
    assert wrong > plain > fixed > shaped
