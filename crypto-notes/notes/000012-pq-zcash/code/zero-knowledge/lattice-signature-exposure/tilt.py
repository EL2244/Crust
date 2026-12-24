"""Estimates the tilt of the challenge and the drop rate, from Lemma 2(e).

Samples t0 uniformly and challenges uniformly. For each pair, the distribution
of the number of hints is computed, not sampled.
"""

from itertools import combinations

import numpy as np

GAMMA2, KEYS, CHALLENGES = 261888, 8, 500
SETS = {"ML-DSA-65": (6, 49, 196, 55), "ML-DSA-87": (8, 60, 120, 75)}
rng = np.random.default_rng(1)
twist = np.exp(1j * np.pi * np.arange(256) / 256)

for name, (k, tau, beta, omega) in SETS.items():
    Lr = 2 * (GAMMA2 - beta) - 1
    c = np.zeros((CHALLENGES, 256))
    for row in c:
        row[rng.choice(256, tau, replace=False)] = rng.choice([-1, 1], tau)
    rates, drops = [], []
    for _ in range(KEYS):
        t0 = rng.integers(-4095, 4097, (k, 256))
        product = np.fft.ifft(np.fft.fft(c * twist)[:, None] * np.fft.fft(t0 * twist)) / twist
        e = np.rint(product.real).reshape(CHALLENGES, -1).T.copy()  # c t0 mod X^256 + 1
        p = np.maximum(0, np.where(e > 0, e - beta - 1, -e - beta)) / Lr
        count = np.zeros((omega + 1, CHALLENGES))  # Pr[j hints], j <= omega
        count[0] = 1
        for p_i in p:
            moved = count * p_i
            count -= moved
            count[1:] += moved[:-1]
        rates.append(count.sum(0))  # a(c) / p0
        # To first order, the recount fires on omega hints and one corner.
        corners = (e < -beta).sum(0) / (16 * Lr)
        drops.append((count[omega] * corners).mean() / rates[-1].mean())
    density = [a / a.mean() for a in rates]
    delta = [np.abs(x - y).mean() / 2 for x, y in combinations(density, 2)]
    print(name)
    print(f"  too many hints: {1 - np.mean(rates):.2%} of the trials that pass tests (1) and (2)")
    print(f"  sigma: mean {np.mean([x.std() for x in density]):.5f}")
    print(f"  Delta: mean {np.mean(delta):.5f}, from {min(delta):.5f} to {max(delta):.5f} over pairs of keys")
    print(f"  drop rate: 2^{np.log2(np.mean(drops)):.1f}")
