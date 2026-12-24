"""The chance that a challenge passes Graupel's filters, and the share of accepted attempts that give no signature, by two models.

Run: python3 robust_losses.py   (about a minute)
"""
from math import sqrt

import numpy as np
from scipy.stats import binom, norm

Q = 8380417
rng = np.random.default_rng(1)
STEP, Z_BOUND = (Q - 1) / 2**14, 2**19 - 196
NONCE, LOW_KEY = (86354.6, 14392.4), 49 * 2**26 / 12


def filtered(count):
    passed = 0
    for _ in range(count):
        c = np.zeros(256)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        both = np.r_[c, -c]
        auto = np.array([c @ both[(np.arange(256) - k) % 512] for k in range(1, 128)])
        peak = (np.abs(np.fft.fft(np.r_[c, np.zeros(256)])[1::2]) ** 2).max()
        passed += auto @ auto <= 1250 and np.abs(auto).max() <= 12 and peak <= 392
    return passed / count


def picked(count, chance):
    """Distances of the 1,536 values of w to the nearest edge after the pick, with independent uniform offsets."""
    score, out = np.maximum(0, 122 - np.arange(513)) ** 2, []
    for _ in range(count):
        d = 512 - np.abs(rng.integers(0, 1024, size=(8192, 1536), dtype=np.int16) - 512)
        out.append(d[np.argsort(score[d].sum(1), kind="stable")[min(rng.geometric(chance) - 1, 15)]])
    return np.array(out, dtype=float)


chance = filtered(4000)
near = picked(300, chance)
mass, edge = np.bincount(near.astype(int).ravel(), minlength=513) / near.size, np.arange(513) * STEP
print(f"a challenge passes the filters with chance {chance:.2f}")


def hint(shift, width):
    """Chance of a hint at one coefficient, for a normal gap of this width moved by shift."""
    b = np.atleast_1d(shift)[:, None]
    sides = sum(norm.sf((d + s * b) / width) for d in (edge, 1024 * STEP - edge) for s in (1, -1))
    return (sides / 2 * mass).sum(1)


# Hoeffding's comparison with the binomial tail holds up to a mean of 55. Above it the bound is 1.
too_many = lambda mean: np.where(mean <= 55, binom.sf(55, 1536, np.minimum(mean, 55) / 1536), 1.0)
print("accepts that give no signature with T signers, in percent: model drawn; bound with independent distances")
for t in (3, 17, 67, 128):
    width = sqrt(NONCE[1] ** 2 + t * 1315.04**2 + LOW_KEY + (t + 2) * STEP**2 / 12)
    z = 2560 * norm.sf(Z_BOUND / sqrt(NONCE[0] ** 2 + t * 7887.62**2))
    drawn = np.mean([(rng.normal(0, width, near.shape) > near * STEP).sum(1) > 55 for _ in range(80)])
    print(f"  T = {t}: {100 * (drawn + z):.2f}; {100 * (too_many(1536 * hint(0, width)[0]) + z):.2f}")
