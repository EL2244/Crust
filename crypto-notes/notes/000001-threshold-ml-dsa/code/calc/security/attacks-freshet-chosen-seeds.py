"""Freshet: true nonce lots on seeds that cheaters choose, with and without rotations.

Run: python3 attacks-freshet-chosen-seeds.py
Models: the sum z = y + c s1 of a view, on the sampler of the specification. An honest coordinator shuffles the dealers,
and each nonce takes f + 1 of them in a row. Each corrupt dealer takes, for each lot, the best of 2^bits seeds for one
coefficient. A view is spoiled if a coefficient of z reaches the bound of ML-DSA-65. Hashes are ideal, and sums of
unchosen values are taken as normal. The crate plays the case N = 128, 2^13 in experiments/attacks-varve-freshet.
Control: no choice of seeds (bits = 0), and rotations.
"""
from math import comb, log2, sqrt

import numpy as np
from scipy.special import log_ndtr, logsumexp
from scipy.stats import chi2

BOUND, TAU, KEY, WEIGHTS = 2**19 - 196, 49, 90.5, (1, 7, 49, 346, 519)
base = np.exp(-25 * np.arange(-143, 144) ** 2 / 8192)
base /= base.sum()
SIGMA = sqrt((base * np.arange(-143, 144) ** 2).sum() * sum(w * w for w in WEIGHTS))


def tail():
    """The exact chance that one coefficient exceeds x, on a grid of x."""
    small = np.array([1.0])
    for w in WEIGHTS[:3]:
        spread = np.zeros(286 * w + 1)
        spread[::w] = base
        small = np.convolve(small, spread)
    above, reach = np.append(np.cumsum(small[::-1])[::-1], 0), len(small) // 2
    k = np.arange(-143, 144)
    large, mass = (WEIGHTS[3] * k[:, None] + WEIGHTS[4] * k[None, :]).ravel(), np.outer(base, base).ravel()
    xs = np.arange(-48000, 80000, 200)
    return xs, np.array([(mass * above[np.clip(x - large + reach + 1, 0, len(small))]).sum() for x in xs])


XS, TAIL = tail()
rng = np.random.default_rng(1)


def peaks(bits, shape):
    """The largest of 2^bits draws."""
    return np.interp(np.log(-np.expm1(np.log(rng.random(shape)) / 2**bits)), np.log(TAIL[::-1]), XS[::-1])


def views(n, bits, count, rotated, bound=BOUND):
    """The share of spoiled views, over sessions of n views with a new shuffle each."""
    f = (n - 1) // 3
    order = rng.random((count // n, n)).argsort(1) < f
    corrupt = order[:, (np.arange(n * (f + 1)) % n).reshape(n, f + 1)].reshape(-1, f + 1)
    chosen, other = peaks(bits, corrupt.shape) * corrupt, sqrt(TAU * (f + 1)) * KEY
    if not rotated:
        rest = np.sqrt((f + 1 - corrupt.sum(1)) * SIGMA**2 + other**2)
        return np.mean(np.abs(chosen.sum(1) + rng.normal(0, rest)) >= bound)
    spin, rows = rng.integers(0, 512, corrupt.shape), np.repeat(np.arange(len(corrupt)), f + 1)
    moved, taken = np.zeros((len(corrupt), 256)), np.zeros((len(corrupt), 256))
    np.add.at(moved, (rows, (spin % 256).ravel()), (chosen * np.where(spin < 256, 1, -1)).ravel())
    np.add.at(taken, (rows, (spin % 256).ravel()), corrupt.ravel())
    first = moved + rng.normal(0, np.sqrt((f + 1 - taken) * SIGMA**2 + other**2))
    others = rng.normal(0, sqrt((f + 1) * SIGMA**2 + other**2), (len(corrupt), 1024))
    return np.mean((np.abs(first).max(1) >= bound) | (np.abs(others).max(1) >= bound))


def union(n, bits, bound=BOUND, most=False):
    """log2 of a union bound under rotations: j peaks meet at one place with one sign. The number of corrupt lots in a
    nonce follows the shuffle, or is f."""
    f, step = (n - 1) // 3, XS[1] - XS[0]
    peak = np.diff(np.exp(2**bits * np.log1p(-np.minimum(TAIL, 1 - 1e-16))), prepend=0)
    terms, mass = [], np.array([1.0])
    for j in range(f + 1):
        wide = sqrt((f + 1 - j) * SIGMA**2 + (f + 1) * TAU * KEY**2)
        at = np.flatnonzero(mass > 0)
        reach = logsumexp(np.log(mass[at]) + log_ndtr((j * XS[0] + step * at - bound) / wide))
        sets = comb(f, j) if most else comb(f, j) * comb(n - j, f + 1 - j) / comb(n, f + 1)
        terms.append(np.log((512 if j else 2560) * sets) - j * np.log(512) + reach)
        mass = np.convolve(mass, peak)
    return logsumexp(terms) / np.log(2)


print(f"deviation of a coefficient {SIGMA:.0f}; mean peak in deviations:", {b: round(float(peaks(b, 100000).mean() / SIGMA), 2) for b in (13, 24, 33)})
print("N, bits: share of spoiled views with no rotation | log2 with rotations: one place, any place, any place and f corrupt lots")
for n, bits in ((25, 24), (37, 24), (64, 24), (100, 0), (100, 24), (128, 0), (128, 13), (128, 24)):
    # Under rotations a peak serves at any of 256 places and with either sign, which is worth 9 bits of search.
    rotated = (union(n, bits), union(n, bits + 9 * (bits > 0)), union(n, bits + 9 * (bits > 0), most=True))
    print(f"{n}, {bits}: {views(n, bits, 200000, False):.3f} |", ", ".join(f"{x:.0f}" for x in rotated))
print("check of the bound at a lower limit on z: N, limit: share with rotations, bound")
for n, bound in ((37, 140000), (100, 220000), (128, 250000)):
    seen, most = views(n, 33, 40000, True, bound), 2 ** union(n, 33, bound)
    assert seen < most < 8 * seen
    print(f"{n}, {bound}: {seen:.4f}, {most:.4f}")
# A seed of a nonce lot or key lot may be chosen for the norm of the 1,536 values of its second part. The hidden noise
# sums these parts of the nonce, those of the key times the challenge, and the rounding of the bodies.
grown = chi2.isf(2.0**-24, 1536) / 1536
print(f"best of 2^24 seeds for the norm of the second part: its deviation grows by the factor {sqrt(grown):.3f}")
for n, second, bits in ((25, 2142, 13), (100, 1300, 14)):
    f, drawn, rounded = (n - 1) // 3, second**2 + TAU * 40.5**2, (8380417 / 2**bits) ** 2 / 12
    hidden = [sqrt(1 + share * (grown - 1) * drawn / (drawn + rounded)) for share in (f / n, f / (f + 1))]
    print(f"N = {n}: the hidden noise then grows by {hidden[0]:.2f} in the mean, and by {hidden[1]:.2f} with f corrupt lots")
print(f"log2 of the seeds that the factor 1.25 takes for one lot: {-chi2.logsf(1.25**2 * 1536, 1536) / np.log(2):.0f}")
