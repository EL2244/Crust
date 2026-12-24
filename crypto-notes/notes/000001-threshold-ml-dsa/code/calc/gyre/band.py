"""The rate of acceptance with band opening, the size of the band, the count of bits and the distance to the stock signer.

Run: python3 band.py
Apart from the stop at the cap, which moves no digit here, the masks do not move the verdict. So the rate is a product:
the response has not wrapped, the low part passes, and at most 55 hints are set. The last share, 1 - 0.38%, comes from bounds/reductions.py. Bytes and rounds are in engine.py.
"""
from math import log2
import numpy as np
from scipy.stats import binom

Q, BETA, GAMMA2, SHIFT = 8380417, 196, 261888, 261880
W, W2, HINTS = 2 ** 15, 2 ** 13, 0.9962


def low_part():
    """w1 is uniform and independent of the lift, and the offset o = -((q - D) mod 256) is nearly uniform. The shift by
    16 c s2 moves the window of the lift, and not the count of values that pass."""
    bound, total, weight = GAMMA2 - BETA - 1, 0, 0
    for k in range(256):
        count = len(range((Q - k) % 256, Q, 256))
        for w1 in range(16):
            lo = max(16 * BETA - k, 16 * (SHIFT - bound) - w1)
            hi = min(Q - 16 * BETA - k, 16 * (SHIFT + bound + 1) - w1)
            total, weight = total + count * (hi - lo), weight + count * Q
    return total / weight


response, low = ((Q - 16 * BETA) / Q) ** 1280, low_part() ** 1536
rate = response * low * HINTS
print(f"passes: response {response:.4f}, low part {low:.4f}, attempt {rate:.4f}")
values = 23 * 2830 + 15 * 1280 + 13 * 1536 + 4 * 1536 + 3 + 3 * 2830 + 24 * 1536
print(f"values: {values} an attempt, {values / rate / (137077 / 0.1853) - 1:.1%} more a signature than with short masks")
print(f"band on the response: {1280 * (8 * (W - 1) + 16 * BETA) / Q:.1f} coefficients in the mean")


def size(w, w2, cap, draws=2000):
    """The mean size of the band, and the chance that it passes the cap. Opened values are uniform, and each coefficient
    of the low part lies in the band with a chance that reads its offset, w1 and c t0. Draws are over t0, c,
    the offsets and w1."""
    rng, bound, chances = np.random.default_rng(1), GAMMA2 - BETA - 1, []
    place = np.arange(256)[:, None] - np.arange(256)[None, :]
    for _ in range(draws):
        c = np.zeros(256, dtype=np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        e = (rng.integers(-4095, 4097, (6, 256)) @ (c[place % 256] * np.where(place < 0, -1, 1)).T).ravel()
        o, w1 = -rng.integers(0, 256, 1536), rng.integers(0, 16, 1536)
        lo, hi = np.maximum(o + 16 * BETA, 16 * (SHIFT - bound) - w1), np.minimum(o + Q - 16 * BETA, 16 * (SHIFT + bound + 1) - w1)
        cut = np.where(e > 0, 16 * (GAMMA2 - e + 1 + SHIFT), 16 * (1 - GAMMA2 - e - (w1 == 0) + SHIFT)) - w1
        first = lo + 16 * (w2 - 1)
        hint = np.where((e != 0) & (lo < cut) & (cut < hi), np.maximum(0, np.minimum(cut + 16 * (w2 - 1), hi) - np.maximum(cut, first)), 0)
        chances.append((first + Q - hi + hint) / Q)
    law = np.tile(binom.pmf(np.arange(250), 1280, (8 * (w - 1) + 16 * BETA) / Q), (draws, 1))
    for p in np.array(chances).T[:, :, None]:
        law[:, 1:], law[:, :1] = law[:, 1:] * (1 - p) + law[:, :-1] * p, law[:, :1] * (1 - p)
    return (law @ np.arange(250)).mean(), law[:, cap + 1:].sum(1).mean()


for a, b, cap in ((15, 13, 120), (15, 12, 90), (14, 13, 105)):
    mean, over = size(2**a, 2**b, cap)
    print(f"masks of {a} and {b} bits: a band of {mean:.1f} in the mean, over {cap} once in {float(f'{1 / over:.2g}'):,.0f} attempts")
print(f"bits: masks {15 * 1280 + 13 * 1536}, to hide {1536 * log2(Q):.0f}")
stock = (1048183 / 2 ** 20) ** 1280 * (16 * 523383 / Q) ** 1536 * HINTS
fit, inside = rate / (2 ** 23 / Q) ** 1280 / stock, (1047161 / 1048183) ** 1280
print(f"a stock signature fits with chance {fit:.3f}; all of its z lie within 523,580 with chance {inside:.3f}")
# Signatures outside that range are missed, and so are most of those with the top value of z, whose weight is 1/8.
print(f"distance from the stock distribution: {1 - inside + inside * 1280 / 1047161 * (1 - 1 / 8 / fit):.3f}")
