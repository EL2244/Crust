"""How often a fresh piece of code/all-live passes its test, and what Rime's own key would give with all parties live.

Run: python3 pieces.py   (about a minute)

For each row it draws 20,000 pieces and prints the share that passes, and the bound on the energy of a shift over its
mean. Then it takes the key of Rime, a stock secret for each set of T - 1 parties, held by the h = N - T + 1 others. With
all parties live each holder answers for 1/h of it. The script prints the bound B that 99.8% of such shares meet at the
widths of the stock row of five parties, and the attempts for a signature at a given slope and share of sums that fit.
"""
from math import comb, exp

import numpy as np

from _rows import RESERVE, rows

TW, PLACE = np.exp(1j * np.pi * np.arange(256) / 256), np.arange(2816).reshape(11, 256)


def bound(x):
    """49 a_0 and 49 a_0 + 2 sqrt(1250 (a_1^2 + .. + a_127^2)) for each vector."""
    s = np.abs(np.fft.fft(x * TW, axis=2))**2
    a = (np.fft.ifft(s[:, :5].sum(1) + 32 * s[:, 5:].sum(1), axis=1) * np.conj(TW)).real
    return 49 * a[:, 0], 49 * a[:, 0] + 2 * np.sqrt(1250 * (a[:, 1:128]**2).sum(1))


def draw(r, rng, count):
    if r["kind"] == "stock":
        i = rng.integers(1, r["n"] + 1, count)[:, None, None]
        return rng.integers(-4, 5, (count, 11, 256)) * ((PLACE[None] + i) % r["n"] < r["t"])
    one = sum(w * rng.integers(0, 2, (count, 5, 256)) for w in r["weights"]) - sum(r["weights"]) // 2
    two = (rng.integers(0, 128, (count, 6, 256)) < r["dense"]) * (1 - 2 * rng.integers(0, 2, (count, 6, 256)))
    return np.concatenate([one, two], axis=1)


rng = np.random.default_rng(1)
for r in rows():
    mean, most = map(np.concatenate, zip(*(bound(draw(r, rng, 1000)) for _ in range(20))))
    cap = 32 * r["B"]**2 * (r["V"] - RESERVE)
    print("%s %d of %d: %.4f pass; the bound is %.2f times the mean energy" % (r["kind"], r["t"], r["n"], (most <= cap).mean(), cap / mean.mean()))
five = [r for r in rows() if r["n"] == 5][0]
for t, slope in ((2, 5.9), (3, 6.65)):
    h, held = 6 - t, comb(4, t - 1)
    most = np.concatenate([bound(sum(rng.integers(-4, 5, (1000, 11, 256)) for _ in range(held)) / h)[1] for _ in range(10)])
    B = (np.quantile(most, .998) / (32 * (five["V"] - RESERVE)))**.5
    print("Rime's key, %d of 5, all live: B %.4f; at slope %.2f and a fit of 0.86, %.1f attempts" % (t, B, slope, exp(5 * (slope * B + B * B / 2)) / .86))
