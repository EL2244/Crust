#!/usr/bin/env python3
"""Prints two rates of specs/graupel.md, section 3.

1. The chance that the test accepts on uniform residues. An exact test accepts at log-ratio theta with e^theta times
   its chance at theta = 0, and e^theta has mean 1. So the rate is the chance that E + r lands in the window of the
   mask's cell. It is a sum over frequencies modulo P^4, which the smoothing term U3 damps.
2. The share of FIPS 204 keys that pass the key test, by sampling, with one deviation of the share.
   The bounds divide by this share, so the last line rounds it down.

Run: python3 code/calc/graupel/accept_rate.py [keys, 1,000 or more]     (needs numpy; about five minutes for the default of 3,000,000 keys)
As a control it also prints the rate of a window that is one range shorter, which must be lower.
"""
import sys

import numpy as np

P = 769
P4 = P**4
STEP = [
    ([36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16],
     [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137]),
    ([40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16],
     [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140])]
SQUARES = [(223, 17365), (123, 31483)]
SMOOTHING = [(40, 1), (40, 300), (40, 90000), (99, 385727)]
E0, KEY_BOUND, FREQUENCIES, SIZE = 7661000000, 5280, 2500, 1 << 18


def unit_transform(t):
    """The characteristic function of step_0 + step_1 at the angles t."""
    out = np.ones_like(t)
    for widths, values in STEP:
        out = out * (33 + sum(2 * w * np.cos(v * t) for w, v in zip(widths, values))) / P
    return out


def turn(k, x):
    """exp(2 pi i k x / P^4) for integers, reduced exactly before the exponential."""
    return np.exp(2j * np.pi * (k * x % P4).astype(np.float64) / P4)


def accept_rate(low, high):
    k = np.arange(1, FREQUENCIES + 1, dtype=object)
    transform = turn(k, E0)
    for count, weight in SMOOTHING:
        transform = transform * unit_transform(2 * np.pi * (k * weight % P4).astype(np.float64) / P4) ** count
    for count, weight in SQUARES:
        mass = np.fft.ifft(unit_transform(2 * np.pi * np.arange(SIZE) / SIZE) ** count).real
        u = np.arange(0, 20000)
        mass, square = mass[u] * np.where(u > 0, 2, 1), weight * u * u % P4
        angle = 2 * np.pi * square / P4
        transform = transform * np.array([mass @ np.exp(1j * f * angle) for f in range(1, FREQUENCIES + 1)])
    # start[j] is the least v whose range is j.
    start = [-(-j * P // 32) * P**3 for j in range(32)]
    total, length = np.zeros(FREQUENCIES, complex), 0
    for index in range(4096):
        r = sum((index >> (11 - i) & 1) * ((P4 + 2**i) >> (i + 1)) for i in range(12))
        a, b = (start[((index >> 7) + j) % 32] - r for j in (low, high + 1))
        length += (b - a) % P4
        total += turn(k, -a) - turn(k, -b)
    window = total / (1 - turn(k, -1)) / 4096 / P4
    return length / 4096 / P4 + 2 * (window * transform).real.sum()


def key_rate(keys):
    rng, passed = np.random.default_rng(204), 0
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    weights = np.array([1] * 5 + [36] * 6)[None, :, None]
    for _ in range(keys // 1000):
        s = rng.integers(-4, 5, (1000, 11, 256))
        energy = (np.abs(np.fft.fft(s * twist)) ** 2 * weights).sum(1)
        a = np.rint((np.fft.ifft(energy) / twist).real)
        room = KEY_BOUND**2 - 49 * a[:, 0]
        passed += int(((room >= 0) & (5000 * (a[:, 1:128] ** 2).sum(1) <= room**2)).sum())
    return passed


rate, control = round(accept_rate(5, 25), 4), round(accept_rate(5, 24), 4)
print("accept rate, window 5 to 25:", rate)
print("control, window 5 to 24:", control)
if control >= rate:
    sys.exit("the shorter window does not lower the rate")
keys = (int(sys.argv[1]) if len(sys.argv) > 1 else 3000000) // 1000 * 1000
passed = key_rate(keys)
share = passed / keys
print("keys that pass the key test:", passed, "of", keys)
print(f"share {share:.5f}, refused {1 - share:.3%}, one deviation {(share * (1 - share) / keys) ** 0.5:.3%}; 1/share costs {-np.log2(share):.4f} bits")
print(f"p_key, rounded down: {passed * 10000 // keys / 10000:.4f}")
