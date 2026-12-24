#!/usr/bin/env python3
"""The chances that a key passes the key test and the range test on the masked public vector.

Run: python3 keys.py
The first inequality of the key test is exact, by convolution. The rest is sampled from fixed seeds.
"""
from itertools import product
from math import sqrt

import numpy as np

from _moulin import KEY_PASS, Q, SETS

TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
W1, W2 = (1, 2, 4, 8, 15), (1, 1, 2, 2)


def signed_sums(weights):
    values = [sum(s * w for s, w in zip(signs, weights)) // 2 for signs in product((1, -1), repeat=len(weights))]
    return {v: values.count(v) / len(values) for v in set(values)}


def first_test(part1, part2, ratio, cap):
    a, b = np.zeros(1 << 21), np.zeros(1 << 21)
    for v, p in part1.items():
        a[v * v] += p
    for v, p in part2.items():
        b[(ratio * v) ** 2] += p
    return np.fft.irfft(np.fft.rfft(a) ** 1280 * np.fft.rfft(b) ** 1536, 1 << 21)[:cap + 1].sum()


def draw(rng, key, count):
    if key == "standard":
        return rng.integers(-4, 5, (count, 11, 256))
    half = lambda w, polys: (2 * rng.integers(0, 2, (count, polys, 256, len(w))) - 1) @ np.array(w) // 2
    return np.concatenate([half(W1, 5), half(W2, 6)], 1)


def both_tests(name, count, seed, widen=1.0):
    rng, s, passed = np.random.default_rng(seed), SETS[name], 0
    weight = np.array([1] * 5 + [(s["g"][1] // s["g"][0]) ** 2] * 6)[:, None]
    for _ in range(count // 2000):
        power = (np.abs(np.fft.fft(draw(rng, s["key"], 2000) * TWIST)) ** 2 * weight).sum(1)
        gamma = np.rint((np.fft.ifft(power) / TWIST).real[:, :128])
        passed += ((gamma[:, 0] <= s["caps"][0] * widen) & ((gamma[:, 1:] ** 2).sum(1) <= s["caps"][1] * widen)).sum()
    p = passed / count
    return p, sqrt(p * (1 - p) / count)


def range_test(key, count, seed):
    """Given A and s, each coefficient passes with chance 1 - |quotient| / 2^20 over its mask."""
    rng, chances = np.random.default_rng(seed), []
    for s in draw(rng, key, count):
        a = rng.integers(0, Q, (6, 5, 256)) - Q // 2
        t = s[5:].copy()
        for shift, part in ((0, a & 4095), (12, a >> 12)):
            x = np.fft.ifft((np.fft.fft(part * TWIST) * np.fft.fft(s[:5] * TWIST)).sum(1)) / TWIST
            t += np.rint(x.real).astype(np.int64) << shift
        chances.append(np.prod(1 - np.abs(t // Q) / 2**20))
    return np.mean(chances), np.std(chances) / sqrt(count)


uniform = {v: 1 / 9 for v in range(-4, 5)}
for label, parts in (("standard", (uniform, uniform)), ("lopsided", (signed_sums(W1), signed_sums(W2)))):
    print(f"{label} key: variances", [round(sum(p * v * v for v, p in x.items()), 2) for x in parts])
print(f"first inequality: standard {first_test(uniform, uniform, 4, 181888):.5f}, "
      f"lopsided {first_test(signed_sums(W1), signed_sums(W2), 5, 205062):.5f}")
for name, key in (("small", "standard"), ("wide 32", "wide 32"), ("wide 128", "wide 128")):
    test, e1 = both_tests(name, 60000, 1)
    fits, e2 = range_test(SETS[name]["key"], 1500, 2)
    assert abs(test - KEY_PASS[key][0]) < 4 * e1 and abs(fits - KEY_PASS[key][1]) < 2e-4
    print(f"{key}: key test {test:.3f} (one deviation {e1:.4f}), range test {fits:.3f}, both {test * fits:.2f}")
planted = both_tests("small", 10000, 3, widen=0.97)[0]
assert planted < 0.95
print(f"plant, caps 3% lower: key test {planted:.2f}")
