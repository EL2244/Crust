"""Serac: pairs of signatures on one nonce under new noise (security/randomness-seeds.md).

Run: python3 randomness-serac-pairs.py   (seconds)
The nonce cancels in z - z' = (c - c') s1 + noise. With noise of variance v in each signature, n pairs give s1 by least
squares to the error sqrt(v / (49 n)). The aim is 0.13, as in part 5 of randomness-cores-copy.py. Each of T signers adds
a share 1 / (T - f) of the variance that the honest ones must reach (proofs/serac.md, constants).
"""
from math import log2, sqrt

import numpy as np

q, TAU, AIM = 8380417, 49, 0.13
least = lambda k: 1.7 * (k * q / 2**17)**2 + 32 * 1183**2
pairs = lambda v: log2(v / (TAU * AIM**2))

print("widths for one honest signer, as in Table 2 of proofs/serac-keys.md:", [round(sqrt(least(k))) for k in (320, 384, 480)])
print("signers, f, scale: log2 of pairs if all add noise; if the corrupt ones add none")
for T, f, k in ((3, 2, 480), (5, 4, 384), (9, 8, 320), (13, 12, 320), (3, 1, 480), (5, 2, 480), (7, 3, 480), (9, 4, 480), (17, 8, 480), (25, 12, 480)):
    print(f"   {T}, {f}, {k}: {pairs(least(k) * T / (T - f)):.1f}; {pairs(least(k)):.1f}")

rng, n, width = np.random.default_rng(1), 4096, 200
turn = np.exp(1j * np.pi * np.arange(256) / 256)
c = np.zeros((2, n, 256))
np.put_along_axis(c, rng.random(c.shape).argpartition(TAU)[..., :TAU], rng.choice([-1.0, 1.0], (2, n, TAU)), 2)
d, e = np.fft.fft((c[0] - c[1]) * turn), np.fft.fft(rng.normal(0, width * sqrt(2), (n, 256)) * turn)
seen = sqrt((abs((d.conj() * e).sum(0) / (abs(d)**2).sum(0))**2).mean() / 256)
meets = lambda v: abs(seen / sqrt(v / (TAU * n)) - 1) < 0.15
print(f"on one polynomial, {n} pairs at width {width}: error {seen:.2f}, formula {sqrt(width**2 / (TAU * n)):.2f}; control, twice the variance meets it: {meets(2 * width**2)}")
assert meets(width**2) and not meets(2 * width**2)
