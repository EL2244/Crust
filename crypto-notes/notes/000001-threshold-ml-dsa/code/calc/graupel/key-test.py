"""Share of keys that fail Graupel's key test, on 200,000 drawn keys of each distribution.

Run: python3 key-test.py (needs numpy)
"""
import numpy as np

rng, twist, count = np.random.default_rng(1), np.exp(1j * np.pi * np.arange(256) / 256), 200000
signed = lambda weights, n: sum(x * rng.choice([-1, 1], size=(2000, n, 256)) for x in weights) // 2
stock = lambda: rng.integers(-4, 5, size=(2000, 11, 256))
variant = lambda: np.concatenate([signed([1, 2, 4, 8, 15], 5), signed([1, 1, 2, 2], 6)], axis=1)
for name, draw, limit in (("stock", stock, 5280), ("variant", variant, 4042)):
    failed = 0
    for start in range(0, count, 2000):
        power = np.abs(np.fft.fft(draw() * twist, axis=2))**2
        a = np.rint((np.fft.ifft(power[:, :5].sum(1) + 36 * power[:, 5:].sum(1), axis=1) / twist).real)
        failed += int((49 * a[:, 0] + 2 * np.sqrt(1250 * (a[:, 1:128]**2).sum(1)) > limit**2).sum())
    print(name, "keys that fail the test:", failed, "of", count)
