"""How often Acc refuses, when r, e, z and the low part are independent and uniform.

Caps on a coefficient: a union bound, from the exact distribution.
Caps on a count: Chernoff's bound, with the moment averaged over sampled (c, r, e).
"""

from fractions import Fraction
from math import comb, log2
import numpy as np

tau, beta, g, gamma2, W = 60, 120, 2**18, 261888, 2**13


def cap(bound, half, coefficients):
    """Bounds Pr[some |x + (ce)_i| > bound] for |x| <= half, taking the worst signs of c."""
    G = 2 * half + 1
    s = half + tau * W // 2 - bound - 1  # how far the sum may fall short of its maximum
    ways = lambda s: sum((-1) ** j * comb(tau, j) * comb(s - j * W + tau + 1, tau + 1) for j in range(s // W + 1))
    return float(2 * coefficients * Fraction(ways(s) - ways(s - G), G * W**tau))


rng = np.random.default_rng(1)
twist = np.exp(1j * np.pi * np.arange(256) / 256)


def products(rows, samples=3000):
    """|c v| for random challenges c and vectors v of 13-bit coefficients."""
    out = np.empty((samples, 256 * rows), np.float32)
    for i in range(samples):
        c = np.zeros(256)
        c[rng.choice(256, tau, replace=False)] = rng.choice([-1, 1], tau)
        v = rng.integers(-W // 2, W // 2, (rows, 256))
        out[i] = np.abs(np.fft.ifft(np.fft.fft(c * twist) * np.fft.fft(v * twist)) / twist).ravel()
    return out


def chernoff(p):
    """Given the product, coefficient i is counted independently with probability p[i]."""
    grid = np.arange(0.4, 1.3, 0.05)
    logs = [np.log1p(p * np.float32(np.expm1(s))).sum(axis=1, dtype=float) for s in grid]
    moments = np.array([np.logaddexp.reduce(x) - np.log(len(x)) for x in logs])
    return lambda most: float(np.exp((moments - grid * (most + 1)).min()))


hint = np.maximum(products(8) - beta, 0) / (2 * (gamma2 - beta) - 1)
outside = np.maximum(products(7) - beta, 0) / (2 * (g - beta) - 1)
counts = np.concatenate([(rng.random(hint.shape, np.float32) < hint).sum(axis=1) for _ in range(10)])
print(f"hints: mean {counts.mean():.1f}; more than 75 in {100*(counts > 75).mean():.1f}% of samples")
print(f"coefficients of z' outside 19 bits: mean {outside.sum(axis=1).mean():.1f}")

print("\nAll figures below are base-2 logarithms.")
u, many = cap(392960, gamma2 - beta - 1, 2048), chernoff(hint)
print(f"|u| > 392,960: {log2(u):.1f}")
for omega in (120, 136, 144, 160):
    print(f"omega {omega}: hints {log2(many(omega)):.1f}, in all {log2(u + many(omega)):.1f}")
z, out = cap(393215, g - beta - 1, 1792), chernoff(outside)(113)
print(
    f"C87S: |z'| > 393,215: {log2(z):.1f}, more than 113 outside: {log2(out):.1f}, in all {log2(z + out + u + many(120)):.1f}"
)
