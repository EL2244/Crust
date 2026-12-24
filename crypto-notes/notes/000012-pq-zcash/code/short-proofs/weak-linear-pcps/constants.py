#!/usr/bin/env python3
"""The constants of Lemma A and Theorems 2 and 3."""

from math import acosh, log, log2, sqrt, tanh

print("Lemma A and Theorem 2, at delta^2 = 0.05")
alpha = acosh(1 / sqrt(0.05))
print(f"  alpha {alpha:.4f}, slope {alpha * tanh(alpha):.4f}, gap between inverse levels {2 / alpha:.4f}")
print(f"  runs times m: test {2 * alpha:.3f}, sampler {2 * alpha * sqrt(2.124):.3f}")
print(f"  integrand: {2 * 2.124 / 0.95:.3f}, {2 / 0.95**2:.3f}, {1 / 0.95:.4f}")


def integral(fn, m0):
    """Integral of fn from m0 to 1, with its argument rounded down to a level."""
    total, top, L = 0, 1, 1
    while top > m0:
        m = tanh(alpha / L)
        total += (top - max(m, m0)) * fn(m)
        top, L = m, L + 2
    return total


print("The integrated bound (stated with 4.3, 4.7 and 14.3)")
for bits in (20, 28, 36):
    root = 2 ** (-bits / 2)
    m0 = 2.12 * root
    I = log(1 / m0) + 2
    print(
        f"  eps_L = 2^-{bits}: {(m0 + integral(lambda m: 4.5 * root**2 / m**2, m0)) / root:.3f},"
        f" {integral(lambda m: 1.053 * (4.4 / m + 4), m0) / I:.3f},"
        f" {integral(lambda m: 2.22 * (6.4 / m + 4), m0) / I:.3f}"
    )

print("Theorem 3")
chernoff = lambda mean, k: (k - mean + k * log(mean / k)) / log(2)
print(f"  at most 93 runs at mean 125: {2 ** chernoff(125, 93):.3f}")
print(
    f"  at least 93 at mean 125/8: 2^{chernoff(125 / 8, 93):.1f};"
    f" over all centers 2^{chernoff(125 / 8, 93) + log2(126):.1f}/eps',"
    f" 2^{chernoff(125 / 8, 93) + log2(125) + 56:.1f} at eps' = 2^-56"
)
for floor in (56, 80):
    print(
        f"  integrated from 2^-{floor} at S = 126: 2^{log2(1.12 * 126 * 125 * floor * log(2)):.1f} runs,"
        f" 2^{log2(1.12 * 126 * 125**2 / 2) + floor:.1f} comparisons"
    )
