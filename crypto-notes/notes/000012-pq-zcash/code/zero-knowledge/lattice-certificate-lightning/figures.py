#!/usr/bin/env python3
"""The figures of Section I: the bound of Theorem 2(a), and the size that the walk asks of a commitment."""

from math import e, log2, pi, sqrt

# Assumed error levels.
mu = eps_m = eps_unlink = 2.0**-128
eps_2 = 2.0**-127
phi, t, lam = 0.5, 128, 192
m_min, m_prime_max = 2**9, 2**31

delta_T = 2 * sqrt(2 * eps_unlink)  # Lemmas 1 and 2, with exact states of the randomness
log_nu = 2 - (3 * m_min + 5 * lam) / 2 * log2(e)  # Lemma 5
nu_prime = m_prime_max * 2.0**-lam + 2.0 ** (-0.49 * m_min)  # Theorem 2(a)
print(f"delta_T = 2^{log2(delta_T):.1f}, nu <= 2^{log_nu:.1f}, nu' <= about 2^{log2(nu_prime):.1f}")

for j1, j2 in (1, 1), (700, 1):
    eta = 2 * t * (j1 + j2) * delta_T + 2.0**log_nu
    forge = sqrt(t * eps_2) + (1 - phi) ** (t / 2)
    bound = mu + nu_prime + (eta + sqrt(eps_m + forge**2)) ** 2
    print(f"j1 = {j1:3}, j2 = {j2}: eta^2 = 2^{2 * log2(eta):.2f}, bound = 2^{log2(bound):.2f}")
print(f"eta^2 / ((j1 + j2)^2 * distance) = 2^{log2((2 * t * delta_T) ** 2 / eps_unlink):.1f}")


def reject(j1, nv=1):  # Theorem 1, with the start states of Lemma 2
    return mu + nu_prime + 2 * t * (delta_T / 2 + 2 * nv * j1 * delta_T + nv * 2.0 ** (2 * log_nu))


for j1 in 1, 700:
    more = reject(j1, 2) - reject(j1)
    print(f"j1 = {j1:3}: first verification fails 2^{log2(reject(j1)):.2f}, each further one adds 2^{log2(more):.2f}")

commitment_bits = 8 * 10**6
print(f"key for a commitment of 1 MB: at least {2 * commitment_bits ** 2 / 8e12:.0f} TB")

b = 638  # BKZ block size
hermite = ((pi * b) ** (1 / b) * b / (2 * pi * e)) ** (1 / (2 * b - 2))
c = 1 / (4 * log2(hermite))
print(f"block size {b}: root Hermite factor {hermite:.5f}, commitment of {c:.1f} g^2 bits")
for name, exponent in ("classical", 0.292), ("quantum", 0.265):
    g = round(exponent * b)
    print(f"{name} core-SVP cost 2^{g}: {c * g * g / 8e6:.2f} MB")
    print(f"  two LWE instances, as in the planted key: {2 * c * g * g / 8e6:.2f} MB")

# The counts of moves in Theorem 2(a) when nk and n'k are each the classical size above.
nk = c * round(0.292 * b) ** 2
m, m1 = 2 * nk, 4 * nk + 2 * lam
root = sqrt(m + m1)
X1, X2 = 28 * (m + lam) * sqrt(1 + m * m1), m1**1.5
print(f"j1 covers length 2^{log2(X1):.2f}; j1 <= 700 needs beta >= 2^{log2(X1 / 700):.2f}")
print(f"2 sqrt(m') = 2^{log2(2 * root):.2f}")
for name, per_length in ("beta = 2 sqrt(m')", 1 / root), ("beta = sqrt(m')", 2 / root), ("smaller beta", root):
    j1, j2 = X1 * per_length, X2 * per_length
    eta = 2 * t * (j1 + j2) * delta_T
    bound = mu + nu_prime + (eta + sqrt(eps_m + forge**2)) ** 2
    print(
        f"{name}: j1 = 2^{log2(j1):.2f}, eta = 2^{log2(eta):.2f}, bound = 2^{log2(bound):.2f}, "
        f"verification fails 2^{log2(reject(j1)):.2f}, t j1 = 2^{log2(t * j1):.2f}, 2t j1 = 2^{log2(2 * t * j1):.2f}"
    )
