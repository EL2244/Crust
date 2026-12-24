#!/usr/bin/env python3
"""Point masses for Lemma 7, bits for Theorems 8 and 16, and multicollision work factors, in Appendix B.
The output is in symbol_bits.out."""

from math import e, exp, floor, log2, pi, sqrt


def point_mass(s, k, d=256):
    """log2 mu for Gaussian challenges of width s. A point is the likeliest on its line if, in each of the
    d coefficients, a sum of k independent discrete Gaussians lies in (-k/2, k/2]. Its law is found by convolution."""
    cut = int(4 * s)
    total = [exp(-pi * (x / s) ** 2) for x in range(-cut, cut + 1)]
    total = [p / sum(total) for p in total]
    for _ in range(round(log2(k))):  # k is a power of two
        longer = [0.0] * (2 * len(total) - 1)
        for i, a in enumerate(total):
            if a > 1e-40:
                for j, b in enumerate(total):
                    longer[i + j] += a * b
        total = longer
    return d * log2(sum(total[k * cut + x] for x in range(1 - k // 2, k // 2 + 1)))


MASS = {(s, k): point_mass(s, k) for s in (12.9, 16.2) for k in (16, 64, 128, 256)}
for s in 12.9, 16.2:
    print('width', s, ' '.join('k=%d: log2 mu %.1f' % (k, MASS[s, k]) for k in (16, 64, 128, 256)))

# The merge of Theorem 16: length of the challenge, parent Gets for a solver, rounds, columns, columns of a child.
k, cN, R, r, w = 16, 14, 2, 4, 2
# Bad first challenges of that merge, with P = 2^130. A repeated class has mass 4 * 2^-147, which is less.
log_eps = log2((1 + 2**-11) * (1 + 2**-22) ** k) - 130
log_mu = log2(1 + 2**-11) + MASS[12.9, k]


def bits(f, log_work):
    """log2 of the Q = T at which 2 sqrt(f Q T / W) reaches 1."""
    return max(0, (log_work - log2(f)) / 2 - 1)


def path(L, lam, cN=cN):
    """(f, C, lambda) along one path, with x = 1 + Psi and m chosen level by level."""
    x, charge = 1, 0
    for _ in range(L):
        m = floor(1.68 * lam / x)
        if m < 6:
            return float('inf'), x, lam
        charge = max(charge, x * 2 * k * m)
        x *= 1 + 1.68 / (m - 2)
    return cN * charge + 2 * x * (cN + R + 1), x, lam


def tree(L, nodes, fan=2, cN=cN):
    """(f, C, lambda) for all nodes of a tree."""
    lam = (fan + e) * L + sqrt(e * fan * nodes * L)
    psi = nodes * e * fan / (lam - e * L)
    alpha = (fan + psi) / lam
    C = (1 + alpha) * (1 + psi)
    return cN * k * lam * (3.36 + 6 * alpha) + 2 * C * (cN + R + 1), C, lam


def nested(L, paths=1):
    """f in parts (a) and (c) of the forking theorem."""
    return paths * (4 * r * r * (1 + w) ** (L - 1) + 5 * r + R)


def show(name, choice, own, f_nested):
    """One column of the table. `own` is the choice for the merge alone, with cN = 10."""
    f, C, lam = choice
    print(
        '%s: lambda %.1f, log2 C %.1f, bits %.1f, nested %.1f, with 256-bit digests %.1f'
        % (name, lam, log2(C), bits(f, 186), bits(f_nested, 186), bits(f, 128))
    )
    zeta = log2(2.5 * (1.68 * lam + 3) ** 2) + log_mu  # alpha is at least 1 / lambda
    print(
        '    there log2 C Q eps %.1f, log2 C Q zeta %.1f; bits with cN = 10: %.1f'
        % (log2(C) + bits(f, 186) + log_eps, log2(C) + bits(f, 186) + zeta, bits(own[0], 186))
    )


def best(L, cN):
    return min(path(L, L * i / 200, cN) for i in range(160, 400))


for L in 16, 64, 1024:
    show('path of depth %d' % L, best(L, cN), best(L, 10), nested(L))
show('all 4,095 merges', tree(12, 4095), tree(12, 4095, cN=10), nested(12, 2**12))

for log_work in 186, 128:
    print(
        'nested, work 2^%d: depth 1 %.1f; depth 12, one path %.1f, all leaves %.1f'
        % (log_work, bits(nested(1), log_work), bits(nested(12), log_work), bits(nested(12, 2**12), log_work))
    )

print(
    'multicollisions on 256 bits:',
    ', '.join('log2 W_%d %.1f' % (j, log2(j / (2 * e)) + (256 * (j - 1) - 2) / j) for j in (12, 16)),
)
print(
    'the same with quantum queries, log2 of their order:',
    ', '.join('k=%d %.2f' % (j, 128 * (1 - 1 / (2**j - 1))) for j in (12, 16)),
)

# Larger witnesses, as square matrices over the ring: 256 k^2 coefficients, on a path of depth 64.
for k in 64, 128:
    f, C, lam = best(64, cN)
    zeta = log2(2.5 * (1.68 * lam + 3) ** 2) + log2(1 + 2**-11) + MASS[12.9, k]
    print(
        '2^%d coefficients: bits %.1f, there log2 C Q zeta %.1f'
        % (log2(256 * k * k), bits(f, 186), log2(C) + bits(f, 186) + zeta)
    )
# The least C zeta / mu over lambda. The largest m is floor(1.68 lambda), where Psi = 0.
choices = (path(64, i / 10) for i in range(1, 20000))
least = min(log2(C * 2.5 * floor(1.68 * lam) ** 2) for f, C, lam in choices if f < float('inf'))
print(
    '2^24 coefficients: C Q zeta reaches 1 by',
    ', '.join('log2 Q %.1f at width %.1f' % (-least - MASS[s, 256], s) for s in (12.9, 16.2)),
)
