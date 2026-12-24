#!/usr/bin/env python3
"""Parameters of the block fork (Theorem 5), with kappa0/N0 and delta at 2^-140, eta0 = 1/2 and kappa0 <= 1.52 e^(pi t).

The price is log2(|c| B / beta), at the best t. The bound T is set for a given rate of rejection,
estimated by treating the k d/2 embeddings of the challenges as independent continuous Gaussians.
The last column is the bound on eW over beta/|c|, which is about the norm of an honest W when there is no mask."""

import cmath, random
from math import comb, e, exp, log, log2, pi, sqrt

ERR = 140
# Degree, v^2, and (|c|^2, T) of the small challenges that the price is compared with.
RINGS = (
    (64, 1, (71, 15)),  # LaBRADOR's set (Beullens and Seiler, ePrint 2022/1341)
    (128, 1, (36, 14)),  # ternary of weight 36
    # conductor 243; ternary of weight 32, sampled at the end of this script
    (162, sqrt(3) / 2, (32, 13)),
)


def root(f, lo, hi):
    """The zero of a decreasing function."""
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return hi


def eta(c, d):
    x = (c * sqrt(2 * pi * e) * exp(-pi * c * c)) ** d
    return x / (1 - x)


def fork(d, v2, c0, k, t, rejected):
    log_n0 = ERR + log2(1.52) + pi * t / log(2)
    r = 2 ** (log_n0 / d)
    eta1, eta2 = eta(c0 * sqrt(r), d), eta(c0 * r, d)
    assert 1.5 * (1 + eta1) ** (k - 1) / (1 - eta2) ** k <= 1.52
    chi = root(lambda x: d / 2 * log2(x * x * exp(1 - x * x)) + k * log2((1 + eta2) / (1 - eta2)) + ERR, 1, 5)
    s = v2 * c0 * sqrt(d) * r
    c = s * sqrt(d / (2 * pi))
    T = c * sqrt(-log(1 - (1 - rejected) ** (2 / (k * d))))
    tau, g = sqrt(v2 * 2 * d / pi) * r, chi * sqrt(d / (2 * pi * t))
    price = log2(c * max(8 * T, tau * r * (2 + 2 * g)))
    return price, c, (t, chi, s, log_n0, tau, T, d * log2(sqrt(v2) / s) - log2(1 - eta2), log2(tau * g / chi))


for d, v2, (small2, small_T) in RINGS:
    c0, base = root(lambda c: eta(c, d) - 0.5, 0.4, 1), log2(8 * small_T * sqrt(small2))
    print('d = %d: c0 %.3f; price with small challenges %.1f' % (d, c0, base))
    for rejected in (0.39, 0.001):
        for k in (32, 1024):
            price, c, rest = min(fork(d, v2, c0, k, 2 ** (i / 100), rejected) for i in range(-400, 300))
            print(
                ' %g%% rejected, k = %d: price %.1f (+%.1f), answer +%.1f bits per coefficient; '
                % (100 * rejected, k, price, price - base, log2(c / sqrt(small2)))
                + 't %.2f, chi %.2f, s %.1f, log N0 %.1f, tau(N0) %.1f, T %.0f, log p0 %.0f, log(|eW| |c|/beta) %.1f'
                % rest
            )

# How many of the small challenges of conductor 243 meet their bound T.
d, _, (weight, T) = RINGS[-1]
powers = [[cmath.exp(2j * pi * a * i / 243) for i in range(d)] for a in range(1, 122) if a % 3]
rng, draws, kept = random.Random(1), 6000, 0
for _ in range(draws):
    c = [(i, rng.choice((-1, 1))) for i in rng.sample(range(d), weight)]
    kept += all(abs(sum(sign * z[i] for i, sign in c)) <= T for z in powers)
print(
    'conductor 243, weight %d: %.0f%% of %d draws meet T = %d, about 2^%.1f challenges'
    % (weight, 100 * kept / draws, draws, T, log2(comb(d, weight) * kept / draws) + weight)
)
