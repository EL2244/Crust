#!/usr/bin/env python3
"""The figures of sections G to I, for d = 256 and a witness of 2^23 bits. Norms are kept as base-2 logarithms."""

import cmath
import random
import sys
from math import ceil, comb, e, log2, pi, sqrt

sys.dont_write_bytecode = True
from constants import D as DEG, OMEGA, Params, log_g

B0 = 11.5
SET_I = Params(7.5, 2**-9, 344, 1.67, 10.3), 10.3, [188, 193, 199, 204, 208, 212, 216, 220, 223, 226, 229]
SET_II = Params(17.5, 2**-7, 657, 1.95, 14), 14, [395, 405, 414, 423, 431, 438]


def kB(beta):
    """A commitment takes 60.8 (log2 beta)^2 bits at BKZ block size 638 (code/shared/lattice_size.py)."""
    return 60.8 * beta**2 / 8000


def show(beta):
    return '%.1f (%.1f kB)' % (beta, kB(beta))


def constant(b):
    """Bits of commitment per (log2 beta)^2 at BKZ block size b: one over 4 log2 of the root Hermite factor."""
    return (b - 1) / (2 * log2(b * (pi * b) ** (1 / b) / (2 * pi * e)))


def ball_MB(B, coefficients):
    """A vector coded as a point of the ball of radius 2^B."""
    return coefficients * (B + log2(2 * pi * e / coefficients) / 2) / 8e6


def heights(H0, ks):
    return [H0 + sum(ks[:j]) for j in range(len(ks) + 1)]


def tree(f, depth, ternary, block=32, params=SET_I):
    """The root bound B of Lemma 14 and the bound beta of Theorem 5, with the term that attains it."""
    P, Gamma, ks = params
    H, step = heights(17, ks), log2(P.tau * sqrt(1.1 * f))
    B = B0 + (log2(35.2 * f) / 2 if ternary else step) + (depth - 1) * step

    def terms(factor, r, last):
        return [
            (log2(2 * factor) + B - j * log2(P.rho) + log_g(block) + r * H[j] / DEG, 'g(%dH_%d)' % (r, j))
            for j in range(1, last + 1)
        ]

    last = depth - 1 if ternary else depth
    found = [(log2(5.2 * Gamma * P.tau) + B, 'root')] + terms(5.2 * P.L, 3, last - 1) + terms(2, 2, last)
    return (B,) + max(found + (terms(8 * sqrt(32), 4, last) if ternary else []))


def two_runs(f, depth):
    alpha, zeta = 0, B0 + depth * log2(27.5 * f) / 2
    for _ in range(depth):
        alpha, zeta = log2(19.8) + 2 * alpha, 1 + alpha + zeta
    return 1 + alpha + zeta


def projections(f, depth):
    """Two runs from an integral vector at every level: the root witness, or an input certified to sqrt(337/30) B_j."""
    step = log2(27.5 * f) / 2
    return log2(8 * 9.9) + B0 + max(depth * step, (depth - 1) * step + log2(337 / 30) / 2)


def repetition(f, depth):
    return 1 + B0 + depth * log2(2 * 163 * sqrt(1.1 * 15 * f))


def fixed_tree(f, depth):
    return log2(16 * 9.9**2) + B0 + depth * log2(9.9 * f)


def pass_rate(weight, bound, trials):
    """The share of sampled ternary challenges whose operator norm is at most the bound."""
    rng = random.Random(1)
    roots = [cmath.exp(1j * pi * k / DEG) for k in range(2 * DEG)]
    passed = 0
    for _ in range(trials):
        c = [k + DEG * rng.getrandbits(1) for k in rng.sample(range(DEG), weight)]
        passed += all(abs(sum([roots[k * v % (2 * DEG)] for k in c])) <= bound for v in range(1, DEG, 2))
    return passed / trials


def bulletproofs(mu, T0, C, L1, M1, H):
    """The bound beta of Theorem 3(a)."""
    return max(
        5 + 4 * log2(M1) + (mu - 1 - j) * log2(L1) + T0 + j * log2(C) + log_g(32) + 4 * H[j] / DEG for j in range(mu)
    )


def log_theta(mu, tau):
    """The least Theta of Lemma 11 with completeness error 2^-128, over integers r."""
    return min(((r + 1) * log2(r + 1) + (1 / tau**2 - r) * log2(e) + 128 / mu) / (2 * r) for r in range(1, 200))


if __name__ == '__main__':
    P, _, KS = SET_I
    print('Trees in Set I: log2 beta (commitment)')
    for f, depth in (2, 2), (2, 3), (2, 6), (2, 11), (16, 3), (64, 2):
        B, beta, _ = tree(f, depth, True)
        print(
            '  f %d, D %d: ternary log2 B %.1f, %s, or %.1f and %.1f at slide blocks 64 and 256; Gaussian %s;'
            % (
                f,
                depth,
                B,
                show(beta),
                tree(f, depth, True, 64)[1],
                tree(f, depth, True, 256)[1],
                show(tree(f, depth, False)[1]),
            )
        )
        print('      two runs %s; projections %s' % (show(two_runs(f, depth)), show(projections(f, depth))))
    print('  f 4096, D 1: two runs %s' % show(two_runs(4096, 1)))
    for ternary in False, True:
        loss, term = max((t[1] - t[0], t[2]) for t in (tree(2, depth, ternary) for depth in range(1, 12)))
        print(
            '  %s, D <= 11: log2 (beta / B) at most %.2f, from %s' % ('ternary' if ternary else 'Gaussian', loss, term)
        )
    print('  root witness of the ternary tree with f 2, as a point of the ball of radius B; all its fresh witnesses')
    for depth in range(1, 7):
        print('    D %d: %.1f MB; %.1f MB' % (depth, ball_MB(tree(2, depth, True)[0], 2**23), 2 ** (23 + depth) / 8e6))

    rate = pass_rate(25, 9.9, 40000)
    print(
        'Ternary challenges: log2 count %.1f at weight 32; at weight 25, one in %.1f of 40000 has op <= 9.9, leaving %.1f'
        % (log2(comb(DEG, 32)) + 32, 1 / rate, log2(comb(DEG, 25) * rate) + 25)
    )
    print('Sketched alternatives, f 2')
    for depth in 2, 3, 4, 5, 6, 11:
        print(
            '  D %2d: repetition %.0f kB, against %.0f for two runs and %.1f for ternary heights; fixed tree %s'
            % (
                depth,
                15 * kB(repetition(2, depth)),
                kB(two_runs(2, depth)),
                kB(tree(2, depth, True)[1]),
                show(fixed_tree(2, depth)),
            )
        )

    print("Errors and runs of Theorem 5, per query, with kappa' = 2^-131.8")
    cost = 0.292 * 638
    for f, depth in (2, 2), (2, 3), (2, 6), (2, 11), (16, 3):
        N = sum(f**j for j in range(1, depth + 1))
        runs = log2(3 * N * 3**depth)
        print(
            '  f %d, D %d: N %d, log2 error %.1f, log2 runs %.1f; runs Q^2 = 2^%.1f at log2 Q %.1f'
            % (f, depth, N, log2(N) - 131.8, runs, cost, (cost - runs) / 2)
        )
    print('  Bulletproofs, mu 10: 4^mu Q^2 = 2^%.1f at log2 Q %.1f' % (cost, (cost - 20) / 2))
    block = ceil((log2(3 * 126 * 3**6) + 2 * (131.8 - log2(126))) / 0.292)
    print(
        '  f 2, D 6, up to error 1: block size %d, constant %.1f against %.1f, commitments %.0f%% longer'
        % (block, constant(block), constant(638), 100 * (constant(block) / constant(638) - 1))
    )
    B, beta, _ = tree(16, 3, True)
    print('The ternary tree with f 16, D 3: log2 beta %.2f' % beta)
    for n in 12, 13, 14:
        print('  rank %d: log2 q %.2f' % (n, 8000 * kB(beta) / (n * DEG)))
    commitment, value = 13 * DEG * 55 // 8, 3 * DEG * 55 // 8
    print(
        '  commitment %d bytes, %d hash calls; all commitments %.0f MB; all values %.0f MB'
        % (commitment, ceil(commitment / 64), 4368 * commitment / 1e6, 4368 * value / 1e6)
    )
    print('  root witness %.1f MB at log2 B %.1f' % (ball_MB(B, 2**23), B))
    rows, degree, maps, field = 24, 2, 3, 3 * 54.85
    rounds, eps = rows + 15 + 8 + 2, log2(1 + max(rows, degree, 8)) - field
    sent = rows * (degree + 2) + 16 * maps + 3 * (15 + 8)
    print(
        '  Lemma 13 for R1CS with 2^%d rows, |E| = q^3: %d rounds, log2 eps_r %.1f, log2 (273 eps_r) %.1f;'
        % (rows, rounds, eps, eps + log2(273))
    )
    print(
        '    per merge %d elements of E (%.1f kB) and 16 values (%.1f kB)'
        % (sent, sent * 3 * 55 / 8000, 16 * value / 1000)
    )
    print('Gaussian trees in Set II')
    for f, depth in (2, 2), (2, 3), (2, 6), (16, 3):
        print('  f %d, D %d: %s' % (f, depth, show(tree(f, depth, False, params=SET_II)[1])))

    print('Gaussian Bulletproofs; the last message is coded as a point of the ball of radius B')
    L1 = sqrt(1 + P.L**2)
    for mu in 5, 8, 10:
        B, coefficients = B0 + mu * (log_theta(mu, P.tau) + log2(P.tau)), 2 ** (23 - mu)
        beta = bulletproofs(mu, B + 1, 16, L1, 2 * L1, heights(17, KS))
        proof = 2 * mu * kB(beta) / 1000 + ball_MB(B, coefficients)
        print('  mu %2d: log2 B %.1f, log2 beta %.1f, proof %.2f MB' % (mu, B, beta, proof))

    b, omega, ks = 2**18.54, 2.78, []
    for _ in range(10):
        k = ks[-1] if ks else 180
        while omega / OMEGA * P.kappa(sum(ks) + k, k) > 2**-132:
            k += 1
        ks.append(k)
    print('Uniform Bulletproofs: drops %s, log2 kappa_B %.2f' % (ks, log2(2**-132 + 3 * omega * 2**-138)))
    for mu in 5, 8, 10:
        B = 8 + (15 - mu) / 2 + mu * log2(b + 1)
        print('  mu %2d: log2 beta %.1f' % (mu, bulletproofs(mu, B, (2 * b + 2) / P.rho, b + 1, b + 1, heights(0, ks))))
    print(
        'Repetitions for error 2^-128 at mu 10, from (2 mu + 1) / (2d + 1) each: %d'
        % ceil(128 / log2((2 * DEG + 1) / 21))
    )
