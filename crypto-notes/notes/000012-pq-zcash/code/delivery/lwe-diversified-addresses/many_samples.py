#!/usr/bin/env python3
"""Costs of two algorithms that use very many LWE samples, by their published formulas, beside the
core-SVP cost of the primal attack. All costs are log2 of operations, and samples are unlimited.

Coded-BKW: Theorem 1 of Guo, Johansson and Stankovski (CRYPTO 2015), with equations (7) to (11).
Arora-Ge with Groebner bases: Sections 5.6 and 6.5 of Albrecht, Player and Scott (ePrint 2015/046)."""
import os
import sys
from math import ceil, comb, e, erf, exp, floor, lgamma, log, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block


def bkw_cost(n, q, dev_e, dev_s, b, l, t1, lengths, ntest, ntop, var_set, gamma=1.2):
    """Theorem 1 for one choice of parameters. lengths[i-1] is the code length N_i."""
    t2, ntot, table, guesses = len(lengths), sum(lengths) + ntest, q ** b / 2, (2 * ceil(3 * dev_s) + 1) ** ntop
    var = 2 ** (t1 + t2) * dev_e ** 2 + gamma ** 2 * dev_s ** 2 * var_set * ntot
    bias = 4 * pi ** 2 * var / q ** 2  # the divergence from uniform is about exp(-bias) / ln 2 bits
    if bias > 650:
        return float('inf'), 0
    M = 4 * (log(guesses) + l * log(q)) * log(2) * exp(max(bias, 1))
    m = (t1 + t2) * table + M
    c = m * (n + 1) * ceil((n - t1 * b) / (b - 1))
    c += sum((n + 1 - i * b) * (m - i * table) for i in range(1, t1 + 1))
    c += sum(4 * (M + i * table) * N + (ntop + ntest + sum(lengths[:i])) * (M + (i - 1) * table)
             for i, N in enumerate(lengths, 1))
    c += M * ntop * guesses + 4 * M * ntest + guesses * q ** (l + 1) * ((l + 1) * log2(q) + 1)
    success = erf(3 / sqrt(2)) ** ntop * (1 - (gamma * exp((1 - gamma ** 2) / 2)) ** ntot)
    return log2(c / success), log2(m)


def code_lengths(q, b, var_set, t2, G):
    """N_i from var_set = 2^i G q^(2 (1 - b / N_i)), for as long as N_i exceeds b."""
    rates = [1 - log(var_set / 2 ** i / G, q) / 2 for i in range(1, t2 + 1)]
    return [b / r for r in rates if r < 1]


def bkw_integer(n, q, dev_e, dev_s):
    """The paper's setting: integer parameters, and quantizers with G = 1/12."""
    best = (float('inf'), 0)
    for b in range(2, int(640 / log2(q))):
        if b * log2(q) > best[0]:
            break
        for ntest in range(b, 6 * b):
            var_set = q ** (2 * (1 - (b - 1) / ntest)) / 12
            lengths = [floor(N) for N in code_lengths(q, b, var_set, 80, 1 / 12)]
            for t2 in range(len(lengths) + 1):
                t1, ntop = divmod(n - ntest - sum(lengths[:t2]), b)
                if t1 >= 0 and ntop <= 8:
                    best = min(best, bkw_cost(n, q, dev_e, dev_s, b, b - 1, t1, lengths[:t2], ntest, ntop, var_set))
    return best


def bkw_relaxed(n, q, dev_e, dev_s, G):
    """Real b and code lengths, no guessed positions, and quantizers of normalized second moment G."""
    best = (float('inf'), 0)
    for bits in range(40, 640):
        if bits > best[0]:
            break
        b = bits / log2(q)
        for t in range(1, ceil(2 * log2(q / dev_e)) + 6):
            def shape(ntest):
                var_set = G * q ** (2 * (1 - (b - 1) / ntest))
                lengths = code_lengths(q, b, var_set, t, G)
                return var_set, lengths, ntest + sum(lengths) + (t - len(lengths)) * b
            lo, hi = b - 1, float(n)
            for _ in range(30):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if shape(mid)[2] < n else (lo, mid)
            var_set, lengths, _ = shape(hi)
            best = min(best, bkw_cost(n, q, dev_e, dev_s, b, b - 1, t - len(lengths), lengths, hi, 0, var_set))
    return best


def log_monomials(n, support, d):
    """log2 of the number of monomials of degree at most d in n variables, of degree below support in each."""
    if not support:
        return (lgamma(n + d + 1) - lgamma(n + 1) - lgamma(d + 1)) / log(2)
    return log2(sum((-1) ** j * comb(n, j) * comb(n + d - j * support, n) for j in range(min(n, d // support) + 1)))


def arora_ge(n, dev_e, support, omega=2):
    """If m errors lie in [-t, t], they give m equations of degree d = 2t + 1, and the attack repeats until that is so.
    Linearization takes as many equations as monomials. Groebner bases take fewer, at a higher degree,
    and the floor charges them for only n equations, solved at degree d."""
    t, floor_cost = 1, (float('inf'), 0)
    while True:
        size, x = log_monomials(n, support, 2 * t + 1), (t + .5) / dev_e / sqrt(2)
        floor_cost = min(floor_cost, (omega * size - n * log2(erf(x)), t))
        if x > 1 and size <= (x * x + log(x * sqrt(pi))) / log(2):  # about one of the 2^size errors falls outside
            return (omega * size, t), floor_cost
        t += 1 + t // 200


print('Coded-BKW on instances of the paper, integer parameters (its figure in brackets)')
for n, q, dev, published in (128, 16411, 11.81, 84.5), (256, 65537, 25.53, 145.1), (512, 262147, 57.06, 287.6), \
        (256, 4099, 3.34, 123.8), (512, 4099, 2.90, 209.2):
    print(f'  n {n} q {q} deviation {dev}: {bkw_integer(n, q, dev, dev)[0]:.1f} ({published})')

# name, n, q, deviation of the error, of the secret, values that a secret coefficient takes (0: many)
for name, n, q, dev_e, dev_s, support in (
        ('L34 and L35, key', 768, 65537, 23, 23, 0),
        ('L24 and L25, key', 512, 65537, 29, 29, 0),
        ('L24a, key', 512, 32257, 19, 19, 0),
        ('category-256 set of diversified-kem.md', 1024, 2 ** 32, 2 ** 17.503, 4, 0),
        ('set of exact-linear-test.md', 2048, 2 ** 27, 3.19, sqrt(2 / 3), 3),
        ('the same at q = 63 * 2^21 + 1', 2048, 63 * 2 ** 21 + 1, 3.19, sqrt(2 / 3), 3),
        ('set of field-challenge-stateless-balance.md', 1152, 180990077, 32, 32, 0),
        ('roster rows of authority-balance-answer.md', 1024, 387420277, 128, 128, 0),
        ('lattice-building-blocks.md, sign-then-finish', 384, 15 * 2 ** 27 + 1, 2e5, 2e5, 0),
        ('the same, holders', 384, 15 * 2 ** 27 + 1, 2 ** 20 / sqrt(12), 2 ** 20 / sqrt(12), 0),
        ('the same, sums of 12 narrower samples', 384, 15 * 2 ** 27 + 1, 2e5 / sqrt(12), 2e5 / sqrt(12), 0)):
    print(name + f': n {n}, log2 q {log2(q):.1f}, deviations {dev_e:.4g} (error) and {dev_s:.3g} (secret)')
    if dev_e == dev_s:
        block = lwe_block(n, 6 * n, q, dev_e)
        print(f'  primal attack: block size {block}, core-SVP {core_svp(block):.0f}')
    whole, real, ideal = bkw_integer(n, q, dev_e, dev_s), bkw_relaxed(n, q, dev_e, dev_s, 1 / 12), bkw_relaxed(n, q, dev_e, dev_s, 1 / (2 * pi * e))
    print(f'  coded-BKW: {whole[0]:.0f} with 2^{whole[1]:.0f} samples; with real parameters {real[0]:.0f}; '
          f'and with ideal quantizers {ideal[0]:.0f}, on 2^{ideal[1]:.0f} samples')
    linear, least = arora_ge(n, dev_e, support)
    print(f'  Arora-Ge with omega = 2: linearization {linear[0]:.0f} at t {linear[1]}; floor for Groebner bases {least[0]:.0f} at t {least[1]}')
