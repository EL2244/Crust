#!/usr/bin/env python3
"""Sizes the baseline signature: the same proof with plain key rows and an empty system.

For Gaussian (G) and ternary (T) secrets it searches ranks, modulus, widths and rounding for the fewest bytes of key
plus proof, subject to core-SVP block sizes at least those of ML-DSA-65 and a rejection constant within 32.
It first prints the rejection constants and block sizes of the six sets of the scheme."""

import os, sys
from math import log, log2, sqrt, pi, e, exp, ceil
import numpy as np
from functools import lru_cache
from multiprocessing import Pool
from scipy.optimize import brentq
from scipy.linalg import toeplitz

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block, sis_block_l2, ANCHOR
from sets import d, Q, N2, SETS, BASE, SIGMA, SIGMA2, G_TERMS, lam_star, hint_law

roots = np.exp(1j * pi * (2 * np.arange(d) + 1) / d)
P = roots[None, :] ** np.arange(d)[:, None]
g2 = abs(sum(c * roots**i for i, c in G_TERMS)) ** 2
CAP = 32 / exp(4 * d * 2**-16) / (1 + 1e-9)
TAIL = 212 * log(2)  # failure 2^-212 for each norm bound of the link


def m_star(s0, entries):
    """Rejection constant at failure 2^-256; entries are (count, noise variance, mask width, word row)."""
    mean = g2 * (1 / s0**2 + sum(c * d * (v + w / 12) * (g2 if w else 1) / s**2 for c, v, s, w in entries))
    L = np.linalg.cholesky(toeplitz((P @ mean).real / d))
    w = abs((np.linalg.inv(L) * np.diag(L)[:, None]) @ P) ** 2 * g2
    lam = [v * w * (g2 if k else 1) / s**2 for c, v, s, k in entries]
    top = np.max([l.max(1) for l in lam], 0)
    best = np.full(d, np.inf)
    for f in np.linspace(0.3, 0.99, 36):
        t = f / (2 * top)
        u = (
            log(d)
            + 256 * log(2)
            - sum(c * np.log(1 - 2 * t[:, None] * l).sum(1) / 2 for (c, *_), l in zip(entries, lam))
        )
        u = w.mean(1) / s0**2 + u / t
        u += sum(c * d / (4 * v) * (l / (1 - 2 * t[:, None] * l)).max(1) for (c, v, s, k), l in zip(entries, lam) if k)
        best = np.minimum(best, u)
    err = 2 * sum(np.exp(-2 * pi**2 * j * j / best) for j in (1, 2, 3))
    return np.inf if err.max() >= 1 else float(np.prod((1 + err) / (1 - err)))


@lru_cache(None)
def b_s(law, n):
    if law == 'T':
        return ceil(100 * sqrt(n * d)) / 100
    return ceil(10 * SIGMA * sqrt(n * d) * brentq(lambda r: n * d * (log(r) + (1 - r * r) / 2) + TAIL, 1, 3)) / 10


@lru_cache(None)
def b_r(M, q, D):
    """Chernoff bound on the norm of noise plus a rounding error uniform within q/2D + 1/2."""
    a = q / D / 2 + 0.5
    x = (np.arange(400) + 0.5) / 400 * a
    best = np.inf
    for t in np.geomspace(0.02, 20, 120) / (a * a + SIGMA**2):
        k = 1 - 2 * t * SIGMA**2
        if k > 0.05:
            best = min(best, (M * d * (log(np.exp(t * x * x / k).mean()) - log(k) / 2) + TAIL) / t)
    return ceil(sqrt(best))


def derived(law, n, M, q, s0, sz, sy, D, m):
    """The norm bounds B and tau are 1.03 and 1.0625 times the typical norms. These ratios are read off the six sets
    of the scheme, so that both sides of the comparison have the same slack."""
    B, tau = ceil(103 * sqrt((n + M) * d)) / 100, ceil(106.25 * s0 * sqrt(d)) / 100
    sf = sqrt((sy / q) ** 2 + 1 / (12 * m * m) + d * s0**2 / (12 * D * D))
    bs, br = b_s(law, n), b_r(M, q, D)
    beta = 2 * B * max(sz, q * sf) + 2 * tau * sqrt(1 + d / 2 * (bs**2 + (br + sqrt(M * d) / 2) ** 2))
    p = hint_law(q, s0, D, m, sy)[1]
    H = lambda s: log2(s * sqrt(2 * pi * e))
    key = M * d * log2(D) / 8
    return (
        B,
        tau,
        sf,
        bs,
        br,
        beta,
        key,
        key + (d * H(s0) + n * d * H(sz) - M * d * (p * np.log2(p + 1e-300)).sum()) / 8,
    )


def lwe(law, n, M, q):
    """Primal block size; a ternary secret is rescaled to the noise width, which scales the volume of the lattice."""
    if law == 'G':
        return lwe_block(n * d, M * d, q, SIGMA)
    from lattice_size import delta

    nu = SIGMA / sqrt(2 / 3)
    for b in range(50, (n + M) * d):
        for k in range(max(b - n * d, 8), M * d + 1, 4):
            dim = n * d + k
            if SIGMA * sqrt(b) <= delta(b) ** (2 * b - dim - 1) * exp((k * log(q) + n * d * log(nu)) / dim):
                return b
    return 10**4


def prime_below(x):
    x = (int(x) - 5) // 8 * 8 + 5
    while any(x % p == 0 for p in range(3, int(sqrt(x)) + 1, 2)):
        x -= 8
    return x


def sis(n, M, q, beta):
    return (sis_block_l2(M * d, (n + 1 + M) * d, q, beta) or 10**4) if beta < q else 0


def search(law, n, M):
    lo, hi = 14.0, 24.0
    if lwe(law, n, M, 2**lo) < ANCHOR['lwe']['ML-DSA-65']:
        return None
    while hi - lo > 0.01:
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if lwe(law, n, M, 2**mid) >= ANCHOR['lwe']['ML-DSA-65'] else (lo, mid)
    vs, best = 2 * (SIGMA**2 if law == 'G' else 2 / 3), None
    for lq in sorted({lo, *[x for x in np.arange(16, 21, 0.5) if x < lo]}):
        q = prime_below(2**lq)
        a, b = 1.0, log2(q)
        while b - a > 0.002:
            c = (a + b) / 2
            a, b = (c, b) if sis(n, M, q, 2**c) >= ANCHOR['sis']['ML-DSA-65'] else (a, c)
        for s0 in (1.2, 1.3, 1.4, 1.5, 1.6):
            for ratio in (0.6, 0.8, 1, 1.3):
                key = (law, n, M, s0, ratio)
                if key not in WID:
                    f = (
                        lambda x: min(
                            m_star(s0, [(n, vs, x * sqrt(vs), 0), (M, 2 * SIGMA**2, x * ratio * SIGMA * sqrt(2), 0)]),
                            1e9,
                        )
                        - 0.995 * CAP
                    )
                    WID[key] = brentq(f, 20, 400, xtol=0.02) if f(400) < 0 else None
                if WID[key] is None:
                    continue
                sz, sy = ceil(10 * WID[key] * sqrt(vs)) / 10, ceil(WID[key] * ratio * SIGMA * sqrt(2))
                for D in np.geomspace(q / 60, q / 3, 40).astype(int):
                    B, tau, _, bs, br = derived(law, n, M, q, s0, sz, sy, D, 2)[:5]
                    room = (2**a - 2 * tau * sqrt(1 + d / 2 * (bs**2 + (br + sqrt(M * d) / 2) ** 2))) / (2 * B)
                    left = (room / q) ** 2 - (sy / q) ** 2 - d * s0**2 / (12 * D * D)
                    if room < sz or left <= 0:
                        continue
                    x = ceil(1 / sqrt(12 * left))
                    r = (derived(law, n, M, q, s0, sz, sy, D, x)[7], q, s0, sz, sy, int(D), x)
                    best = min(best, r) if best else r
    return best


WID = {}
if __name__ == '__main__':
    for (law, k), s in SETS.items():
        vs, vl = 2 * (SIGMA**2 if law == 'G' else 2 / 3), 2 * SIGMA**2 * lam_star(s['nl']) + SIGMA2**2
        en = [(s['n'], vs, s['sz'], 0), (s['M'] - 6, 2 * SIGMA**2, s['kp'][2], 0), (6, 2 * SIGMA**2, s['kw'][2], 1)]
        en += [(1, vl, s['rw'][2], 1), (2, vl, s['rp'][2], 0)] if k == 2 else [(s['nl'], vl, s['rw'][2], 1)]
        print('set', law, k, 'rejection constant %.1f, allowed %.2f' % (m_star(s['s0'], en), CAP))
    print('block sizes of ML-DSA-65: LWE %d, SIS %d' % (ANCHOR['lwe']['ML-DSA-65'], ANCHOR['sis']['ML-DSA-65']))
    samples = 32  # both instances offer more, but the primal formula has its optimum below this
    for law in 'GT':
        n = SETS[law, 2]['n']
        print(
            'first Module-LWE',
            law,
            'rank',
            n,
            'block size',
            lwe(law, n, samples, Q),
            '| one rank less:',
            lwe(law, n - 1, samples, Q),
        )
    print(
        'second Module-LWE rank',
        N2,
        'block size',
        lwe_block(N2 * d, samples * d, Q, SIGMA2),
        '| one rank less:',
        lwe_block((N2 - 1) * d, samples * d, Q, SIGMA2),
    )
    for (law, k), s in SETS.items():
        sf = max(s['kp'][3], s['kw'][3]) / 1e6
        beta = 2 * s['B'] * max(s['sz'], Q * sf) + 2 * s['tau'] * sqrt(
            1 + d / 2 * (s['bs'] ** 2 + (s['br'] + sqrt(s['M'] * d) / 2) ** 2)
        )
        block = sis(s['n'], s['M'], Q, beta)
        print(
            'Module-SIS',
            law,
            k,
            'beta/q %.4f' % (beta / Q),
            'block size',
            block,
            '| sqrt(Q eps_sis) at time 2Q is Q 2^%.2f' % ((1 - core_svp(block)) / 2),
        )
    if 'search' in sys.argv:
        grid = [(law, n, M) for law in 'GT' for n in range(6, 10) for M in range(6, 10)]
        for g, r in zip(grid, Pool().starmap(search, grid, 1)):
            print('%s n %d M %d' % g, 'none' if not r else 'bytes %.0f q %d s0 %.1f sz %.1f sy %d D %d m %d' % r)
    for law, s in BASE.items():
        n, M, q, (D, m, sy, sl) = s['n'], s['M'], s['q'], s['kp']
        B, tau, sf, bs, br, beta, key, tot = derived(law, n, M, q, s['s0'], s['sz'], sy, D, m)
        vs = 2 * (SIGMA**2 if law == 'G' else 2 / 3)
        print(
            'baseline',
            law,
            'q',
            q,
            'n',
            n,
            'M',
            M,
            'B',
            B,
            'tau',
            tau,
            '1e6 s_f %.2f' % (1e6 * sf),
            'b_s',
            bs,
            'b_r',
            br,
            'beta/q %.3f' % (beta / q),
            'key %.0f B, total %.0f B' % (key, tot),
        )
        print(
            '  listed values agree:',
            (B, tau, bs, br) == (s['B'], s['tau'], s['bs'], s['br']) and abs(sl / 1e6 / sf - 1) < 1e-4,
            '| q prime, 5 mod 8:',
            prime_below(q) == q,
            '| rejection constant %.1f' % m_star(s['s0'], [(n, vs, s['sz'], 0), (M, 2 * SIGMA**2, sy, 0)]),
        )
        print(
            '  LWE block size:',
            lwe(law, n, M, q),
            '| one rank less:',
            lwe(law, n - 1, M, q),
            '| SIS block size:',
            sis(n, M, q, beta),
            '| one row less:',
            sis(n, M - 1, q, beta),
        )
