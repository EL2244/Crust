#!/usr/bin/env python3
"""What lists save in bytes: a model of the scheme's size, minimised with and without lists.

The model counts tau exactly, and the signature as the entropy of Gaussian Z_1 and hint plus c, j and padding.
B and B_s follow from the widths by the pass rates of set 3. A design must have beta <= q/2, block sizes 638 for the
forgery and 624 for Module-LWE, the masking exponent h_2 of set 3, and a first term of 2^-150 in Lemma 11.
With lists, the mean of V_c, M and N_L are those of set 3. With one challenge, M solves E(rho - M)_+ = 2^-135
for a log-normal ratio with V_c at its mean, which favours the single challenge."""
import sys
from functools import lru_cache
from math import ceil, comb, e, exp, log2, sqrt
from multiprocessing import Pool
from scipy.optimize import brentq, differential_evolution, minimize_scalar
from scipy.special import gammaincinv, log_ndtr, logsumexp
from sets import *

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, shape_randomized, sis_block_l2

STOP, PAD, H2, KEYS = 0.0085, 8, 144.4, 51     # rate of ok; bytes of padding; h_2 of set 3; log2(2 N' / phi)


def hint_bits(x):
    """Entropy of a Gaussian of width x grid steps, on the grid, averaged over the offset."""
    j = np.arange(-40, 41)[None] - np.linspace(0, 1, 33)[:-1, None]
    p = np.exp(-j * j / (2 * x * x))
    t = p.sum(1)
    p /= t[:, None]
    return (t * -(p * np.log2(p + 1e-300)).sum(1)).sum() / t.sum()


def m0(x, n, bits=150):
    """Least M_0 for which the first term of Lemma 11 is 2^-bits, at sigma_2 = x grid steps."""
    ln = np.log(1 + sum(2 * exp(-2 * (pi * x * j) ** 2) * np.cos(2 * pi * j * np.arange(64) / 64) for j in (1, 2)))
    f = lambda g: (g * log(g) - (g + 1) * log(g + 1) + n * (logsumexp((g + 1) * ln) - log(64)) + bits * log(2)) / g
    return exp(minimize_scalar(f, bounds=(1, 1e5), method='bounded').fun)


def peak(d, l1, l2, v1, v2):
    """B_s: each of the d/2 pairs of roots is a sum of exponentials, fitted by a gamma law, and all pass with
    probability STOP. The factor 1.011 fits the tabled values."""
    mean, var = d * (l1 * v1 + l2 * v2), d * d * (l1 * v1 ** 2 + l2 * v2 ** 2)
    return 1.011 * sqrt(gammaincinv(mean * mean / var, STOP ** (2 / d)) * var / mean)


X = np.linspace(-1.5, 1.5, 301)
ORDER = np.arange(1.2, 2.001, 0.02)
W = np.where(abs(X) < .5, .75 - X * X, (1.5 - abs(X)) ** 2 / 2) ** ORDER[:, None]
ENT, VAR = -np.log2(W.sum(1) * 0.01) / (ORDER - 1), (W * X * X).sum(1) / W.sum(1)


def masking(d, k, l1, l2, q, s1, s2, a0, dl, nu):
    """h_nu of Theorem 3, with the sum of three uniforms taken as continuous and v_1 as the variance."""
    h1 = log2(a0) + ENT - np.log2(1 + ORDER * nu * k * a0 * a0 * VAR / s1 ** 2) / 2
    h2 = log2(dl / q) - np.log2(1 + ORDER * nu * k * (dl * dl - 1) / 12 / s2 ** 2) / 2
    return ((ORDER - 1) / ORDER * (d * (l1 * h1 + l2 * h2) - KEYS)).max()


@lru_cache(None)
def table(f, *a):
    g = np.linspace(*{hint_bits: (.4, 3), m0: (.5, 1), width: (1.05, 64)}[f], 400)
    return g, [f(x, *a) for x in g]


def size(d, k, l1, l2, q, s1, s2, a0, dl, J, NL, digest):
    """Bytes of tau, of the signature's entropy, and the norms B (2.9% over the mean) and B_s."""
    v1, v2 = (a0 * a0 - 1) / 4, (dl * dl - 1) / 12
    z1, z2 = sqrt(s1 ** 2 + k * v1), sqrt(s2 ** 2 + k * v2)
    sig = l1 * d * log2(z1 * sqrt(2 * pi * e)) + l2 * d * np.interp(z2 * J / q, *table(hint_bits)) + log2(comb(d, k)) + k + log2(NL)
    return l2 * d * log2(q / dl) / 8, sig / 8, 1.029 * sqrt(d * (l1 * z1 ** 2 + l2 * z2 ** 2)), peak(d, l1, l2, v1, v2)


def width(M):
    """The root of the mean of V_c at which one challenge loses 2^-135 with constant M."""
    lost = lambda r: logsumexp([log_ndtr(r / 2 - log(M) / r), log(M) + log_ndtr(-r / 2 - log(M) / r)], b=[1, -1]) + 135 * log(2)
    return brentq(lost, 2e-3, 3)


def design(x, d, k, l1, lk, l2, trials, lists):
    """x = (log q, share of V_c in block 1, log a_0, log Delta, sigma_2 in grid steps)."""
    q, a0, dl, M0 = exp(x[0]), exp(x[2]), exp(x[3]), np.interp(x[4], *table(m0, l2 * d))
    if lists:
        V, NL, over = k * weight(3) * SCALE, SETS[3][9], M0 * SETS[3][10] / trials
    else:
        V, NL, over = np.interp(trials / M0, *table(width)) ** 2, 1, 1.05 * M0 / trials
    s1, s2 = sqrt(k * d * lk / (x[1] * V)), sqrt(k * d * l2 / ((1 - x[1]) * V))
    J = x[4] * q / s2
    tau, sig, B, Bs = size(d, k, l1, l2, q, s1, s2, a0, dl, J, NL, 32)
    beta = B + sqrt(k) * Bs
    miss = [beta / (q / 2) - 1, log(beta / reach(l1, l2, q)), (H2 - masking(d, k, l1, l2, q, s1, s2, a0, dl, 2)) / 1000, over - 1]
    return tau + sig + PAD + 32, miss, (q, s1, s2, a0, dl, J, M0, B, Bs, beta)


def reach(l1, l2, q, d=128):
    """The norm that block size 637 reaches: anything shorter needs 638."""
    return exp(shape_randomized(q, d * l2, d * (l1 + 1), 637)[2][0])


def largest_q(lk, l2):
    """The largest modulus, up to e^15, at which Module-LWE needs block size 624."""
    lo, hi = 11, 15
    hard = lambda a: lwe_block(128 * lk, 128 * l2, round(exp(a)), 1.0) >= 624
    if not hard(lo):
        return None
    while hi - lo > 0.005:
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if hard(mid) else (lo, mid)
    return exp(lo)


def best(job):
    trials, lists, l1, l2, top = job
    out = [(lk, top[lk, l2]) for lk in range(8, l1 + 1) if top[lk, l2]]
    res = []
    for lk, qmax in out:
        def cost(x):
            b, miss, _ = design(x, 128, 32, l1, lk, l2, trials, lists)
            return b + 1e5 * sum(max(0, m) for m in miss)
        r = differential_evolution(cost, [(11, log(qmax)), (.3, .98), (3, 7), (4, 8.5), (.5, 1)], seed=1, tol=1e-7,
                                   maxiter=250, popsize=12, polish=False)
        b, miss, p = design(r.x, 128, 32, l1, lk, l2, trials, lists)
        if max(miss) < 1e-4:
            res.append((b, l1, lk, l2, p))
    return min(res, default=None)


if __name__ == '__main__':
    print('The model at the six sets: set; bytes of tau; entropy of the signature, fixed length; B, tabled; B_s, tabled')
    for i, (d, k, l1, lk, l2, q, w1, w2, J, NL, M, M0) in SETS.items():
        a0, dl, nu, B, Bs, sig, lam = MORE[i]
        t = size(d, k, l1, l2, q, (SCALE * w1) ** -.5, (SCALE * w2) ** -.5, a0, dl, J, NL, lam // 8)
        print(i, '|', ceil(l2 * d * log2(q // dl) / 8), '| %.0f %d | %.0f %d | %.0f %d' % (t[1], sig, t[2], B, t[3], Bs))
    print()
    print('Least size at cap 2: list; trials; bytes; l_1 l_k l_2; q sigma_1 sigma_2 a_0 Delta J M_0 B B_s; block size at beta')
    ranks = [(l1, l2) for l1 in (9, 10, 11, 12) for l2 in (7, 8, 9)]
    with Pool(4) as pool:
        pairs = [(lk, l2) for lk in range(8, 13) for l2 in (7, 8, 9)]
        top = dict(zip(pairs, pool.starmap(largest_q, pairs)))
        for trials, lists in ((6.75, True), (6.75, False), (16, False), (64, False)):
            r = min(x for x in pool.map(best, [(trials, lists, *a, top) for a in ranks]) if x)
            print(SETS[3][9] if lists else 1, '|', trials, '| %.0f | %d %d %d |' % r[:4], '%.0f %.0f %.0f %.0f %.0f %.0f %.2f %.0f %.0f' % r[4][:9],
                  '|', sis_block_l2(128 * r[3], 128 * (r[1] + r[3] + 1), round(r[4][0]), r[4][9]), flush=True)
