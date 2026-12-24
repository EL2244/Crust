#!/usr/bin/env python3
"""Core-SVP block sizes for LWE and SIS instances, by Appendix C of the CRYSTALS-Dilithium specification.

The profiles are the zones of its Section C.1. Their rounding, and the count of coordinates in the max-norm cost, are
those of the team's scripts, https://github.com/pq-crystals/security-estimates, so the printed block sizes come out.
A parameter set is sized by comparing its block size with those of ML-DSA-65 and ML-DSA-87.
For LWE only the primal attack is counted. lattice_prices.py adds the dual and hybrid attacks, and Table 2 of
note 000001's security/margins.md prices the standards under all of them.
Module structure is ignored: a rank-k module over degree n counts as dimension k*n.
Run without arguments to print the block sizes of the three ML-DSA sets."""

from math import pi, e, log, log2, sqrt, exp, erf, floor

ANCHOR = {'lwe': {'ML-DSA-65': 624, 'ML-DSA-87': 863}, 'sis': {'ML-DSA-65': 638, 'ML-DSA-87': 909}}


def delta(b):
    """Root Hermite factor of BKZ with block size b."""
    return ((pi * b) ** (1 / b) * b / (2 * pi * e)) ** (1 / (2 * b - 2))


def core_svp(b, quantum=False):
    """log2 cost of one sieve in dimension b."""
    return (0.265 if quantum else 0.292) * b


def shape(q, long, unit, b):
    """Log Gram-Schmidt lengths after BKZ-b on a basis of `long` q-vectors and `unit` unit vectors.
    They lie on a falling line, clipped to [0, log q] and placed so that their sum is the log volume.
    Returns (i, j, L): L[:i] are q-vectors and L[i:j] is the sloped zone."""
    d, s, top = long + unit, 2 * log(delta(b)), log(q)
    steps = floor(top / s)

    def deficit(start):
        """The log volume that is missing if the line first falls below log q at this index."""
        lo, hi = max(start, 0), min(start + steps, d)
        return (long - hi) * top + s * (hi - lo) * ((lo + hi + 1) / 2 - start)

    start = long - _least(lambda back: deficit(long - back) >= 0, 0, steps)
    i, rest = max(start, 0), deficit(start)
    j = min(i + steps, d)
    line = [max(0.0, top - (t + 1 - start) * s) + rest / (j - i) for t in range(i, j)]
    return i, j, i * [top] + line + (d - j) * [0.0]


def shape_randomized(q, long, unit, b):
    """The same after randomizing the basis, so that no q-vector is left in front."""
    d, s, vol = long + unit, 2 * log(delta(b)), long * log(q)
    w = min(d, int((sqrt(1 + 8 * vol / s) - 1) / 2))
    top = w * s + (vol - s * w * (w + 1) / 2) / w
    return 0, w, [top - t * s for t in range(w)] + (d - w) * [0.0]


def _least(ok, lo, hi):
    if not ok(hi):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if ok(mid) else (mid + 1, hi)
    return lo


def lwe_block(n, m, q, sigma):
    """Primal block size: secret dimension n, up to m samples, secret and error of deviation sigma."""

    def ok(b):
        return any(
            sigma * sqrt(b) <= exp(shape(q, k, n, b)[2][n + k - b]) for k in range(m, max(b - n, 0), -max(1, m // 256))
        )

    return _least(ok, 50, n + m - 1)


def sis_block_l2(h, w, q, bound):
    """Block size for a vector of Euclidean norm at most bound (< q) in the kernel of an h by w matrix."""
    return _least(lambda b: exp(shape_randomized(q, h, w - h, b)[2][0]) <= bound, 50, w)


def sis_block_linf(h, w, q, bound):
    """Block size of least total cost for a vector of max norm at most bound."""

    def cost(b):
        best = float('inf')
        for f in shape, shape_randomized:
            i, j, L = f(q, h, w - h, b)
            d = j - i + 1
            p = erf(bound * sqrt(d) / exp(L[i]) / sqrt(2))
            miss = -d * log2(p) - i * log2(min(1, 2 * bound / q))
            best = min(best, b * log2(1.5) / 2 + max(0, miss - b * log2(4 / 3) / 2))
        return best

    return min(range(50, w), key=cost)


def sis_rows(q, bound, b=ANCHOR['sis']['ML-DSA-65']):
    """Least row count h with bound <= 2^(2 sqrt(h log q log delta)), for a wide matrix."""
    return log2(bound) ** 2 / (4 * log2(q) * log2(delta(b)))


if __name__ == '__main__':
    q, blocks = 8380417, []
    for name, k, l, eta, tau, g1, g2 in (
        ('ML-DSA-44', 4, 4, 2, 39, 2**17, (q - 1) // 88),
        ('ML-DSA-65', 6, 5, 4, 49, 2**19, (q - 1) // 32),
        ('ML-DSA-87', 8, 7, 2, 60, 2**19, (q - 1) // 32),
    ):
        zeta = max(g1 - tau * eta, 2 * g2 + 1 + 2**12 * tau)
        blocks.append(sis_block_linf(256 * k, 256 * (k + l + 1), q, zeta))
        b = lwe_block(256 * l, 256 * k, q, sqrt(eta * (eta + 1) / 3))
        print(name, 'LWE', b, 'SIS', blocks[-1], '| LWE core-SVP %.0f quantum %.0f' % (core_svp(b), core_svp(b, True)))
    for b in blocks:
        print(
            'block',
            b,
            'delta %.5f' % delta(b),
            '1/(4 log delta) %.1f' % (1 / (4 * log2(delta(b)))),
            'core-SVP %.0f' % core_svp(b),
            'quantum %.0f' % core_svp(b, True),
        )
