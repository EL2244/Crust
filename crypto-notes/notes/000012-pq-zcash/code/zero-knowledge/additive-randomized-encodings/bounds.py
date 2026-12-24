#!/usr/bin/env python3
"""Sizes and distances of the page's tables, from their parameters, in exact rational arithmetic."""

from fractions import Fraction
from math import ceil, comb, isqrt, log2


def lg(x):
    """log2 of a positive rational of any size."""
    x = Fraction(x)
    return log2(x.numerator) - log2(x.denominator)


def root(x, digits=700):
    """A rational upper bound on the square root of x."""
    x = Fraction(x)
    return Fraction(isqrt((x.numerator << 2 * digits) // x.denominator) + 1, 1 << digits)


def collision(D, q):
    """pi(D, q): D uniform elements of a set of size q are not all distinct."""
    p = Fraction(1)
    for i in range(D):
        p *= 1 - Fraction(i) / q
    return 1 - p


def tail(N, p, t):
    """Pr[Bin(N, p) > t]."""
    return sum(comb(N, j) * p**j * (1 - p) ** (N - j) for j in range(t + 1, N + 1))


def chi2(N, s, q, M):
    """The middle bound on the divergence in Theorem 7."""
    return sum(comb(N, w) * Fraction(q - 1) ** (w - s) / Fraction(M) ** w for w in range(s + 1, N + 1))


def basic(kappa, D, d):
    """Theorem 4: bytes and distance."""
    q = 2**kappa
    return ceil((D + d * (D + 1)) * kappa / 8), collision(D, q) + root(Fraction(q - 1, comb(D, D // 2))) / 2


def packed(kappa, m, D, N, t, s):
    """Theorem 7 with Corollary 8, d = 1: bytes and distance."""
    assert N == 2 * m + t + s - 1 and N <= 2**kappa - (m == 1)
    q = 2**kappa
    return ceil(N * (2 * D + 1) * kappa / 8), tail(N, collision(D, q), t) + root(chi2(N, s, q, comb(D, D // 2))) / 2


# The k-party bounds hold for every field size q with 2^kappa (1 - 2^-40) < q - 1 < 2^kappa.
def low(kappa):
    return Fraction(2**kappa * (2**40 - 1), 2**40)


def packed_sum(k, kappa, t, s, n):
    """The theorem on packing for many parties, with m = d = 1: bytes, bound 1 at h = k - 1, bound 3."""
    N = t + s + 1
    tau = lambda M: root(chi2(N, s, 2**kappa + 1, M)) / 2
    later = [tau(comb(j * n, n)) for j in range(3, k + 1)]
    one = tau(Fraction(comb(2 * n, n), 2)) + sum(later[:-1]) if k > 2 else Fraction(0)
    three = tau(comb(2 * n, n)) + sum(later) + tail(N, comb(k * n, 2) / low(kappa), t)
    return ceil(N * (2 * k * n + 1) * kappa / 8), one, three


def sum_product(k, kappa, n):
    """Theorem 10: bytes, bound 1 at h = k - 1, bound 3."""
    tau = lambda j, c=1: root(Fraction(c * 2**kappa, comb(j * n, n))) / 2
    one = tau(2, 2) + sum(tau(j) for j in range(3, k)) if k > 2 else Fraction(0)
    three = sum(tau(j) for j in range(2, k + 1)) + comb(k * n, 2) / low(kappa)
    return ceil((2 * k * n + 1) * kappa / 8), one, three


def shuffle_term(w, W, shares):
    """The distance that the shuffle adds."""
    return W * root(Fraction(2 ** (w + 1), comb(2 * shares, shares))) / 2


TWO_PARTY = (  # task, target, basic (kappa, D, d), packed (kappa, m, D, N, t, s)
    ('bit transfer', 64, (79, 213, 1), (11, 1, 10, 43, 18, 24)),
    ('bit transfer', 128, (145, 407, 1), (11, 1, 10, 87, 37, 49)),
    ('two-party test', 128, (145, 407, 1), (11, 5, 10, 101, 39, 53)),
    ('two-party test', 256, (275, 793, 1), (11, 5, 10, 188, 78, 101)),
    ('128-bit transfer', 64, (79, 213, 2), (10, 13, 8, 109, 28, 56)),
    ('128-bit transfer', 128, (145, 407, 1), (10, 13, 8, 169, 51, 93)),
    ('256-bit transfer', 128, (145, 407, 2), (10, 26, 8, 222, 57, 114)),
    ('256-bit transfer', 256, (275, 793, 1), (10, 26, 8, 344, 105, 188)),
    ('OLE over GF(2^128)', 64, (128, 259, 1), (8, 16, 6, 181, 48, 102)),
    ('OLE over GF(2^128)', 128, (256, 515, 1), (8, 16, 7, 256, 95, 130)),
    ('OLE over GF(2^256)', 128, (256, 515, 1), (16, 16, 15, 86, 20, 35)),
    ('OLE over GF(2^256)', 256, (512, 1028, 1), (16, 16, 16, 123, 40, 52)),
)
SUM_TEST = (  # k, target, kappa, t, s, n
    (3, 64, 54, 1, 3, 26),
    (3, 128, 57, 2, 5, 29),
    (3, 256, 54, 6, 11, 27),
    (5, 64, 55, 1, 3, 26),
    (5, 128, 58, 2, 5, 29),
    (5, 256, 55, 6, 11, 27),
    (8, 64, 56, 1, 3, 26),
    (8, 128, 59, 2, 9, 20),
    (8, 256, 56, 6, 10, 29),
    (64, 64, 59, 1, 3, 27),
    (64, 128, 59, 3, 5, 30),
    (64, 256, 60, 6, 11, 28),
)
SUM_PRODUCT = (
    (3, 64, 80, 108),
    (3, 128, 146, 205),
    (3, 256, 276, 398),
    (5, 64, 82, 108),
    (5, 128, 148, 205),
    (5, 256, 278, 398),
    (8, 64, 83, 109),
    (8, 128, 149, 206),
    (8, 256, 279, 399),
    (64, 64, 89, 112),
    (64, 128, 155, 209),
    (64, 256, 285, 402),
)  # k, target, kappa, n
SHUFFLE = ((128, (11, 5, 10, 101, 39, 53), (48, 255, 162)), (256, (11, 5, 10, 188, 78, 101), (90, 253, 311)))


def main():
    print('Two parties: bytes and log2 distance, basic then packed')
    for task, target, b, p in TWO_PARTY:
        (bb, bd), (pb, pd) = basic(*b), packed(*p)
        assert bd <= Fraction(1, 2**target) and pd <= Fraction(1, 2**target)
        print(f'  {task:19} 2^-{target:<3}  {bb:7,} {lg(bd):8.2f} {str(b):15} {pb:6,} {lg(pd):8.2f} {p}')

    print('Sum test, k parties: bytes, log2 of bounds 1 and 3, (kappa, t, s, n)')
    for k, target, *p in SUM_TEST:
        size, one, three = packed_sum(k, *p)
        assert low(p[0]) >= k * 2**52 and max(one, three) <= Fraction(1, 2**target)
        print(f'  k {k:2} 2^-{target:<3} {size:9,} {lg(one):8.2f} {lg(three):8.2f} {tuple(p)}')

    print('Product test, k parties: bytes, log2 of bounds 1 and 3 of Theorem 10, (kappa, n)')
    for k, target, *p in SUM_PRODUCT:
        size, one, three = sum_product(k, *p)
        assert max(one, three) <= Fraction(1, 2**target)
        print(f'  k {k:2} 2^-{target:<3} {size:9,} {lg(one):8.2f} {lg(three):8.2f} {tuple(p)}')

    print('The budget of Theorem 7 at q = 256, D = 6, N = 181, s = 102')
    M = comb(6, 3)
    print(
        f'  M {M}, spent {181 * log2(1 + 255 / M):.1f} bits, supplied {102 * log2(255):.1f} bits, '
        f'expected blocks with a collision {float(181 * collision(6, 256)):.1f}'
    )

    print('Corollary 9 at q = 2^16, a = b = 10')
    q, M = 2**16, comb(20, 10)
    entropy = -(1 / 8) * log2(1 / 8) - (7 / 8) * log2(7 / 8)
    print(
        f'  M {M:,}, log2 chi^2 per block {log2(1 + (q - 1) / M) - log2(q - 1) / 8:.3f}, '
        f'binomial term per block {entropy:.3f} {log2(190 / q) / 8:.3f}, bits per OLE {4 * 41 * 16:,}, '
        f'padding factor {1024 / 51:.2f}, bytes at m = 1024 {4 * 41 * 16 * 1024 // 8:,}'
    )

    print('Randomness')
    for _, (kappa, m, D, N, t, s), _ in SHUFFLE:
        a, b = D - D // 2, D // 2
        first = m + (N - m) + t + 2 * a * N  # Gamma, the two sharings, roots and noise
        second = s + (2 * b - 1) * N  # the sharing, the free roots and noise
        print(
            f'  two-party test, N {N}: bytes {ceil(first * kappa / 8):,} (party 1), {ceil(second * kappa / 8):,} (party 2)'
        )
    p = 2**57 - 13
    print(f'  57 bits modulo 2^57 - 13: log2 distance from uniform {lg(Fraction(13 * (p - 13), 2**57 * p)):.1f}')

    print('Replay (Proposition 11): log2 of the probability that it fails')
    for _, (kappa, m, D, N, t, s), _ in SHUFFLE:
        print(f'  two-party test, N {N}: {lg(comb(N, m + t) * Fraction((D - D // 2)**2, 2**kappa)**(m + t)):.1f}')
    for k, target, kappa, t, s, n in SUM_TEST:
        print(
            f'  sum test, k {k}, 2^-{target}: {lg(comb(t + s + 1, t + 1) * (((k - 1) * n)**2 / low(kappa))**(t + 1)):.1f}'
        )

    print('Through a shuffle (Proposition 12), 8-bit tags')
    for target, (kappa, m, D, N, t, s), (w, W, shares) in SHUFFLE:
        bits = N * (D + 1) * kappa
        assert w * W >= bits and W <= 256 and N <= 256
        roots = N * (D // 2)
        plain = next(n for n in range(1, 999) if shuffle_term(64, 1, n) <= Fraction(1, 2**target))
        print(
            f'  2^-{target}: vector bits {bits:,}, (w, W, n) {w, W, shares}, added term {lg(shuffle_term(w, W, shares)):.2f}, '
            f'shares {W * shares:,}, bytes {ceil(W * shares * (w + 8) / 8):,}, '
            f'in whole bytes {W * shares * ceil((w + 8) / 8):,}'
        )
        print(
            f'         roots {roots}, bytes {roots * ceil((kappa + 8) / 8):,}; plain sum {plain} shares, {8 * plain:,} bytes'
        )

    print('Elementary bit transfer of Bitansky, Erabelli, Garg and Ishai: 4 tau words of w bits')
    for length, target in ((1, 128), (128, 128), (256, 256)):
        tau = target + 1 + ceil(log2(length))
        w = ceil(target + log2(4 * tau * length))
        print(f'  {length} bits, one by one, at 2^-{target}: tau {tau}, w {w}, bytes {length * 4 * tau * w // 8:,}')


if __name__ == '__main__':
    main()
