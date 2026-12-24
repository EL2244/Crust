#!/usr/bin/env python3
"""The numbers of Sections B.4, D and G.2 of the page on four limits on rerandomizing."""

from fractions import Fraction
from math import e, floor, log, log2, pi, sqrt

BITS = 8 * 10**6  # 1 MB
BLOCK = 638  # SIS block size of ML-DSA-65, and the least dimension allowed
C, D = 2, 1 / 8


def root_hermite(b):
    return ((pi * b) ** (1 / b) * b / (2 * pi * e)) ** (1 / (2 * b - 2))


LOG_DELTA = log2(root_hermite(BLOCK))


def constants(F, W):
    """w and Phi of Lemma 5. Proposition 2 has the same constants at F = 0."""
    w = log(2 * C * W / D)
    return w, 18 * (F + 2 * w + 2)


def use_block(b):
    global BLOCK, LOG_DELTA
    BLOCK, LOG_DELTA = b, log2(root_hermite(b))


def log_growth(M, F, W):
    """log2 of the least growth that Theorem 1(a) allows in dimension M, or 0 if none is forced."""
    w, phi = constants(F, W)
    return max(0.0, log2((M - 14 * w) / phi) / 2)


def fixed(F, W):
    """Most hops over all fixed dimensions M >= BLOCK, and the best M. None if unbounded."""
    if log_growth(BLOCK, F, W) == 0:
        return None
    hops, M = max((min(M * LOG_DELTA, BITS / M) / log_growth(M, F, W), M) for M in range(BLOCK, 200000))
    return floor(hops), M


def growing(F, W):
    """Most hops if each level takes the least dimension that its slack allows."""
    if log_growth(BLOCK, F, W) == 0:
        return None
    hops, slack = 0, 0.0  # slack is log2 of the product of the growths so far
    while True:
        M = max(BLOCK, -floor(-slack / LOG_DELTA))
        slack += log_growth(M, F, W)
        if max(BLOCK, -floor(-slack / LOG_DELTA)) * slack > BITS:
            return hops
        hops += 1


def affine():
    w, phi = constants(0, 1)
    print(f'Theorem 1 at F = 0, W = 1, C = 2, d = 1/8: w = {w:.2f}, Phi = {phi:.0f}')
    print(f'first case of (a) forces g > 1 only from r_0 = {floor(14 * w + 4 * phi) + 1}')
    M = sqrt(BITS / LOG_DELTA)
    print(f'delta_0 = {2 ** LOG_DELTA:.5f}; the two limits meet at M = {M:.0f}, k log g <= {M * LOG_DELTA:.1f}')
    print('\n F  log2 W      w    Phi  hops, fixed M  best M  growth there  hops, growing M')
    for F, lw in [(0, 0), (0, 0.5), (20, 0), (21, 0), (22, 0), (23, 0), (24, 0), (0, 10), (0, 12), (0, 13)]:
        w, phi = constants(F, 2**lw)
        row = fixed(F, 2**lw)
        if row is None:
            print(f'{F:2} {lw:7} {w:6.2f} {phi:6.1f}  vacuous: 14 w + Phi = {14 * w + phi:.1f} > {BLOCK}')
            continue
        hops, M = row
        print(
            f'{F:2} {lw:7} {w:6.2f} {phi:6.1f} {hops:14} {M:7} {2 ** log_growth(M, F, 2 ** lw):13.3f}'
            f' {growing(F, 2 ** lw):16}'
        )


def small_errors():
    M = sqrt(BITS / LOG_DELTA)
    room, extra = M * LOG_DELTA, log2(M / (2 * pi)) / 2
    print(f'\nThe theorem asks for eps <= d^2 / (8 W) = 2^{log2(D * D / 8):.0f} / W')
    print(f'Added Gaussian noise costs log(1/eps) + {extra:.1f} bits a hop')
    for bits in (9, 40, 128):
        print(f'eps = 2^-{bits}: {floor(room / (bits + extra))} hops')
    alpha = sqrt(2 * 128 * log(2))  # a Gaussian tail of 2^-128, so that the density ratio stays near e
    print(f'Rejection at eps = 2^-128, W about e: g = {alpha:.1f} sqrt(M), {floor(room / log2(alpha * sqrt(M)))} hops')


def block_sizes():
    print('\nblock  core-SVP bits  F = 0: fixed, growing  F = 20: fixed, growing  vacuous from F')
    for b in (423, 638, 909):
        use_block(b)
        pair = lambda F: f'{fixed(F, 1)[0]}, {growing(F, 1)}' if fixed(F, 1) else 'vacuous'
        void = next(F for F in range(100) if log_growth(b, F, 1) == 0)
        print(f'{b:5} {0.292 * b:14.0f} {pair(0):>22} {pair(20):>23} {void:15}')
    use_block(638)


def weights(delta, p):
    D = 1
    for _ in range(p - 1):
        D = delta * D + 1
    return D


def polynomial():
    print('\nExample modulo 101, value 91 x')
    value = lambda x: 91 * x % 101
    print(
        f'noise of +10: {value(10)}, of +9: {value(9)}; total noise of 10 x (+9), 9 x (-10): '
        f'{10 * value(9) - 9 * value(10)}'
    )
    print(f'5 x (+9), 4 x (-10): x = {5 * 9 - 4 * 10}, value {value(5)}')
    reach = Fraction(10 + 9, 2)
    print(
        f'box around 0: |x| <= {floor(reach)}, values {sorted(value(x) for x in range(-floor(reach), floor(reach) + 1))}'
    )
    print(f'h = 2^13, D = 2: room for h^2 = 2^{13 * 2} is enough; the bound 5 h^2 / 8 is 2^{log2(5 * 2 ** 26 / 8):.1f}')
    print(f'h = 2^14, quadratic moves, p = 4: D = {weights(2, 4)}, h^D = 2^{14 * weights(2, 4)}')


def width():
    print("\nTheorem 4: lambda' / log(2 a_0 + 1) - 2")
    for lam, a in [(64, 12), (64, 24), (128, 24)]:
        print(f"lambda' = {lam}, a_0 = 2^{a}: {lam / log2(2 ** (a + 1) + 1) - 2:.2f}")
    print(f"lambda = 128, lambda' = 64: c_1 T_0 <= 2^{128 - 64 - 1}, block sizes up to {floor(63 / 0.292)}")
    print(f'tau < 1/240 and a_0 = 2^24: q / B > 2^{log2(240 * 2 ** 24 - 1):.1f}')


def nesting():
    k, q, nu = 2**10, 2**40, 128
    per_block = nu - log2(q + 1) - 1
    lam = nu + 2 + 2 * 40  # nu = eps_U + 2 nu_1 and nu_1 = q^2 2^-lambda
    print(
        f'\nTheorem 5(c) at k = 2^10, q = 2^40, nu = 2^-{nu}: 2 nu_1 = nu / 2 at lambda = {lam}, '
        f'{per_block:.0f} bits per block'
    )
    for H in (0, 1, 40):
        blocks = k + 1 if H == 0 else (k + 1) // (H + 2)
        print(f'H = {H}: {blocks} blocks, {blocks * per_block / 8000:.3f} kB')
    for lq in (20, 40, 42):
        cap = max(0, 128 - 3 * lq - 2)
        print(f'lambda = 128, q = 2^{lq}: at most {cap} bits per block, {(k + 1) * cap / 8000:.2f} kB at H = 0')
    print(f'tiered scheme with witnesses, H = 0, lambda = {lam}: {(k + 1) * 2 * lam / 8000:.0f} kB')


if __name__ == '__main__':
    affine()
    small_errors()
    block_sizes()
    polynomial()
    width()
    nesting()
