#!/usr/bin/env python3
"""Further prices for Section 8 of the page: larger groups of wires, other numbers L of ranks, and the other assumptions.

The groups of wires that bound T = 2^delta from below are, besides W of sizes.py:
  rt    the root of (X) over a witness that holds one input's cells, in every slot, at every position of U_2;
  eval  the direct circuit for Leaf under encryption, in one slot and one stage.
U_2 is counted by the wires of the secrets k alone, so every figure is a lower bound."""

from math import exp, floor, log2, sqrt

from sizes import FLOOR, block_size, lwe_block, modulus_bits
from lattice_size import shape  # on the path that sizes.py sets

COST = 0.292  # log2 of the cost of the primal attack, per unit of block size
HARD, TARGET = 2760, 624  # from sizes.out


def groups(lam, L, delta):
    w = modulus_bits(lam)
    kappa, n_s = (lam + 1) * w, lam * w
    lam_a = L * delta * kappa
    lam_b = 25 * L * L * lam_a
    w_b = modulus_bits(lam_b)
    kappa_a = (lam_a + 1) * modulus_bits(lam_a)
    secrets = matrices = cells = 0
    n = 1
    for _ in range(L):  # ranks L, ..., 1
        l = 1 + delta * kappa + n
        first = l * lam_b * w_b  # after the loop, the bits of S_1
        secrets += first
        matrices += l * (lam_b + l) * kappa_a * w_b
        n = lam_b * w_b + -(-l // (L * w_b)) * w_b + l
        cells += n
    return {
        'W': matrices,
        'rt': secrets * cells * kappa,
        'eval': secrets * first * n_s * 2**w * kappa,
        'cells': cells,
        'n1': n,
    }


def bounds(lam, L, group):
    delta = 1
    while True:  # the group grows with delta, so iterating from below gives the least delta that holds it
        r = groups(lam, L, delta)
        need = (r[group] - 1).bit_length()
        if need <= delta:
            break
        delta = need
    n_hash = 1 << r['n1'].bit_length()
    return delta, log2(r[group]), 1 + delta + log2(r['cells']), delta + log2(n_hash * (2 * log2(n_hash) + 1))


def resists(lam, w, b):
    """Whether block size b fails on 4 lambda samples modulo 2^w, by the test inside lwe_block."""
    m = 4 * lam
    return not any(
        sqrt(lam * b) <= exp(shape(2**w, k, lam, b)[2][lam + k - b]) for k in range(m, max(b - lam, 0), -(m // 256))
    )


def crossing(group, lo, hi):
    """The least multiple of 50 in (lo, hi] at which proof length times loss is below the cost of the attack."""

    def below(lam):
        _, _, proof, loss = bounds(lam, lam, group)
        return resists(lam, modulus_bits(lam), floor((proof + loss) / COST))

    assert below(hi) and not below(lo)
    while hi - lo > 50:
        mid = (lo + hi) // 100 * 50
        lo, hi = (lo, mid) if below(mid) else (mid, hi)
    return hi


def wheel_bits(lam):
    """log2 of the modulus of the wheel keys (Section 7)."""
    v, n_s = 1, lam * modulus_bits(lam)
    while 2**v < 8 * ((lam + 1) * v * n_s + 3) * (lam + 1) * v * 2 * lam:
        v += 1
    return v


def wheel_block(lam):
    return lwe_block(lam, 4 * lam, 2 ** wheel_bits(lam), sqrt(lam))


if __name__ == '__main__':
    print('lambda  L             group  delta  log2 group  log2 proof  log2 loss')
    cases = [(128, 'lambda', 128, g) for g in ('W', 'rt', 'eval')]
    for lam in 128, HARD:
        cases += [(lam, 'n_s', lam * modulus_bits(lam), 'W'), (lam, '3 lambda + 2', 3 * lam + 2, 'W')]
    for lam, name, L, group in cases:
        delta, size, proof, loss = bounds(lam, L, group)
        print(f'{lam:6}  {name:13} {group:5} {delta:6} {size:11.2f} {proof:11.2f} {loss:10.2f}')
    print()
    w = modulus_bits(HARD)
    print(f'samples of base LWE at lambda = {HARD}: 2^{log2((HARD + 1) * w * (3 + HARD * w * w)):.1f}')
    print(
        'block size from m samples:',
        *(f'{k} lambda {lwe_block(HARD, k * HARD, 2**w, sqrt(HARD))};' for k in (2, 4, 16)),
    )
    print(f'cost of block size {TARGET}: 2^{COST * TARGET:.1f}')
    print(
        'proof times loss falls below the cost of the attack near lambda =', crossing('W', 8600, 9000), '(W),', end=' '
    )
    print(crossing('eval', 13600, 14000), '(eval)')
    dim = max(n for n in range(1, HARD) if n * modulus_bits(n) <= HARD)
    b = block_size(dim)
    print(
        f"a uniform secret of {HARD} bits fits up to dimension {dim}: block size {'at most ' if b == FLOOR else ''}{b}"
    )
    lo, hi = 3400, 3720
    while hi - lo > 10:
        mid = (lo + hi) // 20 * 10
        lo, hi = (lo, mid) if resists(mid, wheel_bits(mid), TARGET - 1) else (mid, hi)
    print(f'wheel keys at lambda = {HARD}: modulus 2^{wheel_bits(HARD)}, block size {wheel_block(HARD)}')
    print(f'wheel keys reach block size {TARGET} near lambda = {hi}')
