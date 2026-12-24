#!/usr/bin/env python3
"""The figures in Section G of "Extracting every leaf from a tree of lattice folds"."""

import os
import sys
from itertools import count
from math import factorial, log2, prod, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, sis_block_linf

N, LOG_Q, LOG_F, OMEGA, B = 64, 40, 160, 128, 7
RANK, LOG_W_LAT = 37, 192
NU_LINEAR = 27  # at most 2^27 linear constraints
DELTA = 2 * B + 1
MU = 5.0**-N
SHAPES = [[1024], [1024, 8], [1024] + 8 * [2]]  # slots at each level of merges
GROUP = 5  # sumcheck variables in one round of a leaf
# Cells of one BLAKE3 compression. A G step has four additions, each one linear constraint, with 32 output bits and
# 6 carry bits in all, and four XORs with 32 output and 32 helper bits. The output takes 256 further XORs.
BLAKE3_CELLS = 56 * (4 * 32 + 6 + 4 * 64) + 2 * 256
PAYMENT_CALLS = 681


def w_cf(K):
    """The work factor of a conflict: K + 1 prefixes under a leaf's 32-byte digest, or two under a merge's 64 bytes."""
    return 1 / (1 / (factorial(K + 1) ** (1 / (K + 1)) * 2.0 ** (256 * K / (K + 1))) + 2.0**-256.5)


def beta(u):
    return (DELTA**u - 1) // 2


def node_type(slots, w, reads, cell_norm, degree, split, K, work_bits, chi):
    """A type of the reference fold, with w columns per slot and one row constraint per cell of a row."""
    r = slots * w
    nu_row = (r * N - 1).bit_length()
    degrees = [max(sum(split) + nu_row, NU_LINEAR + 1)] + [v * (degree + 1) for v in split] + [0]
    return dict(
        n=slots,
        w=w,
        r=r,
        reads=reads,
        chi=chi,
        nu_row=nu_row,
        u=next(u for u in count(1) if r * OMEGA * cell_norm <= beta(u)),  # Lemma 9
        a=[K * 2.0**-g for g in work_bits],
        eps=[d * 2.0**-LOG_F for d in degrees],
    )  # Lemma 8


def tree(shape, grind, nu=10, K=31):
    g, h = (10, 18) if grind else (0, 0)
    types = [node_type(1, 8, 1, 1, 2, nu // GROUP * [GROUP], K, (nu // GROUP + 2) * [g], 1)]
    for slots in shape:
        w = types[-1]['u'] + types[-1]['reads']
        types.append(node_type(slots, w, 0, B, DELTA, nu * [1], 1, [h] + nu * [0] + [h], 2))
    return types


def constants(types):
    """Phi_0, f, f_h and epsilon* of Section A, for the selector "all". Every item has binding round 1, and no round is clear."""
    phi = f = 0
    for t in reversed(types):
        a, r = t['a'], t['r']
        f += max((4 * r + 2 * t['reads']) * phi, 2 * t['chi'] * r * a[-1] + (r + t['reads']) * a[0])
        phi = max(t['n'] * (t['w'] + 1) * phi, a[-1] * r)
    eps = max(sum(a * e for a, e in zip(t['a'], t['eps'])) + t['chi'] * t['r'] * MU * t['a'][-1] for t in types)
    return phi, f, f + max(sum(t['a']) for t in types), eps


def solver(reruns, Q, T, W):
    """Lemma 2."""
    return T / W + 2 * sqrt(reruns * Q * T / W)


def bits(consts, log_w_lat, supply=False, digests=True, K=31):
    """The largest b at which the bound of Theorem 1, or of Corollary 2, is at most 1."""
    phi, f, f_h, eps = consts

    def error(T):
        kappa = T * 2.0**-128 + 3 * T * T * 2.0**-256
        return (
            kappa
            + digests * T * T * 2.0**-257
            + T * eps
            + solver(f, T, T, 2.0**log_w_lat)
            + solver(f_h, T, T, w_cf(K))
            + supply * solver(phi, T, T, 2.0**128)
        )

    return max(b for b in range(200) if error(2.0**b) <= 1)


def print_bounds(nu, K):
    for grind in False, True:
        print('\nWith work bits' if grind else '\nWithout work bits')
        print('levels   leaves  Phi_0/leaves  log Phi_0  log f  extraction  supply  with no lattice term')
        for shape in SHAPES:
            c = constants(tree(shape, grind, nu, K))
            print(
                '%6d %8d %13.4g %10.1f %6.1f %11d %7d %21d'
                % (
                    len(shape),
                    prod(shape),
                    c[0] / prod(shape),
                    log2(c[0]),
                    log2(c[1]),
                    bits(c, LOG_W_LAT, K=K),
                    bits(c, LOG_W_LAT, True, K=K),
                    bits(c, 1000, K=K),
                )
            )


def print_sizes(nu):
    leaf, merge = tree([1024], False, nu)
    cells, field, commitment = N << nu, LOG_F / 8, RANK * N * LOG_Q / 8
    sizes = {
        'witness': leaf['r'] * cells / 8,
        'leaf commitments': (leaf['r'] + 1) * commitment,
        'leaf sumcheck': nu // GROUP * 4**GROUP * field,
        'leaf evaluations': leaf['r'] * N * field,
        'opening z': cells * log2(2 * leaf['r'] * OMEGA + 1) / 8,
        'read item': cells * log2(DELTA) / 8,
        'slot commitments': merge['w'] * commitment,
        'slot claim, without statement and visible data': len(leaf['a']) * 32 + (nu + N) * field + 2 * commitment,
        'slot evaluations': merge['w'] * N * field,
    }
    messages, slot = (sum(v for k, v in sizes.items() if k.startswith(p)) for p in ('leaf', 'slot'))
    sizes['upload'] = messages + sizes['opening z'] + sizes['read item']
    sizes['checked by the final proof'] = messages + slot
    print('\nSizes at rank %d and nu = %d, in kB' % (RANK, nu))
    for name, size in sizes.items():
        print('%6.1f  %s' % (size / 1000, name))
    print('room for %d BLAKE3 compressions of %d cells' % (leaf['r'] * cells // BLAKE3_CELLS, BLAKE3_CELLS))


def main():
    for shape in SHAPES:
        types = tree(shape, False)
        print(
            '%d levels: columns %s, digits %s, log SIS bound %.1f, log epsilon* %.1f'
            % (
                len(shape),
                [t['r'] for t in types],
                [t['u'] for t in types],
                log2(8 * OMEGA * max(beta(t['u']) for t in types)),
                log2(constants(types)[3]),
            )
        )
    print('log W_cf %.1f' % log2(w_cf(31)))
    print_bounds(10, 31)
    print(
        '\nBare witnesses: %d bits, supply %d' % tuple(bits((0, 0, 0, 0), LOG_W_LAT, s, False) for s in (False, True))
    )

    print()
    bound = 8 * OMEGA * beta(6)
    # The reduced part of the basis spans fewer than 6,144 columns here, so further columns do not help.
    b = sis_block_linf(RANK * N, 6144, 2**LOG_Q, bound)
    print('rank %d at max norm 2^%.1f: block size %d, classical core-SVP %.0f' % (RANK, log2(bound), b, core_svp(b)))

    print_sizes(10)

    print("\nWith K = 1 on a leaf's 32-byte digests: log W_cf %.1f" % log2(w_cf(1)))
    print_bounds(10, 1)

    nu = next(v for v in count(1) if 8 * N << v >= PAYMENT_CALLS * BLAKE3_CELLS)
    print('\nA payment of %d compressions needs nu = %d' % (PAYMENT_CALLS, nu))
    print_bounds(nu, 31)
    print_sizes(nu)


if __name__ == '__main__':
    main()
