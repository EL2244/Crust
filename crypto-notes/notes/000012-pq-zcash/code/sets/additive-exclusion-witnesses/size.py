# Estimated sizes and work for the additive witness.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared'))
from lattice_size import ANCHOR, sis_block_l2
from math import ceil, log2

T = 2**13
tau = 13
N = 1e8
D = 272
Dp = 256
L = 445
width = 4096  # key length and modulus of the PRF of Deo et al., ePrint 2024/665
# The depths below are typical values for random nullifiers.
dense = ceil(log2(N))  # 27: below this depth a level of the tree has about N nonzero nodes
path = dense + 1  # 28: nonzero levels on the path to an absent nullifier
stored = ceil(log2(N * T))  # 40: roughly, nonzero levels on the longest of T such paths
# g = 2^lg, q = g^k >= 16 * l2 bound; b = bits of 2 beta, b2 = bits of 2 beta sqrt(2m).
# r is the least multiple of 64 whose core-SVP block size reaches that of ML-DSA-65.
lg = 9
target = ANCHOR['sis']['ML-DSA-65']


def dimension(k, extra):
    """Least r for q = g^k, with beta multiplied by 2^extra; returns r, m, b and the block size."""
    for r in range(256, 8192, 64):
        m = r * k
        b = log2(T + 1) + log2(m) + 2 * lg + extra
        b2 = b + 0.5 * log2(2 * m)
        block = sis_block_l2(r, 2 * m, 2 ** (lg * k), 2**b2)
        if block >= target:
            break
    assert block >= target and lg * k >= b2 + 4
    return r, m, b, block


k = 7
r, m, b, block = dimension(k, 0)
n = 2 * (tau + Dp + D * L)
vec = m * b / 8
lab = r * lg * k / 8  # vectors in the witness; bytes per vector; bytes per label
prog = L * width * r * 4 * m * m  # multiplications to label every state of one program
keep = 2 * stored * L * vec
print('g 2^%d q 2^%d r %d; SIS block size %d, against %d for ML-DSA-65' % (lg, lg * k, r, block, target))
print('vectors %d of %.0f kB; witness %.1f GB; stored %.1f GB' % (n, vec / 1e3, n * vec / 1e9, keep / 1e9))
# The owner downloads one sibling label per nonzero level, and one digest.
print('owner, per epoch: download %.2f MB, multiplications %.1e' % ((path + 1) * lab / 1e6, path * prog))
print(
    'validators: matrices %.0f GB, rebuild %.1e, tree %.1e multiplications'
    % (D * lab * 2 * m / 1e9, D * prog, (D - dense) * N * r * 2 * m)
)
# A Merkle opening for absence is two paths of 27 hashes of 32 bytes, rounded up to 2 kB.
print(
    'Merkle openings: %.0f MB for T epochs; as large as the stored witness after %.1e epochs'
    % (T * 2e3 / 1e6, keep / 2e3)
)
# One of 2^kappa keys hits one of M notes in one of T epochs with probability at most M T 2^(kappa - D).
print('one note, 128-bit seeds: D %d, probability 2^%d' % (D, tau + 128 - D))
Dm = ceil(log2(N * T) + tau + 256 + 128)
print('NT notes, 256-bit seeds: D %d, witness %.1f GB' % (Dm, 2 * (tau + Dp + Dm * L) * vec / 1e9))
# Theorem 2(ii) multiplies beta by N.
k2 = 10
r2, m2, bits2, block2 = dimension(k2, log2(N))
print('multisets: q 2^%d r %d; SIS block size %d; witness %.1f GB' % (lg * k2, r2, block2, n * m2 * bits2 / 8 / 1e9))
