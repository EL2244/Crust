# Estimated size of the clue relation in the BLAKE3 wallet proof with the product lane, for q = 2^27 and one ring
# element of degree n = 2048.
# The unit, a block, is the room of one BLAKE3 call. H and the two oracles are costed as BLAKE3 with 32-byte outputs.
# The ring arithmetic is scaled from the ring check of ML-DSA-87 with a hidden matrix, which takes 178 blocks
# (Section H of notes/signing/product-lane-signature-proof.md).
from math import ceil, log2, sqrt

# Relative costs, for 256 coefficients: a radix-4 stage of a transform modulo an L-bit prime with unreduced outputs of L
# + 5 bits, an input of the given width, and a product of two hidden values.
stage = lambda L: 1.24 * (L + 5) / 28
inp = lambda bits: bits / 21.4
prod = lambda bits: 1.15 * bits / 23
mldsa = 16 * (4 * stage(23) + inp(20)) + 64 * prod(23)  # 16 transforms of degree 256, 8 x 8 products
scale = 178 / mldsa
# BLAKE3 hash of B bytes: blocks, parents, prefix
h3 = lambda B: ceil(B / 64) + max(0, ceil(B / 1024) - 1) + 1
n, lq, k, bu, bb, bbe = 2048, 27, 32, 18, 20, 21
# q is not a transform prime, so products are taken over the integers, modulo two primes of L bits each.
L = ceil((lq - 1 + log2(n) + 2) / 2)
quot = 2 * L - lq
c = n / 256
stages = ceil(log2(n) / 2)
# transforms of A, a_1, b, r and the sum; products r A, h a_1, r b
per_prime = 5 * c * stages * stage(L) + 3 * c * prod(L + 5)
small = 4 * stage(23) + inp(12) + c / 2  # h, and the block [h beta]
inputs = c * (3 * inp(lq) + inp(2) + inp(lq + 2 + quot) + inp(bb))
ring = scale * (2 * (per_prime + small) + inputs)
norms = n / 64 * 16 / 192 + 2 * n / 64 * 23 / 192 + 2  # ranges and Euclidean norms
xof = 3 * n * lq / 8
label = n * bb / 8 + 2 * k * bbe / 8 + 160
clue = n * bu / 8 + k + 64
# oracle outputs, label, hash of the clue, 12 short hashes
calls = ceil(xof / 32) + h3(label) + h3(clue) + 12
print(
    'hash calls %d, ring blocks %d (scale %.2f), norms %d, total %d blocks'
    % (calls, ring, scale, norms, calls + ring + norms)
)
print('proving time scaled from 284 ms at 1,461 blocks: %d ms' % (284 * (calls + ring + norms) / 1461))
