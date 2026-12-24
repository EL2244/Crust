# Sizes of the sum that splits, and core-SVP block sizes of its Module-LWE instances.
import os, random, sys
from collections import defaultdict
from math import ceil, comb, log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import ANCHOR, lwe_block

d, r0, L, beta = 256, 1, 29, 1  # ring degree, rows of B_0, tag digits, norm bound
sigma = sqrt(2 / 3)  # uniform ternary secrets and errors
N, a, t = 2**10, 194, 389  # signers; a one-time key has t commitments and signs with a of them


def modulus(bound):
    """Least prime q >= g^2 with q = 5 mod 8, for sums of at most `bound` atoms."""
    q = (2 * bound * beta + 1) ** 2
    while not (q % 8 == 5 and all(q % i for i in range(3, int(sqrt(q)) + 1, 2))):
        q += 1
    return q


def block(r, q):
    return lwe_block(r * d, (r0 + L * r) * d, q, sigma)


def subsets(n):
    """Least l >= 2 with binom(l, l // 2) >= n."""
    return next(l for l in range(2, 99) if comb(l, l // 2) >= n)


def semi_regular(m, n):
    """Degree of the first non-positive coefficient of (1 - z^3)^m / (1 - z)^n: m cubic equations in n unknowns."""
    coefficient = lambda D: sum((-1) ** j * comb(m, j) * comb(n + D - 3 * j - 1, n - 1) for j in range(D // 3 + 1))
    return next(D for D in range(3, 9999) if coefficient(D) <= 0)


def squares(size):
    """The sum of rho (rho - 1) over the nodes of Split, for `size` random tags; rho counts a node's parts."""
    parts = defaultdict(int)
    for _ in range(size):
        parts[random.randrange(2 * d)] += 1
    return len(parts) * (len(parts) - 1) + sum(squares(x) for x in parts.values() if x > 1)


print(f"target block size {ANCHOR['lwe']['ML-DSA-65']} (ML-DSA-65), tags of {L * log2(2 * d):.0f} bits")
for bound, r in (2**10, 6), (2**20, 11), (a * N, 10):
    q, n = modulus(bound), r * d
    w = ceil(log2(q))
    s, commitment = n * log2(2 * bound * beta + 1), (r0 + L * r) * d * w / 8
    print(f'atoms {bound}: q {q} ({w} bits), rank {r}, sum {ceil(s / 8)} bytes, commitment {commitment:.0f} bytes')
    assert block(r, q) >= ANCHOR['lwe']['ML-DSA-65'] > block(r - 1, q)
    print(f'  block size {block(r, q)}, and {block(r - 1, q)} at rank {r - 1}')
    print('  log2 of the bound in (U): %.0f' % (n * log2(4 * beta + 1) + r0 * d * log2((4 * beta + 1) / q)))
    # Arora-Ge: one cubic equation for each sample, and one for each ternary coefficient of the secret.
    m = (r0 + L * r) * d + n
    D = semi_regular(m, n)
    print(f'  Arora-Ge: 2^{log2(m):.1f} cubic equations, 2^{log2(comb(n + 3, 3)):.1f} monomials of degree at most 3')
    print(f'    if semi-regular: degree {D}, 2^{2 * log2(comb(n + D, D)):.0f} operations at linear algebra exponent 2')

# The one-time signature uses the last set, and a 384-bit digest selects a of the t commitments.
assert comb(t, a) >= 2**384 > comb(t - 1, (t - 1) // 2)
print(f'one-time signature for {N} signers, log2 binom({t}, {a}) = {log2(comb(t, a)):.1f}')
print(f'  public key {t * commitment / 1e6:.1f} MB, parameters {r * commitment / 1e6:.1f} MB')
print(
    f'  a verification reads {a * N * commitment / 1e9:.1f} GB and takes {a * N - 1 + (L + 1) * a * N} matrix products'
)
# Step 3 makes rho (rho - 1) additions at a node, and the solver of split_merge.py 1.5 times as many operations.
# A division by X^u - X^v counts as one: a recurrence along the cycles of X^(u - v) does it in time linear in d.
random.seed(1)
print(f'  steps 3 and 4 done directly, random tags: {2.5 * squares(a * N) / 1e6:.0f} million vector operations')
print(f'  {N} listed signatures: ML-DSA-65 {N * 3309 / 1e6:.2f} MB, Falcon-512 {N * 666 / 1e6:.2f} MB')

print("Theorem 2 at that aggregate size: s'/N")
for e in 10, 12, 13, 20, 21:
    print(f'  N = 2^{e}: l = {subsets(2 ** e)}, {subsets(2 ** e) * s / 2 ** e:.1f} bits per signer')

print('Theorem 4, merges of all pairs: least N > 13 nu (k log2(2 N b) + 2)')
for k, nu in (r, 2), (r, d), (r * d, 1):
    least = 1
    while least <= 13 * nu * (k * log2(2 * least * k) + 2):
        least = int(13 * nu * (k * log2(2 * least * k) + 2)) + 1
    print(f'  k = b = {k}, nu = {nu}: N = {least}')

# The example after Lemma 10 of notes/signing/additive-multisig-split-bounds.md: the least N with s' = l s <= N, one bit
# of w for each slot.
s = 80000 * 8
l = next(l for l in range(2, 99) if subsets(l * s) <= l)
print(f'Lemma 10 for aggregates of 80 kB: l = {l}, N = {l * s} = 2^{log2(l * s):.2f}')
