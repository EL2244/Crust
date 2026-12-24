"""Figures of Section 11 at scale: more claim slots, the depth of merging, and the terms for extraction and signing."""

from math import ceil, log, log2
import re

counts = open('circuit/counts.out').read()
# class 0, no signature: 92 calls a slot; one call for each four words of the record's pad and each eight words of the
# public input
calls = lambda k: 53 + 92 * k + ceil((6 + k) / 4) + 1 + ceil((20 + k) / 8)
for k in (3, 4):
    assert 'none, %d claim slots, 1 outputs: calls in classes 0 to 3 [%d,' % (k, calls(k)) in counts
print('claim slots, bytes, calls', [(k, 195 + 8 * (k - 3), calls(k)) for k in (3, 4, 16, 128, 1024)])

# one step for 16 proofs, steps for 8 merges up to the block, and two last steps
m16, m8, *last = [int(x) / 1e3 for x in re.findall(r'prove (\d+) ms', open('circuit/merge.out').read())]
levels = 1 + ceil(log(3.75e6 / 16, 8))
print(
    'a block of 3.75 million: %d levels, depth %d, one path %.1f s'
    % (levels, levels + len(last), m16 + (levels - 1) * m8 + sum(last))
)


# a prover's queries in its trees and grinding, counted as in short-proofs/blake3-leaf-proof/bounds.py
def queries(shape):
    _, nr, _, _, ns, _, _, *levels = map(int, shape.split(','))
    total = 0
    for i in range(0, len(levels), 4):
        k, d, t, g = levels[i : i + 4]
        words = nr + 3 + ns if i == 0 else 3 << k
        leaf = 1 + max(0, ceil((words - 12) / 8))
        nodes = sum(4 * t << (d - 3 * j) for j in range(1, d // 3 + 1)) + t * (2 ** (d % 3) - 1)
        total += (t << d) * leaf + nodes + 2**g
    return total


q = [queries(s) for s in re.findall(r'shape ([\d,]+\d),', open('circuit/bench.out').read())]
print('queries of one prover: %d to %d' % (min(q), max(q)))

# P1, N = 2^45: the provers' queries times 2^-128, and one classical extraction error for each proof and each of the
# N/14 merges
merged = lambda x: 2**45 * 15 / 14 * (2 ** (x - 128) + 2 ** (2 * x + 1 - 256))
lo, hi = 45 + log2(min(q)), 45 + log2(max(q))
print('all provers: 2^%.2f to 2^%.2f queries' % (lo, hi))
print('extraction: floor 2^%.2f to 2^%.2f' % (lo - 128, hi - 128))
print('extraction through merges: floor 2^%.2f to 2^%.2f' % (log2(merged(lo)), log2(merged(hi))))
print('extraction through merges: reaches 1 at 2^%.1f' % max(x / 100 for x in range(12800) if merged(x / 100) <= 1))

# Theorem 6 of the hypertree signature: U keys, 88-bit identifiers, 2^74.2 nodes a key
for u in (30, 45):
    print('signature, 2^%d keys: beta 2^%.1f, mu-bar %.3f' % (u, 2 * u + 74.2 - 88 - 127, 1 + 2.0 ** (2 * u - 89)))
