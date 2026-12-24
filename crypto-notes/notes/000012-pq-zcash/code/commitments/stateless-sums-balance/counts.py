"""Bytes per party of Construction 3's closing proof by the formulas of Section F.4, compared with
the prototype's sizes.out, and of committed pads under the same proof system (Section G.4)."""
import os
import random
from math import ceil, log2

PARTIES = (2, 3, 5, 8, 16)


def sponge(bits):
    """Every call costs the same number of witness bits."""
    return lambda calls: calls * bits


def xoofff(calls):
    """Three states of 384 bits, and 32 bits for each block after the first."""
    return 3 * 384 + 32 * (calls - 1)


# generator: degree, output bits per block, witness bits for a given number of blocks
GENERATORS = {
    'SHAKE128, degree 16': (16, 1344, sponge(3 * 1600 + 256)),
    'SHAKE128, degree 32': (32, 1344, sponge(2 * 1600 + 256)),
    'TurboSHAKE128, degree 16': (16, 1344, sponge(1600 + 256)),
    'Xoofff, degree 8': (8, 384, xoofff),
    'BLAKE3, degree 4': (4, 512, sponge(56 * 4 * 32 - 512)),
}
PROTOTYPE = dict(zip(('S16-s', 'S32-s', 'T16-s', 'X8-s'), GENERATORS))
DEGREE_16 = ('SHAKE128, degree 16', 'TurboSHAKE128, degree 16')


def partial_sums(k, d):
    """Committed 64-bit words for adding k terms with the adder of Lemma F4 at degree d."""
    return (k - 2) // (d - 1)


def proof(witness, d, width=128, trees=11, nodes=103, digest=256):
    """Bytes of one proof with its iv, the witness padded to whole bytes.
    The field, the seeds, iv and the digits take 'width' bits each."""
    witness = 8 * ceil(witness / 8)
    return (trees * (witness + width * d + 16) + width * nodes + digest * trees + 2 * width + 32) // 8


def close_witness(d, rate, cost, k):
    blocks = ceil(768 / rate), ceil(192 * (k - 1) / rate)
    spare = sum(blocks) * rate - 768 - 192 * (k - 1)
    return 308 + sum(map(cost, blocks)) + 64 * (k - 1) + 64 * partial_sums(k, d), spare


def close(d, rate, cost, k):
    """A party's proof, z, spare bits and edges, and its share of the digest of the posts."""
    witness, spare = close_witness(d, rate, cost, k)
    return ceil(proof(witness, d) + 8 + ceil(spare / 8) + 20 * (k - 1) + 32 / k)


def pads(d, rate, cost, k):
    """One call opens the value and one opens each partner's 64-bit pad, each with a 256-bit salt.
    Every output block is public. The advert holds 256 bits of the first, and the two ends of an
    edge share each of the others."""
    witness = 308 + k * cost(1) + 320 * (k - 1) + 64 * partial_sums(k, d)
    return ceil(proof(witness, d) + 8 + (rate - 256) / 8 + (k - 1) * rate / 16)


def wide(d, rate, cost):
    """Two parties, with every 128-bit quantity doubled, 384-bit digests and 512 bits of capacity.
    The commitment fills one block of 1,088 bits, and the pad and mask take 320 bits of another."""
    witness = 564 + cost(2) + 2 * 256 + 64
    body = proof(witness, d, width=256, trees=22, nodes=218, digest=384)
    return body + 8 + (1088 - 320) // 8 + (8 + 32 + 32) // 2 + 48 // 2


def opened_nodes(trees, depth, rng):
    """Nodes that open all leaves but one per tree. Leaf b of tree t is leaf b * trees + t of one
    binary tree, stored as a heap."""
    leaves = trees << depth
    path = set()
    for t in range(trees):
        node = leaves - 1 + rng.getrandbits(depth) * trees + t
        while node not in path:
            path.add(node)
            node = max(node - 1, 0) // 2
    return sum(child not in path for n in path if n < leaves - 1 for child in (2 * n + 1, 2 * n + 2))


def kB(sizes):
    return ' '.join('%.1f' % ((x + 50) // 100 / 10) for x in sizes)


print('Construction 3, kB per party at k =', *PARTIES)
for name, g in GENERATORS.items():
    print('  %-25s' % name, kB(close(*g, k) for k in PARTIES))

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sizes.out')) as f:
    rows = [line.split() for line in f][1:]
same = [(int(r[2]), int(r[4])) == (close_witness(*GENERATORS[PROTOTYPE[r[0]]], int(r[1]))[0],
                                   close(*GENERATORS[PROTOTYPE[r[0]]], int(r[1]))) for r in rows]
print('  rows of sizes.out whose witness bits and bytes equal the formula: %d of %d' % (sum(same), len(same)))

print('Committed pads under the proof of F.1, kB per party at k =', *PARTIES)
for name in DEGREE_16:
    print('  %-25s' % name, kB(pads(*GENERATORS[name], k) for k in PARTIES))

print('AND gates in one call: SHAKE128 %d, TurboSHAKE128 %d' % (24 * 1600, 12 * 1600))
print('Bytes of all posts at k = 16:', 16 * 15 * (1568 + 24))
print('Bytes added by 256-bit keys and tree seeds: nodes %d, witness %d' % (103 * 16, 11 * 256 // 8))

print('Error 2^-256, bytes per party at k = 2')
for name in DEGREE_16:
    print('  %-25s' % name.replace('128', '256'), wide(*GENERATORS[name]))

rng = random.Random(1)
hits = sum(opened_nodes(11, 11, rng) <= 103 for _ in range(100000))
print('Challenges that 103 nodes open, of 100,000 samples: %d, or 2^%.1f' % (hits, log2(hits / 100000)))
