# Counts for Section S7, on the short set (N = 3328) and the fast set (N = 1024).
import random
from math import comb, log2

# cells in a row; combinations and rows in the degree test; words in a column
K, ETA, ROWS, WORDS = 8, 5, 18, 23
# columns, opened columns, bytes, hash calls to sign on average and at most and, in the circuit of S4, to check one
# and two signatures
SETS = (('short', 3328, 15, 7146, 19100, 2**25, 235, 449), ('fast', 1024, 20, 7775, 5400, 2**24, 264, 507))

for name, N, l, size, sign, most, one, two in SETS:
    print(name)
    print('  plain leaves need more than %d signers for each corrupt one' % (N // K))
    # Two uniform l-sets cover fewer than d + 1 = l + k columns if they share more than l - k.
    miss = sum(comb(l, i) * comb(N - l, l - i) for i in range(l - K + 1, l + 1)) / comb(N, l)
    print('  two runs miss the key with probability 2^%.1f' % log2(miss))
    # Theorem S7.1 with no setup queries and the queries of one signature in a run.
    runs = 12 * sign * (sign + 1)
    print('  Theorem S7.1: %.2g = 2^%.1f runs for probability 2^%.1f' % (runs, log2(runs), -log2(12 * sign)))
    # Two members each hash a pad and a digest for every column, and the digests lengthen each leaf by one block.
    both = sign + N * (2 * (-(-WORDS // 8) + 1) + 1)
    runs = 12 * both * (both + 1)
    print('  two members: %d queries, %.2g runs for probability 2^%.1f' % (both, runs, -log2(12 * both)))
    # With every search at the end of its range (nonces.out of aes-proof-signature).
    runs = 12 * most * (most + 1)
    print('  full nonce ranges: 2^%.1f runs for probability 2^%.1f' % (log2(runs), -log2(12 * most)))
    print('  key list of two: %d bytes, %d hash calls' % (2 * size, two))
    for f in (1, 2):
        parts = comb(2 * f + 1, f)
        # In an opened column each part costs its pad and its digest, and the digests lengthen the leaf.
        more = parts * (-(-WORDS // 8) + 1) + -(-(WORDS + 4 * parts) // 8) - -(-WORDS // 8)
        print(
            '  quorum, f = %d: %d parts, %d bytes (%d with 32-byte seeds), %d hash calls'
            % (f, parts, size + 32 + 16 * l * parts, size + 32 + 32 * l * parts, one + l * more)
        )
    print('  first round: %d bytes for each part' % (N * (8 * WORDS + 32)))
    view = 3 * N * (8 * WORDS + 32)
    print('  view at f = 1: %d bytes, %d in 19 rounds, %d hash calls to read' % (view, 19 * view, view // 64))
    print('  seeds: %d bytes for each part, %d for the %d parts at f = 5' % (16 * l, 16 * l * comb(11, 5), comb(11, 5)))

# The shared products: four groups of gates, a grid of 7 * 3^5 points for each, two bytes for a point.
# At the 128 gates of a group the product is C, which the wires already give.
print('key file: %d bytes of products' % (4 * (7 * 243 - 128) * 2))


# Answers R = mask + Gamma P on one table. Subtracting the first answer cancels the masks, and leaves
# ETA equations in the ROWS rows for each further answer, with a uniform Hankel matrix over F_(2^64).
def mul(a, b):
    r = 0
    while b:
        r ^= a * (b & -b)
        b &= b - 1
    while r >> 64:
        h = r >> 64
        r = (r & (2**64 - 1)) ^ h ^ h << 1 ^ h << 3 ^ h << 4
    return r


def rank(M):
    n = 0
    for c in range(len(M[0])):
        p = next((i for i in range(n, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[n], M[p] = M[p], M[n]
        for i in range(n + 1, len(M)):
            M[i] = [mul(M[n][c], x) ^ mul(M[i][c], y) for x, y in zip(M[i], M[n])]
        n += 1
    return n


random.seed(1)
for answers in (4, 5):
    ranks = []
    for _ in range(5):
        M = []
        for _ in range(answers - 1):
            G = [random.getrandbits(64) for _ in range(ROWS + ETA - 1)]
            M += [G[e : e + ROWS] for e in range(ETA)]
        ranks.append(rank(M))
    print('%d answers to the degree test: ranks' % answers, ranks, 'of', ROWS)
