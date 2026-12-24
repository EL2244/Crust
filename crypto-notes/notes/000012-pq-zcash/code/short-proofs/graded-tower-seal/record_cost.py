"""The gates that a reduction spends on one query to its record (Appendix A, "The price of the record").

Evaluates the parts of the count at the table sizes where the nested bounds reach 1, runs the
circuit for slots and keys at the sizes with the least and greatest totals, and gives those totals.
"""

import io
import os
import random
import sys
from contextlib import redirect_stdout
from math import ceil, log2

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '../../recursion', d) for d in ('graded-proof-towers', 'graded-proof-towers-proofs')]
import ladder
import tables
from loads import A, L, S

with redirect_stdout(io.StringIO()):  # the module runs its own tests when imported
    import chain_circuit

LEVEL = dict(G='top or seal', B='batch', K='wallet proofs', H='history proof')
FILING = 2**12  # filing a measured entry by its digest


def hashing(bits, mu, short, theta, theta1, addresses, key, chunk):
    """Tabulate to short bits, expand to the key and the addresses, sum the words there; undo it all."""
    add = lambda address, word: 2 * address + 3 * word
    wide = addresses * (mu + theta1) + key
    n1, n2 = ceil((bits - short) / chunk[0]), ceil(short / chunk[1])
    if chunk[0] > 64:  # chunks of equal width
        chunk = ceil((bits - short) / n1), ceil(short / n2)
    return 2 * (
        n1 * add(chunk[0], short)
        + n2 * add(chunk[1], wide)
        + addresses * add(mu + theta1, mu + theta)
        + short
        + 2 * (short + wide + mu + theta)
    )


def parts(level, cipher, mu, r):
    """Hashing, slots and keys, the cell with its share of the last reading, the index; and the table's shape."""
    lam, lam1, index = tables.SH[level][cipher]
    cap = ladder.D0['capH'] if level == 'H' and mu > 62 else 30
    total, theta, qubits, B, K, theta1, addresses, *chunk = tables.tab2(mu, lam, lam1, r, index, cap)
    search = bool(chunk)  # binary search needs B <= 15; otherwise the bucket is swapped in whole
    chunk = (chunk[0], chunk[0] - 3) if search else (64, 64)
    h = lambda bits: hashing(bits, mu, mu + r + 5, theta, theta1, addresses, K, chunk)
    u, W = mu + theta, lam + lam1 + K + 2
    slots = 2 * B * (W + 2 * u + 64) + 104 * K + 20 * u + 700 if search else B * (4 * W + 16 * K + 20) + 2 * u + 16 * K
    cell = 2 * lam + 17 * lam1 + 64 + 3 * W + 2 ** (theta + 2)
    more = 0
    for word, point in index:
        W1 = point + K + 1
        access = B * (W1 + 2 * u + 64) + 92 * K + 18 * u + 702 if search else B * (3 * W1 + 14 * K + 20) + 2 * u + 4 * K
        more += 2 * (h(word) + access + 2 * (W1 + word + lam1))
    assert h(lam) + slots + cell + more == total
    return (h(lam), slots, cell, more), (B, K, W, u, search), qubits


def built(B, K, payload, u, index=0):
    """Gates of the circuit that takes an entry out of its bucket and puts it back (or of one access
    to an index), run on random buckets."""
    out = io.StringIO()
    random.seed(1)
    with redirect_stdout(out):
        chain_circuit.test(K, B, payload, u, 3, index)
    words = out.getvalue().split()
    return int(words[words.index('|') - 1])


# Every case of the first two tables of Appendix A: 8 or 32 attempts, both events, both stacks, three callers,
# and BLAKE calls at g0/2 or g0/4, with Keccak at the same share or at 0.9 g0.
seen = {}
for attempts in 8, 32:
    for event in S(), A():
        for top in 1, 0:
            for cipher, background in (0, 1), (1, 1), (1, 0):
                for blake, keccak in (1, 1), (2, 2), (1, -log2(0.9)), (2, -log2(0.9)):
                    trace = []
                    ladder.bits(
                        cipher, keccak, background, info=trace, top=top, t2=1, ar2=blake, **L(attempts), **event
                    )
                    seen.update({(x[0], cipher, x[3], x[4]): 0 for x in trace if x[0] in LEVEL})

print('level, caller: least and greatest log2 s; then mu, -log2 rho, B, K and the parts of each')
most_qubits = 0
for level in LEVEL:
    for cipher in 0, 1:
        rows = sorted(
            (sum(parts(level, cipher, mu, r)[0]) + FILING, mu, r) for l, c, mu, r in seen if (l, c) == (level, cipher)
        )
        print('%s, %s: %.2f to %.2f' % (LEVEL[level], ('hash', 'cipher')[cipher], log2(rows[0][0]), log2(rows[-1][0])))
        for total, mu, r in rows[0], rows[-1]:
            p, (B, K, W, u, search), qubits = parts(level, cipher, mu, r)
            note = 'built: %d' % built(B, K, W - K - 1, u) if search else 'whole bucket'
            for word, point in tables.SH[level][cipher][2] if search else ():
                assert built(B, K, point, u, 1) <= B * (point + K + 1 + 2 * u + 64) + 92 * K + 18 * u + 702
            print(
                '    %d %d %d %d: hashing %d, slots and keys %d (%s), cell %d, index %d'
                % (mu, r, B, K, p[0], p[1], note, p[2], p[3])
            )
        most_qubits = max(most_qubits, *(parts(level, cipher, mu, r)[2] for _, mu, r in rows))
print('largest table: 2^%.1f qubits' % most_qubits)
