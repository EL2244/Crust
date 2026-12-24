# positions.py : the chance that one nonce passes a search for uniform positions.
# A nonce gives q fields of H bits. It passes if g further bits are zero, every field is below n = m 2^d, no two fields
# share a block of 2^b points, and the Merkle paths under the m roots need at most a given number of digests.
from math import comb


def _mul(a, b):
    out = [0.0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def _add(a, b, weight, shift=0):
    a += [0.0] * (len(b) + shift - len(a))
    for i, x in enumerate(b):
        a[i + shift] += weight * x


def digests(q, m, d, b):
    """law[D] is the chance that q uniform fields are in range, lie in distinct blocks and need exactly D digests."""
    level = [[1.0], [0.0] * b + [1.0]] + [[0.0]] * (q - 1)  # j points in a subtree of height b
    for _ in range(b, d):
        up = [[1.0]]
        for j in range(1, q + 1):
            law = []
            _add(law, level[j], 2 / 2**j, 1)  # all on one side: the other child is sent
            for i in range(1, j):
                _add(law, _mul(level[i], level[j - i]), comb(j, i) / 2**j)
            up.append(law)
        level = up
    slots = 1 << (m - 1).bit_length()
    forest = [[1.0]] + [[0.0]] * q  # j of the points placed in the trees so far
    for _ in range(m):
        nxt = []
        for j in range(q + 1):
            law = []
            _add(law, forest[j], 1.0, 1)  # a root with no path below it is sent
            for i in range(1, j + 1):
                _add(law, _mul(forest[j - i], level[i]), comb(j, i) / slots**i)
            nxt.append(law)
        forest = nxt
    return forest[q]


def passing(q, m, d, b, cap, g):
    return sum(digests(q, m, d, b)[:cap + 1]) / 2**g
