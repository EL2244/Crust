#!/usr/bin/env python3
"""The chance that a wallet prover of the bounded-depth variant spends its budget of nonces (Section 3)."""

from math import exp, log2

CELL = 256  # nonces are counted in cells of this size, rounded up


def read(name):
    """The number of committed columns, and the grinding bits of each search in order."""
    columns, *bits = map(int, open(f'grinding_{name}.txt').read().split())
    return columns, bits


def search_by_search(columns, bits):
    """The budget starts at 3 c_1, with c_1 = 10 columns, and gains 4 2^w when a search with w bits begins."""
    budget, size, stop = 30 * columns, 2**15, 0.0
    spent = [1.0] + [0.0] * (size - 1)
    for w in bits:
        budget += 4 * 2**w
        miss, after, y = (1 - 2.0**-w) ** CELL, [0.0] * size, 0.0
        for i in range(size - 1):
            y = miss * y + (1 - miss) * spent[i]
            after[i + 1] = y
        k = budget // CELL
        stop += sum(after[k + 1 :])
        spent = after[: k + 1] + [0.0] * (size - k - 1)
    return stop


def whole_budget(columns, bits):
    """The closed form of Section 3. Means follow Assumption (coin tests): 2^w / (1 - 2^-15), except that
    one search, of at most 12 bits, has mean at most 2^14 outside an event of probability 2^-30.2."""
    mean = lambda w: 2.0**w / (1 - 2.0**-15)
    short = [mean(w) for w in bits if w < 17]
    short[short.index(mean(12))] = 2.0**14
    z = (30 * columns + 4 * sum(2**w for w in bits) - len(bits)) / mean(17)
    bound = exp(-z) * (1 + z if bits.count(17) == 2 else 1)
    for m in short:
        bound /= 1 - m / mean(17)
    return bound + 2**-30.2


if __name__ == '__main__':
    for name in ('V', 'S'):
        columns, bits = read(name)
        print(
            f'{name}: {columns} columns, {len(bits)} searches; search by search 2^{log2(search_by_search(columns, bits)):.2f}, '
            f'whole budget at the start 2^{log2(whole_budget(columns, bits)):.2f}'
        )
