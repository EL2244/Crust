"""The long block proof's layers and opening: grinding and columns for round errors of 2^-128, and a count of bytes.

Errors are those of Lemmas 6 and 7 of notes/recursion/cross-prover-batching.md, with q = 2^128.
"""
from math import ceil, log2

CALLS = 1280  # calls of h in a slot, after padding; wallet_sizes.py counts fewer for every set
ELEMENT = 16  # bytes in an element of F
LAST = 2560  # the opening sends its vector once it has at most this many elements
COLUMN_GRINDING = (18, 16, 16, 16)


def levels(slots, calls=CALLS):
    """(bytes in a column, folds, dimension, length) of each level of the opening."""
    dimension = slots * calls // 4
    found = [(4 * 200, 2, dimension, 2 * dimension)]
    while dimension > LAST:
        folds, inverse_rate = (4, 4) if len(found) == 1 else (3, 8)
        dimension >>= folds
        found.append((ELEMENT << folds, folds, dimension, inverse_rate * dimension))
    return found


def column_error(dimension, length, opened):
    return ((1 + dimension / length) / 2 + 1 / length) ** opened + 2.0 ** -128


def columns(dimension, length, grinding):
    return next(t for t in range(1, 999) if column_error(dimension, length, t) <= 2.0 ** (grinding - 128))


def path_nodes(length, opened):
    """The expected number of distinct leaves and of sibling nodes, for uniform positions in a binary tree."""
    leaves = length * (1 - (1 - 1 / length) ** opened)
    nodes, width = 0, length
    while width > 1:
        miss, miss_pair = (1 - 1 / width) ** opened, max(0, 1 - 2 / width) ** opened
        nodes += width * (miss - miss_pair)  # this node is off every path, and its sibling is on one
        width /= 2
    return leaves, nodes


def size(slots, calls=CALLS, node=32, front=None, rounds=12):
    """Expected bytes of one proof, with four bytes for each nonce."""
    lam = log2(slots)
    if front is None:
        # (A), for at most 32 gates and 2^14 entries in a slot, and (B)
        front = 3 * (1 + 3 * (lam + 5) + 2 + 2 * 14) + 2 * lam + 5
    sumcheck = ceil(log2(slots * calls / 512)) + 6
    elements = front + 2 * ceil(log2(calls)) + 1600 + 254
    elements += rounds * (7 + 381 + 3 * sumcheck + 25) + (rounds - 1) * 254 + 1600
    challenges = 3 * (lam + 21) + lam + 2 + ceil(log2(calls)) + 1 + rounds * (sumcheck + 4) + 1
    total = 0
    for (column, folds, dimension, length), grinding in zip(levels(slots, calls), COLUMN_GRINDING):
        leaves, nodes = path_nodes(length, columns(dimension, length, grinding))
        total += leaves * column + (nodes + 1) * node
        elements += 2 * folds
        challenges += folds + 1
    return total + ELEMENT * (elements + dimension) + 4 * challenges


if __name__ == "__main__":
    steps = (("calls", (2, 254)), ("layers", (7, 381, 3, 24, 254)))
    for name, errors in steps:
        print(f"{name}: errors {errors} / q, grinding bits", *(ceil(log2(e)) for e in errors))
    print(f"opening, {CALLS} calls a slot; for each level: length, grinding at each fold, "
          "columns opened, grinding before them")
    for lam in range(5, 13):
        rows = [f"({length}, {ceil(log2(length + 3))}, {columns(dimension, length, g)}, {g})"
                for (_, _, dimension, length), g in zip(levels(2 ** lam), COLUMN_GRINDING)]
        print(f"  {2 ** lam:4} slots:", *rows, f"last vector {levels(2 ** lam)[-1][2]};"
              f" {size(2 ** lam) / 1e3:.0f} kB")
    print(f"1,024 slots of 1,152 calls, enough for the 112-bit set: {size(1024, 1152) / 1e3:.0f} kB")
    print(f"1,024 slots, 34-byte nodes: {size(1024, node=34) / 1e3:.0f} kB")
    print("the same count for the batch proof of 1,024 state proofs (640 calls, front end of 2,044 values): "
          f"{size(1024, 640, front=2044 + 30) / 1e3:.0f} kB")
