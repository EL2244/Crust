"""Least degrees of the nontrivial irreducible representations of S_n and A_n (Lemma 3)."""

from math import factorial


def partitions(n, largest):
    if n == 0:
        yield ()
    for first in range(min(n, largest), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def transpose(shape):
    return tuple(sum(row > j for row in shape) for j in range(shape[0]))


def degree(shape):
    """The hook length formula."""
    columns, hooks = transpose(shape), 1
    for i, row in enumerate(shape):
        for j in range(row):
            hooks *= row - j + columns[j] - i - 1
    return factorial(sum(shape)) // hooks


print(" n  S_n, without trivial and sign  A_n, without trivial")
for n in range(4, 41):
    shapes = [s for s in partitions(n, n) if len(s) > 1 and s[0] > 1]
    symmetric = min(degree(s) for s in shapes)
    alternating = min(degree(s) // 2 if s == transpose(s) else degree(s) for s in shapes)
    print(f"{n:2}  {symmetric:29}  {alternating:20}")
