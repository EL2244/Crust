"""The mean length of a seal in each format, by the encoding of Section S2, for uniform challenges."""

from shape import SLOTS, draws, levels, words


def opened(N, t):
    """Mean number of distinct columns among t uniform points, and of the sibling digests that they need."""

    def missed(size):
        return (1 - size / N) ** t

    siblings, size = 0, 1
    while size < N:
        # whole pairs of subtrees, and the leaves at the right edge
        pairs, rest = divmod(N, 2 * size)
        siblings += pairs * 2 * (missed(size) - missed(2 * size))
        # a subtree past the tree's width has digest 0 and is not sent
        if rest > size:
            siblings += missed(size) + missed(rest - size) - 2 * missed(rest)
        size *= 2
    return N * (1 - missed(1)), siblings


def nonce(g):
    """Mean bytes of the least nonce for g grinding bits."""
    short = g // 8 + 1
    return short + (4 * (1 - 2.0**-g) ** (256**short - 1) if short < 4 else 0)


print('slots   words  nonces  columns  digests    bytes')
for n in SLOTS:
    nonces = sum(map(nonce, draws(n)))
    columns = digests = 0
    for v in levels(n):
        c, s = opened(v['N'], v['t'])
        columns += c * v['column']
        digests += 32 * (1 + s)  # the root and the siblings
    digests += 32  # the salt
    print(
        '%5d %7d %7.0f %8.0f %8.0f %8.0f'
        % (n, 16 * words(n), nonces, columns, digests, 16 * words(n) + nonces + columns + digests)
    )
