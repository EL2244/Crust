#!/usr/bin/env python3
"""Exhaustive tests of Section E on small cases: the touch game of Theorem 6, and the facts behind Theorem 7."""

from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb


def best_run(depth, allowed):
    """The most arrivals that a policy can handle within the depth, with any number of touches per arrival.
    A state is the count of raw leaves and a sorted tuple of node classes.
    A class lists how many of its leaves lie at depths 1, ..., depth."""

    @lru_cache(None)
    def touch(state):
        raw, nodes = state
        out = set()
        for pick in product(range(raw + 1), *[range(c[d] + 1) for c in nodes for d in range(depth - 1)]):
            if not any(pick):
                continue
            new, rest, taken = [pick[0]] + (depth - 1) * [0], [], iter(pick[1:])
            for c in map(list, nodes):
                for d in range(depth - 1):
                    m = next(taken)
                    c[d] -= m
                    new[d + 1] += m
                if any(c):
                    rest.append(tuple(c))
            out.add((raw - pick[0], tuple(sorted(rest + [tuple(new)]))))
        return out

    states, n = {(0, ())}, 0
    while True:
        seen = frontier = {(raw + 1, nodes) for raw, nodes in states}
        while frontier:
            frontier = set().union(*map(touch, frontier)) - seen
            seen = seen | frontier
        states = {s for s in seen if allowed(*s)}
        if not states:
            return n
        n += 1


def short_words(k, top):
    return sorted(
        tuple(sorted(w, reverse=True))
        for size in range(k + 1)
        for w in combinations_with_replacement(range(top + 1), size)
    )


def position(word, k):
    return sum(comb(d + k - i, k - i) for i, d in enumerate(word))


def lex(word, k):
    if len(word) <= k:
        return word
    return tuple(d for d in word if d > word[k - 1]) + (word[k - 1] + 1,)


def main():
    print('Theorem 6(i): D, k, exhaustive play, formula')
    for d, k in (1, 1), (2, 1), (3, 1), (1, 2), (2, 2):
        print(' ', d, k, best_run(d, lambda raw, nodes: raw + len(nodes) <= k), comb(d + 1 + k, k) - 1)
    print('Theorem 6(ii): D, k, c, exhaustive play, formula')
    for d, k, c in (1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2), (1, 2, 2), (2, 1, 2):
        print(' ', d, k, c, best_run(d, lambda raw, nodes: raw <= c and len(nodes) <= k), (c + 1) * comb(d + k, k) - 1)
    print('Theorem 6(iii): D, k, c, exhaustive play, formula')
    for d, k, c in (1, 1, 1), (1, 2, 1), (1, 2, 2), (2, 1, 1), (2, 1, 2), (3, 1, 1), (1, 3, 1), (2, 2, 0), (2, 2, 1):

        def covered(raw, nodes):
            return raw + sum(sorted(map(sum, nodes), reverse=True)[k:]) <= c

        print(' ', d, k, c, best_run(d, covered), (c + 1) * comb(d + k, k) - 1)

    pairs = 0
    for k in range(1, 5):
        words, longer = short_words(k, 5), short_words(k, 6)
        assert all(position(w, k) == i for i, w in enumerate(longer))
        for a, b in product(words, repeat=2):
            union = tuple(sorted(a + b, reverse=True))
            out = lex(union, k)
            assert out == min(w for w in longer if w >= union)
            assert position(out, k) <= position(a, k) + position(b, k)
            pairs += 1
    print('Theorem 7: positions, next words and subadditivity hold on', pairs, 'pairs of words')


if __name__ == '__main__':
    main()
