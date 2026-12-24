#!/usr/bin/env python3
"""The most single arrivals that four slots can take within a depth, folding whole items at most once per arrival."""

import sys
from functools import lru_cache
from itertools import combinations
from math import comb

sys.setrecursionlimit(10**6)


def best(depth, k, fan_in):
    def folds(word):
        for size in range(2, min(fan_in, len(word)) + 1):
            for group in set(combinations(word, size)):
                if group[0] < depth:
                    rest = list(word)
                    for d in group:
                        rest.remove(d)
                    yield tuple(sorted(rest + [group[0] + 1], reverse=True))

    @lru_cache(None)
    def more(word):
        word += (0,)
        return max((1 + more(w) for w in {word, *folds(word)} if len(w) <= k), default=0)

    return more(())


def main():
    k, depths = 4, range(8)
    law = [comb(d + 1 + k, k) - 1 for d in depths]
    print('slot law, depths 0 to 7:', law)
    for fan_in in 5, 3, 2:
        row = [best(d, k, fan_in) for d in depths]
        print('fan-in %d: %s, up to %.0f%% fewer' % (fan_in, row, 100 * max(1 - a / b for a, b in zip(row, law))))


if __name__ == '__main__':
    main()
