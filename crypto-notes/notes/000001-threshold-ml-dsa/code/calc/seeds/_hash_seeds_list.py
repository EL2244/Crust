"""Reads _hash_seeds_families.txt."""
import os
from math import comb

bound = lambda n, d, t: (d + 1 - t) * comb(n, t) / comb(d, t)   # the counting bound
held = lambda fam, n: max(sum(a >> i & 1 for a in fam) for i in range(n))


def orbit(a, n):
    return list(dict.fromkeys((a << r | a >> n - r) & (1 << n) - 1 for r in range(n)))


def expand(words, n):
    return [b for w in words for b in ([int(w[1:], 16)] if w[0] == "=" else orbit(int(w, 16), n))]


def families():
    """The families as lists of masks, by (N, d, t, size of a set)."""
    found = {}
    for part in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "_hash_seeds_families.txt")).read().split("\nfamily ")[1:]:
        n, d, t, s, *words = part.split()
        found[int(n), int(d), int(t), int(s)] = expand(words, int(n))
    return found
