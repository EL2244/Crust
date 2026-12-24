#!/usr/bin/env python3
"""levels.py DIR: every level of every commitment in the registry of DIR, with the errors of its rounds.

The loader's choices of list size, d1 and d2 are read from its output, and the errors of Lemma B8 (or of unique decoding)
are computed again here in exact arithmetic, with roots rounded up."""
import os, re, sys
from fractions import Fraction as Fr
from math import log2
from registry import HERE, TREE, read, sh
from shapes import johnson
q = 2**128


def root(x, i):
    """an upper bound on x^(1/i), to 64 bits"""
    s = (x.denominator.bit_length() - x.numerator.bit_length()) // i + 64
    t = -(-x.numerator * 2**(s * i) // x.denominator)
    lo, hi = 0, 1 << t.bit_length() // i + 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if m**i >= t else (m, hi)
    return Fr(hi, 2**s)


def bits(x):
    s = x.denominator.bit_length() - x.numerator.bit_length()
    return s - log2(x * 2**s)


conf = read(HERE + '/shapes.txt')
os.chdir(sys.argv[1])
print('format level folds k lg(n) pins queries agreement; ground bits, then bits of error, at the queries and at pins and folds')
least, count = 999, [0, 0]
for name in ['small', 'large', *TREE]:
    t = open(name + '.levels').read() if name not in TREE else sh(HERE + '/bin/step', 'f', name + '.fm', env={'BITS': '1'}).stdout
    shape = re.findall(r'\((\d+),(\d+)', conf[name][2] if name not in TREE else open(name + '.fm').read())
    rows = re.findall(r'level (\d) R (\d+) k (\d+) n 2\^([\d.]+) .*?L<=(\d+) d (\d+) D (\d+) pins (\d+) .*? q (\d+) gq (\d+) .*? gf (\d+)', t)
    assert 0 < len(shape) <= len(rows), name
    for l, R, k, lg, lists, d1, d2, pins, nq, gq, gf in rows[:len(shape)]:
        l, R, k, lists, d1, d2, pins, nq, gq, gf = map(int, (l, R, k, lists, d1, d2, pins, nq, gq, gf))
        cosets = 16 << int(shape[l][1]) if l else int(shape[0][1])
        lk = round(float(lg) - log2(cosets))
        n = cosets << lk
        if pins:
            nu = R - 1 + lk + 4   # coordinates of a pin
            p = pins - 3 * (l == 0)
            A = johnson(n, k, lists) + R * d1
            assert A - 2 * R * d1 >= k
            theta = sum(root(Fr(q * lists, d2)**3 * Fr(nu, q)**p, i) for i in range(1, R + 1))
        else:
            A, theta = (n + k) // 2 + 1 + R * d1, 0
        fold = ((Fr(n, d1) + d2 + 2) / q + theta) / 2**gf
        query = (((A - 1) * (Fr(1, n) + Fr(1, 2**64)))**nq + Fr(1, q)) / 2**gq
        count[not pins] += 1
        least = min(least, bits(fold), bits(query))
        print(name, l, R, k, lg, pins, nq, f'{A};', gq, gf, f'{bits(query):.3f} {bits(fold):.3f}')
print(f'{count[0]} levels by Lemma B8 and {count[1]} by unique decoding; the least is {least:.4f} bits')
