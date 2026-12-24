"""Counts the products and quotients in K that the extractor makes, for each shape of ../tail_rounds.out.

The terms are those of Proposition 1 of the format, with one more for each step H and one for step L.
"""

import re
from math import log2
from pathlib import Path


def row_fold(n, k, w):
    """From a row back to the table that folds to it."""
    return n * (5 * k + 12 * w) + 2 * w * k * k


def step_h(n, k, big_n, j1):
    """The points where G fits, and decoding on k + 2 j1 of them."""
    return n * (3 * big_n + 40) + 8 * (k + 2 * j1) ** 2


def step_l(n, k, a, w, mu, samples):
    """The agreeing points, and a kernel vector on A of them."""
    d = k + 3 * mu - 1
    points = n * (3 * d + 3 * mu * w + samples * (3 * w + 60))
    return points + 9 * (a - d) * samples * a + 3 * samples * (a - d) ** 2 + 8 * w * a * a


def multipliers(n, k, w, r):
    """The format's last level."""
    return n * (3 * (k + r) + w * (r + 3)) + 2 * w * (k + 2 * r + 1) ** 3


total, last = {}, {}
for line in (Path(__file__).resolve().parent / '../tail_rounds.out').read_text().splitlines():
    if m := re.match(r'(\S+) (?:3:)?([\d,]+)(?:/([\d,]+))?', line):
        name, fields = m[1], list(map(int, m[2].split(',')))
        pin = m[3] and list(map(int, m[3].split(',')))
        widths = [fields[1] + 3 * fields[3], 2 ** fields[11]]  # words in a column of levels 0 and 1
        total[name], level = 0, 0
    elif m := re.match(r'  n (\d+) k (\d+) N (\d+) A \d+ j1 (\d+)', line):
        n, k, big_n, j1 = map(int, m.groups())
        total[name] += row_fold(n, k, widths[level]) + step_h(n, k, big_n, j1)
        level += 1
    elif m := re.match(r'  n (\d+) k (\d+) A (\d+) r \d+; samples', line):
        last[name] = step_l(*map(int, m.groups()), widths[1], 2 ** pin[2], pin[0])
        total[name] += last[name]
    elif m := re.match(r'  n (\d+) k (\d+) A \d+; seeds', line):
        total[name] += multipliers(*map(int, m.groups()), widths[1], pin[0] - 1)

for name, x in total.items():
    print(f'{name:20} lg total {log2(x):.2f}' + (f', step L {log2(last[name]):.2f}' if name in last else ''))
big = [x for name, x in total.items() if name.endswith('.big')]
rest = [x for name, x in total.items() if not name.endswith('.big')]
print(f'largest: step L {log2(max(last.values())):.2f}, Big {log2(max(big)):.2f}, other shapes {log2(max(rest)):.2f}')
