"""Overflows over many proofs, and the limits that the format's theorems put on a shape.

Reads wire.out and shapes.txt, here and in ../folded-row-per-level, whose "samples" shapes are the column HL."""

import re
from math import ceil, comb, log, log2

HERE, HL = '.', '../folded-row-per-level'


def overflow(folder):
    """name -> probability that one try overruns the padded length"""
    rows = (ln.split() for ln in open(folder + '/wire.out'))
    return {r[0]: 2 ** (float(r[-1][2:]) / 8) for r in rows}


over = overflow(HERE)
over.update({n: p for n, p in overflow(HL).items() if 'samples' in n})
up = max(p for n, p in over.items() if n.endswith('upload'))
block = max(p for n, p in over.items() if n.endswith('block'))
salted = lambda p: log2(2 * (p + 2**-80))  # one salted try, on every input
print('worst overflow of one try: upload %.4f, block proof %.4f' % (up, block))
print('eight salted tries, lg: one upload %.1f, 2^40 uploads %.1f' % (8 * salted(up), 40 + 8 * salted(up)))
for j in (32, 33):
    print('%d tries, 2^48 uploads, lg: %.1f; bits lost in hiding %.2f' % (j, 48 + j * salted(up), log2(j / 8) / 2))
print('block proof, lg: seven salted tries %.1f, eight ranges of nonces %.1f' % (7 * salted(block), 8 * log2(block)))
for n in ('cube-same.block', 'multipliers-same.block', 'samples.block'):
    print('block proofs until a first try has overflowed with probability 1/2:', n, round(log(2) / -log(1 - over[n])))
tails = overflow(HL)
for n in ('multipliers.block', 'clear.block', 'cube.block'):
    print('the same in', HL + ':', n, round(log(2) / -log(1 - tails[n])))
print('a step in M, eight salted tries, lg: %.1f' % (8 * salted(2**-63.9)))

counter = lambda words: (words + 3) // 8  # four words of the state, then whole output blocks
for folder in (HERE, HL):
    test = seeds = chunk = height = 0
    factor, keys = -99, set()
    for ln in open(folder + '/shapes.txt'):
        s = ln.split()[1].split('=')[-1].removeprefix('3:')
        m = re.match(r'([\d,]+)(?:/([\d,]+))?(?:~([\d,]+))?(?:!([\d,]+))?', s)
        a, pin, strata, groups = (x and list(map(int, x.split(','))) for x in m.groups())
        if a[3]:
            keys.add(8 * (a[1] + 10))
        if pin:
            seeds = max(seeds, counter((6 if len(pin) == 4 else 2) * pin[0]))
        for l, (_, d, t, g) in enumerate(a[i : i + 4] for i in range(7, len(a), 4)):
            s_l = strata[l] if strata else t
            if strata and not groups:  # one tree, a word for each position
                n = s_l << d
                test = max(test, counter(1 + t + 3))
                height = max(height, (n - 1).bit_length())
                factor = max(factor, log2(t * n) - 64)
            else:
                test = max(test, counter(ceil((g + t * (d + (groups[l] if groups else 0))) / 64) + 3))
                height = max(height, d)
                chunk = max(chunk, (8 * s_l - 1) // 128)
    print(folder, 'highest counters: test', test, 'seeds', seeds, 'chunks of a root', chunk, '; height', height)
    print('    lg(t n 2^-64) in a single tree at most %.1f; bytes of a salt key' % factor, sorted(keys))

# six shapes at four ranks, with at most 22 keys for trees and 130 for the transcript; 25 folds of at most 60 steps
most = 6 * 4 * (22 + 130) + 25 * 60 + 3
print('hash keys of a registry, at most', most, '; lg of a repeat among 2^13 keys %.1f' % (log2(comb(2**13, 2)) - 256))
