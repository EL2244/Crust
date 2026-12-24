#!/usr/bin/env python3
# The size of the value proof against the age that it can hide, for two other ways to prove history (section 7).
# Sizes come from the wallet proof's search for its shortest shape, which gives the exact size of every proof in value/proofs.out.
# Past about 3,500 blocks it takes the wide shapes of that proof, which keep its symbols of 16 bits.
import os, re, sys
from math import sqrt
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', '..', 'shared', 'wallet-proof'))
from shapes import search
PAYMENT, INPUTS, YEAR = 300, 4, 102.7

def size(blocks, words, places=1, grind=15):
    f, r, _, _ = search(blocks, words, grind, 4, (places - 1).bit_length(), 1)
    return f.bytes(r) / 1e3

# As ordinary constraints, on trees under BLAKE3, a read takes 33 calls, each a block with 30 free words, and about 48 places in the glue.
plain = lambda reads: size(PAYMENT + 33 * reads, 30, 48 * reads)
# With uncommitted layers, a read commits to the child's row of 416 words, in blocks of 78, and twelve layers each send 64 elements of 16 bytes.
layered = lambda reads: size(PAYMENT + -(-416 * reads // 78), 34) + 12 * 64 * 16 / 1e3

def reach(f, kb):
    """the most reads at which f stays within kb"""
    lo, hi = 0, 512
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if f(mid) <= kb else (lo, mid)
    return lo

built = {n: int(b) / 1e3 for n, b in re.findall(r'== (\w+)\n(?:[^=].*\n)*?record (\d+) bytes', open(os.path.join(here, 'value', 'proofs.out')).read())}

if __name__ == '__main__':
    print('built, kB: ' + ', '.join('%s %.1f' % x for x in built.items()))
    print('ordinary constraints at 96 reads: %.1f kB, against %.1f built' % (plain(96), built['inline96']))
    for name, f in (('ordinary constraints', plain), ('uncommitted layers', layered)):
        n = reach(f, built['V'])
        print('%s: within %.1f kB up to %d reads, or %.2f years for four inputs' % (name, built['V'], n, n / INPUTS / YEAR))
    print('ordinary constraints, 1,500 reads: %.0f kB; 4,095 reads: %.0f kB' % (plain(1500), plain(4095)))
    # the line through the sizes at 0 and 96 reads, in the square root of the number of blocks
    root = lambda n: built['V0'] + (built['inline96'] - built['V0']) * (sqrt(PAYMENT + 33 * n) - sqrt(PAYMENT)) / (sqrt(PAYMENT + 33 * 96) - sqrt(PAYMENT))
    print('years reads ordinary layered, and ordinary by a square-root law    (kB, four inputs)')
    for y in (.1, .15, .2, .3, .5, .7, 1, 1.5, 2, 3, 5, 7, 10):
        n = INPUTS * round(YEAR * y)
        print('%g %d %.0f %.0f %.0f' % (y, n, plain(n), layered(n), root(n)))
