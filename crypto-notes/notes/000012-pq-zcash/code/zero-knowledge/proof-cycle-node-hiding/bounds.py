# Hiding bounds, stop chances and word counts of one masked node
from fractions import Fraction as Fr
from math import log2
from functools import lru_cache

q = 2**192
n0 = 48 * 2**13
k0 = 496 * 32
lg = lambda x: log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x)
eps = lambda Q, d=256: (log2(2 * Q * (n0 + 1)) - d) / 2
print(
    'n0',
    n0,
    'k0',
    k0,
    'eps attempt %.2f step %.2f 2^40 steps %.2f; nine words %.2f' % (eps(1), eps(8), eps(8 * 2**40), eps(8, 320)),
)
print('draws MB', 8 * (8 * n0 + 62 + 52 * 256 + 3 * k0 + 3 * 54 + 23) / 1e6)
pads = 63 + 2 * 20 + 2 + 6 + 2 * 8 + 1 + 2 * 6
print('pads', pads, 'last place', 191 + (pads - 63 - 31) - 1)
tail = 4 + 597 + 5 * 6 + 4 * 6 + 31 * 3 + 543 + 16 * (96 + 52) + 13 * 6
print(
    'wire',
    66 + 3 * pads + 192 + 6 + 48 * 63 + 48 * 52 + tail + 2,
    'tail',
    tail,
    'bytes',
    8 * (9943 + 165),
    8 * (9943 + 129),
)
# Span of eq values over F_2: stages s=1..7 double (fail 2^(2n)/q, n=2^(s-1)), stage 8 fails 2^128/q; ten coins
f = [None] + [Fr(2 ** (2 * 2 ** (s - 1)), q) for s in range(1, 8)] + [Fr(2**128, q)]


@lru_cache(None)
def miss(s, c):  # chance of not ending stage 8 with c coins left
    if s == 9:
        return Fr(0)
    if c == 0:
        return Fr(1)
    return f[s] * miss(s, c - 1) + miss(s + 1, c - 1)


print('span over F_2 fails, x q', float(miss(1, 10) * q))
t = 64 + 4 + 1 + miss(1, 10) * q + 7 + Fr(4 * q, 2**384)
print('stops before the tail, x q', float(t), '81/q = 2^%.2f' % (log2(81) - 192))
print('all stops 2^%.6f; eight attempts 2^%.1f' % (lg(Fr(1, 2**64) + Fr(125, q)), 8 * lg(Fr(1, 2**64) + Fr(125, q))))
# Free blocks: room for calls, less the calls of the frame and of the relation, from the layout of the circuits
import os, re

counts = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/recursive-proof/circuits-seeded.out')
free = {
    m[1]: int(m[2]) - int(m[3]) - int(m[4])
    for m in re.finditer(r'(\w+) +\d+: \[(\d+), (\d+), (\d+),', open(counts).read())
}
slots = {'rl': 1, 'mv': 1, 'mg': 2, 'up': 2, 'bd': 1, 'sgx': 1, 'val': 1}
print('free blocks, and blocks for a ninth word of salt', {c: (free[c], 48 * n) for c, n in slots.items()})
print('mask bytes', 8 * (62 + 6 + 3 + 6 + 48 * (8 + 3)), 'blocks', 64, 'of', k0 // 4)
# Hash calls take 8 words. A transcript step also takes the 4 words of its state, and a leaf its index.
calls = lambda w: -(-w // 8)
# columns, kappa, N3, L2, E0 and E2
child = 48 * (calls(63 + 1) - calls(52 + 1)) + calls(4 + 66) - calls(4 + 4) + calls(4 + 6) + calls(4 + 3) + calls(4 + 6)
# H'' (two chunks and their parent), H', and the first message
fold = calls(3 * 54) + 1 + calls(12) + calls(4 + 11 + 19) - calls(4 + 11)
print(
    'words',
    9943 + 165,
    'masking words',
    62 + 6 + 3 + 6 + 48 * 11,
    'blocks',
    64 + child + fold,
    '= zone 64, child',
    child,
    'fold',
    fold,
)
print('free words of the view', 3 * (k0 + 64 + 140 + 1) + 52 * 48)
# Section 7: generic search against seeded randomness. N seeds and digests of 256 bits, against eps for 2^40 steps
e40 = eps(8 * 2**40)
print(
    'seed search at N = 2^40, log2 T: passes eps at %.1f, quantum %.1f; reaches 1 at %d, quantum %d'
    % (256 - 40 + e40, (256 - 40 + e40) / 2, 256 - 40, (256 - 40) // 2)
)
print('digest collision, log2 T: passes eps at %.1f, quantum %.1f' % ((256 + e40) / 2, (256 + e40) / 3))
# A stop of wr's first attempt, at 2^-64. The shape Big has 237 * 2^11 columns of 106 words, then 91 * 2^10 and 32 * 2^9
# leaves of 16 three-word elements.
first = 237 * 2**11 * (calls(106 + 1) + 1)
run = first + (91 * 2**10 + 32 * 2**9) * (calls(48 + 1) + 1)
print(
    'wr: inputs 2^%.1f; calls of the first tree 2^%.1f, of all trees 2^%.1f; search 2^%.1f, quantum 2^%.1f'
    % (64 * log2(3), log2(first), log2(run), 64 + log2(run), 32 + log2(run))
)
