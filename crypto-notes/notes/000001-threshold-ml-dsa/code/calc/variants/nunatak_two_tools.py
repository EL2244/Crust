#!/usr/bin/env python3
# Terms and sizes of the plain tools of Nunatak for two (proofs/nunatak-two-tools.md), and a toy of paths of checks.
# Run: python3 nunatak_two_tools.py   (standard library, under a second)
import math

q = 8380417
lg = math.log2
W = 22 * 8 + 11 * lg(127)
print('bits of the key of blocks: %.2f (a uniform element has %.2f); largest coordinate %d, below q: %s' % (W, 11 * lg(q), 255 + 255 * 256 + 126 * 65536, 255 + 255 * 256 + 126 * 65536 < q))
print('two columns of a block with equal sums: 2^%.2f a check' % (lg(math.comb(33, 2)) - 7 * lg(q)))
print('a class other than the heaviest: 2^%.2f a session' % (-W / 2))
unit = 2.0**-256
print('for each call: 2^%.2f' % lg(496 * unit + math.comb(22, 6) * float(q)**-12 + (2 + 2 + 1) * unit))
both = 2.0**-250 + 65 * unit + 67 * 25 * 2.0**-W
print('for each session and call: 2^%.2f, so 2^40 sessions leave %.1f bits' % (lg(both), -lg(both) - 40))
masks = (1280 * 504 + 1536 * 288) * 2.0**-192
print('masks against uniform: 2^%.2f an attempt, 2^%.2f for two signers in 2^38 attempts' % (lg(masks), lg(masks) + 39))
print('for each session: 2^%.2f; for each test on a stored entry: 2^%.2f' % (lg(2.0**-125 + 2.0**(-W / 2) + 2.0**-144 + 11 * 127 * 2.0**-192 + masks * 2**39), lg(45 * 2.0**-144)))
tail = lambda n, k: sum(math.comb(n, j) * (8191 / 2**23)**j for j in range(k, k + 60))
print('more than 63 refusals among 2,883 candidates: under 2^%.0f' % lg(tail(2883, 64)))
pk = lambda n: -(-23 * n // 8)
tree, call = 640, lambda g: 31 * 32 * (g + 1) + 96
print('bytes: message 8 %d, message 9 %d, message 10 %d; a call on g groups 992 g + %d; on v values %d v + %d; a block shows %d'
      % (1228800 + 32 * tree + call(2), 54 * tree + call(2) + 11, 55 * tree, call(0), pk(17 * 256), pk(17 * 12) + pk(60) + 64, pk(32 * 2820) + pk(7) + 64))

# 1. Paths of a key of four digits of 2 bits under checks that fix digits, where the first failure ends the checks.
def best(left, seen):                                # chance of a hit by one later guess, under the best order of checks
    return max([seen / 4**left] + ([best(left - 1, seen / 4) + seen * 3 / 4 / (3 * 4**(left - 1))] if left else []))
print('1. one guess after such checks hits with %.1f times 4^-4, within the count of 5 paths' % (best(4, 1.0) * 4**4))
