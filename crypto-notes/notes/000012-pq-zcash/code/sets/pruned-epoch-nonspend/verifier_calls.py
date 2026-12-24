#!/usr/bin/env python3
# Hash calls of the child's verifier and its least round error, by the count in round_errors.py.
# The first and last shapes are the two formats in child/; the others keep the first one's strata and grinding and double its points with the rows.
import sys
sys.dont_write_bytecode = True
from round_errors import ceil, exact, lv

def calls(lr, shape, ring=0):
    k0, k1, last = 26 << lr, 1 << lr + 1, 1 << lr - 3
    return (ceil((3 * last + 1) / 8) + 505 + 14 * (lr - 10) + (ring > 0)
            + lv(64, *shape[0][1:3]) + lv(3 * (k0 // k1), *shape[1][1:3]) + lv(48, *shape[2][1:3]))

for j in range(3):
    shape = [(0, 44, 15 + j, 20), (4, 32, 14 + j, 16), (4, 24, 13 + j, 18)]
    print('%d rows: %d calls, %.2f bits' % (4096 << j, calls(10 + j, shape), exact(10 + j, shape, 140, 0, 0, 0)))
shape = [(0, 56, 16, 19), (4, 36, 16, 16), (4, 25, 16, 17)]
print('16384 rows: %d calls, %.2f bits' % (calls(12, shape, 8), exact(12, shape, 160, 8, 8, 0)))
