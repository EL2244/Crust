#!/usr/bin/env python3
"""move_counter.py IN OUT : copies the block circuit, with the counter of one call moved into the suffix's rank."""
import sys
import numpy as np

c, p = np.fromfile(sys.argv[1], '<u8'), 8
for q in range(35):
    p += 2 + int(c[p]) + 4 * int(c[p + 1])
ends, entries = c[p + 2:p + 2 + int(c[p])], c[p + 2 + int(c[p]):].reshape(-1)
for a, b in zip([0, *ends], ends):  # a linear constraint: (word, three coefficients); word 168 of block 0 is 1
    r = entries[4 * int(a):4 * int(b)].reshape(-1, 4)
    word = {int(x) & 255: i for i, x in enumerate(r[:, 0]) if x >> 8}
    if r[0, 0] == 168 and 166 in word and 167 in word and (1 << 56 | 27 << 32 | 64) in r[0, 1:]:
        r[0, 1 + list(r[word[166], 1:]).index(1)] = 0x7170 << 32 | 40 << 16 | 1
        break
else:
    sys.exit('no such call')
c.tofile(sys.argv[2])
