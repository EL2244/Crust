#!/usr/bin/env python3
"""What tagged junk entries make a wallet read (Section 4 and Appendix A), on the lookup's fixed table shapes."""

import os, sys

sys.dont_write_bytecode = True
sys.path.insert(
    0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../delivery/private-batch-lookup/costs')
)
import fixed as F

# entries in a window: rows of debt past which it is downloaded whole
LIMIT = {4000: 70, 38000: 620, 384000: 4100}
PARTS = 2 + 4 + 8  # passes over Tags that split an owed need

print('entries  MB a row  rows at the limit, MB  window, MB  break-even rows  splitting a need, MB  Tags whole, MB')
for N, limit in LIMIT.items():
    w = F.wallet(N, 4 * N)
    # a further pass takes a new key set, and serves two incoming rows
    row = (F.keys(4) + F.again(w['bodies'](4))) / 2
    whole = N * F.PAYMENT
    split = PARTS * (F.keys(4) + F.again(w['tags']))
    print(
        '%7d  %8.2f  %21.0f  %10.0f  %15.0f  %20.1f  %14.1f'
        % (
            N,
            row / 1e6,
            limit * row / 1e6,
            whole / 1e6,
            whole / row,
            split / 1e6,
            w['tags']['R'] * w['tags']['L'] / 1e6,
        )
    )
