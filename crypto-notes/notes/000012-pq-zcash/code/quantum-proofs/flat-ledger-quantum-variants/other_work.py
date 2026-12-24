#!/usr/bin/env python3
# Theorem E for set W with the key searched, when the calls of the circuits' hash are counted by purpose (Section S18).
# Each entry is log2 of the queries at which the bound reaches 1/2, for the hash bounds R, Y and M.
# Part (b) is taken without its term for the signature scheme and the KEM.
import os, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/ledger-readings'))
import by_tag
from flat_bound import SETS


def line(name, load, part):
    options = {'a': 'K', 'b': 'KL'}[part]
    print(
        '%s, part (%s):' % (name, part),
        *(by_tag.level(SETS['W134'], dict(N=38, **load), bound, 'key', options) for bound in 'RYM'),
    )


line('no further work', {}, 'b')
for addresses in (30, 36):
    line('scans for 2^%d addresses' % addresses, dict(W=addresses), 'b')
for part in 'ba':
    line('2^64 approvals by SLH-DSA-SHAKE', dict(A=64, dev='shake16'), part)
