#!/usr/bin/env python3
# Cost model of the default mode: bytes and server seconds of a wallet's private reads, with the sessions of read_costs.py.
# Bytes follow Appendix A.4, in the wire formats of shared/private-read and shared/wallet-reads. Each request has its own secret.
# The server's times are those that shared/wallet-reads/real_reads.py fits to real reads, with 64 requests sharing each scan.
import os, sys
from math import ceil, log2
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared', 'wallet-reads'))
from tables import LOAD, SPEED, WORTH

E, BLOCK, ACTIONS = 4096, 75, 4          # blocks an epoch, seconds a block, actions a payment
DAYS, YEAR = E * BLOCK / 86400, 365.25 * 86400 / (E * BLOCK)   # days an epoch, epochs a year
LONG, SHORT = 1638, 192                  # bytes in an entry of each form
BUNDLE = 60 + 32 + 64 * ACTIONS + 64     # a bundle of one group with a 64-byte memo
RECORD = 164

PHI = 2048

def request(form, entries, k, first=True, clear=None):
    """k requests to one table -> (bytes, server seconds, bytes stored). first: the static masks and the counters are fetched too.
    The shape minimises bytes + 400 kB a core-second; a table that is cheaper to download (clear bytes) is downloaded."""
    options = [(clear or entries * LONG, 0, 0)]
    a, b, c = SPEED[form]
    for n in (2 ** g for g in range(11, 17)):
        blocks = ceil(entries / n)
        if blocks > PHI: continue
        up = n * (24 + ceil(log2(n / PHI) / 2)) / 8 + 3 * blocks + (5 if form == 'long' else 2) * 4 * PHI + 32
        if form == 'long':   # 2,048 rows; 2 static blocks and the online one
            down, masks, store = 3 * 2560 + 2 * PHI + 1, 4 * PHI, blocks * PHI * (n + 2 * 3 * PHI)
        else:                # 256 rows; 18 static blocks and the online one
            down, masks, store = 19 * 320 + 4608 + 1, 18 * 4608, blocks * 256 * (n + 2 * 2 * PHI)
        options.append((k * (up + down) + first * (masks + blocks), k * (blocks * (a * n + b) + c), store))
    return min(options, key=lambda x: x[0] + WORTH * x[1])

add = lambda *x: tuple(map(sum, zip(*x)))
mul = lambda c, x: tuple(c * v for v in x)

def tree(words, k, **kw):
    """k reads of one epoch tree in two trips, as reads/default.cpp: 16 nodes of height 2, then 16 leaves; router and height-8 nodes in the clear"""
    leaves = words / 3
    segments = leaves / 256
    clear = 32 * leaves / 4 ** 8 + segments * (43 - log2(segments)) / 8 + RECORD
    return add(request('long', segments, k, **kw), request('long', leaves / 16, k, **kw), (clear, 0, 0))

# The index has both words of every action, in 8-byte cells filled to 74%, 24 cells to an entry.
index = lambda pay, k, **kw: request('short', pay * 2 * ACTIONS / (LOAD * SHORT / 8), k, clear=pay * 2 * ACTIONS * 8 / LOAD, **kw)
notes = lambda pay, k, **kw: request('long', pay * (ACTIONS + 1) / 32, k, **kw)      # 32 leaves and their path
bundles = lambda pay, k, **kw: request('long', pay / 3, k, **kw)                     # three bundles and their path
show = lambda x: '%.2f MB %.1f s' % (x[0] / 1e6, x[1])

def turn(pay, held, **kw):
    """one padded turn on an epoch of pay payments: look up the held notes, fetch 4 leaves and 2 bundles, look up 4 new notes"""
    look = index(pay, held, **kw)
    again = index(pay, 4, first=False, **kw) if look[1] else (0, 0, 0)   # free only if the first look-up downloaded the index
    return add(look, notes(pay, 4, **kw), bundles(pay, 2, **kw), again)

if __name__ == '__main__':
    assert 3 * BUNDLE + 32 * 12 <= LONG
    for rate in (1, 10, 100):
        pay = rate * E * BLOCK
        words = pay * ACTIONS
        # a turn on the open epoch, and on the one before until its tree is read, 704 blocks after its close
        session = lambda held: add(mul(1 / 16, add(*[turn(pay * (i + .5) / 16, held) for i in range(16)])), mul(704 / E, turn(pay, held)))
        closed = lambda held: add(tree(words, held), turn(pay, held))
        print('== %d payments a second' % rate)
        for held in (8, 32, 128):
            day = [add(mul(s, session(held)), mul(1 / DAYS, closed(held))) for s in (1, 3)]
            print('  day, %d notes, 1 and 3 sessions: %s; %s' % (held, show(day[0]), show(day[1])))
        print('  one epoch tree, 8 and 16 requests: %s; %s' % (show(tree(words, 8)), show(tree(words, 16))))
        paying = [add(index(pay * f, 4), index(pay, 4), tree(words, 4)) for f in (1 / 16, 1)]
        print('  session of a payment, four requests a pass, early and late in the epoch: %s; %s' % tuple(map(show, paying)))
        print('  a year asleep, 8 notes: %s' % show(mul(YEAR, closed(8))))
        print('  restore after ten years, 8 requests a pass: %s' % show(mul(10 * YEAR, closed(8))))
        store = add(tree(words, 8), index(pay, 8), notes(pay, 4), bundles(pay, 2))[2]
        print('  tables of a year: %.1f TB' % (YEAR * store / 1e12))
