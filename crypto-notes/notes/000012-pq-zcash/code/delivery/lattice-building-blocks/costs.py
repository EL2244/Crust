#!/usr/bin/env python3
"""The costs in Appendix B: bytes per cell, break-even rates, and a wallet's daily traffic with the clue.

The sizes of arguments are read from prototype/bench.out. The sizes of cells are those of the sealed-cell design.
"""
import os
import re
from math import log, log2

here = os.path.dirname(os.path.abspath(__file__))
ARGUMENT = {(f, int(n), int(m)): int(b) for f, n, m, b in
            re.findall(r'(\w+), (\d+) slots, colors (\d): argument (\d+)', open(here + '/prototype/bench.out').read())}
q, d = 15 * 2 ** 27 + 1, 2048
word, top = log2(q) / 8, (log2(q) - 13) / 8
BODY, STREAM, CT1024, CT768 = 791, 264, 1616, 1136      # bytes beside the ciphertext, and two ciphertexts
BLOCK, DAY = 75, 86400

# For each flow: bytes for each slot of a batch, bytes for each cell, and bytes on chain that readers skip.
FLOWS = {'fts': (32 * top + 20 * word, 40 + 4 + 16, 0),
         'stf': (32 * top, 40 + 5 * word + 16 + 2 + 16, 5 * word + 32 + 32)}


def read(flow, cells, slots):
    per_slot, per_cell, _ = FLOWS[flow]
    return per_cell + (per_slot * slots + ARGUMENT[flow, slots, 1]) / cells


def at_rate(flow, rate):
    """One batch in each block, padded with fillers to a power of two."""
    cells = rate * BLOCK
    return read(flow, cells, next(n for n in (256, 512, 1024, 2048, 4096, 8192) if n >= cells))


def tail(slots, sigma):
    """The bound on false hits in the clue's ledger rules, for one key."""
    return int((40 * log(2) + sigma * slots * (5 / 1024) ** 2) / log(1 + sigma))


def window(syncs):
    """The slots alive in a window, and the sigma that makes tail least for them."""
    slots = (DAY // BLOCK // syncs + 80) * 8192
    return slots, min((x / 100 for x in range(1, 300)), key=lambda x: (40 * log(2) + x * slots * (5 / 1024) ** 2) / log(1 + x))


def clue(colors, syncs):
    """MB per day at 100 payments per second: one batch of 8,192 slots and 7,500 cells in each block."""
    slots, cells, blocks = 8192, 7500, DAY // BLOCK
    # A tag, the share of U, and a bitmap over the slots of the last four batches.
    per_cell = 2.5 + 2 * top / colors * slots / cells + 4 * slots / cells / 8
    # A row is a cell's stream, its check value, its product and a path to the header. It is fetched from each of
    # the three pairs of servers, with two-server keys of Boyle, Gilboa and Ishai for a table of 2^24 rows.
    row, key = STREAM + CT1024 + 16 + 2 * word + 13 * 32, (128 + 24 * 130) / 8
    rows = 60 + 60 + tail(*window(syncs))
    # A query makes a server pass over the rows of all cells in the window, and each server is in two pairs.
    table = row * cells * blocks / syncs
    return {'table': table / 1e6, 'server': syncs * rows * 2 * table / 1e6,
            'per cell': per_cell, 'rows': rows, 'stream': per_cell * cells * blocks / 1e6,
            'fetches': syncs * rows * 6 * (row + key) / 1e6,
            'headers': blocks * (1500 + STREAM + CT1024) / 1e6}     # with one carrier in each block


def total(c):
    return c['stream'] + c['fetches'] + c['headers']


if __name__ == '__main__':
    print('Packed delivery, bytes per cell in a full batch')
    for flow, (per_slot, per_cell, skipped) in FLOWS.items():
        print('  %s: delivery data %.0f; skipped by readers %.0f' % (flow, per_slot + per_cell, skipped))
        for n in 1024, 4096, 8192:
            r = read(flow, n, n)
            print('    %d slots: argument %.0f, read %.0f; a scan falls by %.1f from ML-KEM-1024, %.1f from ML-KEM-768' % (
                n, ARGUMENT[flow, n, 1] / n, r, (STREAM + CT1024) / (STREAM + r), (STREAM + CT768) / (STREAM + r)))
        print('    whole cell at 100 payments per second: %.0f, against %d' % (BODY + at_rate(flow, 100) + skipped, BODY + CT1024))
        for name, ct in ('ML-KEM-1024', CT1024), ('ML-KEM-768', CT768):
            rate = next(x / 10 for x in range(1000, 0, -1) if at_rate(flow, x / 10) + skipped >= ct) + 0.1
            print('    smaller on chain than %s from %.1f payments per second' % (name, rate))
    print('  each 1%% of hosts that do not finish adds %.0f bytes' % ((CT1024 + 32 - FLOWS['stf'][1] - 5 * word - 32) / 100))
    print('A host downloads, in kB')
    for n in 1024, 4096, 8192:
        print('  %d slots: fts %.0f, stf %.0f' % (n, (FLOWS['fts'][0] * n + ARGUMENT['fts', n, 1] + 40) / 1000,
                                                  (64 * d * word + 64 * 32 + (log2(n) - 6) * 64 + 105) / 1000))
    print('The clue at 100 payments per second')
    for colors in 1, 2, 4:
        one, three, levels = clue(colors, 1), clue(colors, 3), log2(colors)
        print('  colors %d: stream %.1f bytes per cell, %.1f MB per day; headers and carriers %.1f MB' % (colors, one['per cell'], one['stream'], one['headers']))
        for name, c in ('one sync', one), ('three syncs', three):
            print('    %s: %d rows each, fetches %.1f MB, total %.1f MB' % (name, c['rows'], c['fetches'], total(c)))
        print('    a year of history %.0f GB; stream at 50,000 payments per second %.0f GB per day' % (total(one) * 0.365, one['stream'] / 2))
        print('    a send uploads %.0f kB and fetches %.0f kB of the entry' % ((4 + 4 * levels) * d * word / 1000, d * (3.5 + (3 + 4 * levels) * word) / 1000))
        ratio = 8192 / 7500
        kept = one['per cell'] + (16 + 2 * word + 32) * ratio           # check value, product, tag commitment
        whole = kept + (32 + 6 * word - 16) * ratio + ARGUMENT['clue', 8192, colors] / 7500
        print('    the chain grows by %.0f bytes per cell, or %.0f after pruning' % (whole, kept))
    print('  sigma %.2f at one sync, %.2f at three' % (window(1)[1], window(3)[1]))
    print('  a day of rows is %.0f GB; per wallet and day a server passes over %.0f TB at one sync, %.0f TB at three'
          % (clue(1, 1)['table'] / 1e3, clue(1, 1)['server'] / 1e6, clue(1, 3)['server'] / 1e6))
    # The privacy proof needs tail(mined + dropped slots) - tail(mined slots) to stay within the 60 spare rows.
    # A miner of share s that drops all its blocks makes s/(1-s) of them for each mined block.
    alive, sigma = window(1)
    for slots in 8192, 2 ** 15:
        share = next(s for s in range(1, 50) if tail(alive * (1 + s / (100 - s) * slots / 8192), sigma) - tail(alive, sigma) > 60)
        print('  dropped blocks of %d slots leave the proof no margin, at one sync, from a share %.2f of the hash power' % (slots, share / 100))
    print('  a full scan: %.1f GB per day, %.0f GB per year' % (1752 * 8.64e-3, 1752 * 8.64e-3 * 365))
