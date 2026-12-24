#!/usr/bin/env python3
"""Bytes, messages, fees, waits and circuit sizes of a swap (Section I), from the thin ledger's outputs."""

import math
import re

SIZES, COUNTS = open('../thin-ledger/sizes.out').read(), open('../thin-ledger/circuits/counts.out').read()


def row(name):
    """(new block, after pruning) at 100 and at 50,000 transactions per second"""
    cells = next(l for l in SIZES.splitlines() if l.startswith(name + ' |')).split('|')
    both = lambda c: [float(x) for x in re.findall(r'[\d.]+', c)]
    return list(zip(both(cells[1]), both(cells[3])))


# name in sizes.out, bytes of a tag at the two loads, of a digest, and added to the memo by a leg
for name, tags, digest, memo in (
    ('P1 full tags', (32, 32), 32, 80),
    ('P1 short tags', (19, 20), 32, 80),
    ('P2 384-bit tags and words', (48, 48), 48, 112),
):
    for load, (new, kept), tag, header in zip(('100/s', '50000/s'), row(name), tags, (9, 10)):
        closing = tag + header + digest  # a second tag and a second output
        print(
            name,
            load,
            '| two legs %.0f, shared %.0f, after pruning %.0f and %.0f, ratios %.2f %.2f'
            % (
                2 * (new + memo),
                2 * (new + 2),
                2 * (kept + memo),
                2 * (kept + 2),
                (new + memo) / (new + 2),
                (kept + memo) / (kept + 2),
            ),
            '| one leg %.0f, memo uses %d of %d bytes, halves of %d bits'
            % (new + memo, 12 + tag + digest, header + memo, 4 * (header + memo)),
            '| exchange or cancel %.0f, with a memo %.0f' % (2 * new + closing, 2 * new + closing + memo),
        )
print(
    'bits of a debit entry with the index: full %d (two to a leaf of 768), short %d and %d'
    % (256 + 87 + 16, 152 + 87 + 16, 160 + 87 + 16)
)
print('minimum fee in units: leg', 1 + 1 + math.ceil(80 / 64), ', plain payment', 1 + 1)
path, handshake, messages = 38 * 64, 1184 + 1088, 2 * 64 + 3 * 8 + 2 * 32
print(
    'off chain: messages %d, path %d, handshake %d, total %d bytes'
    % (messages, path, handshake, messages + 2 * path + handshake)
)
print('longest wait for a refund: %.1f days' % ((4096 + 16 + 17) * 75 / 86400))
epochs = math.ceil(10 * 365 * 86400 / (4096 * 75))  # ten years
starts = range(0, epochs, 16)
print(
    'recovery after ten years: %d first epochs, 2^%.1f lookups for 2^12 descriptors at each'
    % (len(starts), math.log2(2**12 * sum(epochs - s for s in starts)))
)
for load in ('100/s', '50000/s'):
    get = lambda title, k: re.search(
        r'outputs: %d \}: (\d+) calls.*fits (\d+)' % k, COUNTS.split('== ' + title + ';')[1]
    ).groups()
    for k in (1, 2):
        (a, _), (b, fit) = get(load, k), get(load + ', with the swap', k)
        print(load, k, 'output(s): calls', a, 'with the swap', b, 'added', int(b) - int(a), 'smallest shape', fit)
    find = lambda title, pattern: [int(x) for x in re.search(pattern, COUNTS.split('== ' + title + ';')[1]).groups()]
    work, room = find(load, r'Work \{ steps: \d+ \}: (\d+) calls.*fits (\d+)')
    step = find(load, r'four long steps: (\d+)')[0] // 4
    claim = find(load + ', with the swap', r'leg claim: (\d+)')[0]
    print(load, 'work statement with one step fewer and a leg claim: calls', work - step + claim, 'of', room)
