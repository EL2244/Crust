#!/usr/bin/env python3
"""Megabytes that the scanning, baseline and channel wallets read on the recursive design.

The channel wallet's tables and the price of a checked private read come from
code/wallets/file-keeping-wallet. The baseline wallet is priced here on the same tables.
"""

import os
import re
import sys
from math import ceil, log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../wallets/file-keeping-wallet'))
import channel_wallet_reads as channel
from lookup_cost import E, EP, FILL, HEADERS, Y, f3, pow2, runs, score, table

RATE, CAP = 10, 500 / 75  # payments per second; the most that the relay rule allows
CHANNELS, NOTES, PILED = 30, 12, 12 + 365
OPEN_ADDRESSES = 5  # addresses on which the baseline wallet awaits a first payment
SCAN_BODY = 2272
SYNCS = 3
PER_PASS, read = channel.G, channel.rd
DIGESTS = (SYNCS + EP) * 2 * 13 * 72  # the tables' digests, from two servers


def baseline_tables(rate, fill, notes, pad):
    """As channel.tables: one tag per payment, a 64-byte memo with its 16-byte place, and the same index of words."""
    payments = rate * E * fill
    asked = CHANNELS + OPEN_ADDRESSES
    bucket = lambda prints: 32 + 4 * prints
    return dict(
        first=(0.2 * payments, 1648, 1648, 2),
        tags=(payments / 32, bucket(32), bucket(32 + 6 * sqrt(32) + 4), pow2(asked) if pad else asked),
        memo=(0.8 * payments, 80, 80, 4),
        words=channel.tables(rate, fill, CHANNELS, notes, pad)['words'],
    )


def channel_tables(rate, fill, notes, pad, txid_tree=False):
    tables = channel.tables(rate, fill, CHANNELS, notes, pad)
    if txid_tree:
        # A row holds eight bundles. Each needs four first words, the fee note's commitment, epoch and fee,
        # the transaction id, the root of the second words, the descriptor and a place. The path climbs the stamp and
        # the block.
        bundles = 75 * rate
        rows = ceil(bundles / 8)
        row = lambda n: 34 + n * (4 * 32 + 32 + 8 + 32 + 32 + 37) + 32 * (max(ceil(log2(bundles)) - 3, 0) + 1)
        tables['paths'] = (4096 * fill * rows, row(bundles / rows), row(min(bundles, 8)), 4)
    return tables


def private_day(tables, singles, pad):
    """Three syncs on the open epoch and one closing read of each epoch. Unpadded, some tables are read only on a hit."""
    total = {}
    for name in tables(1):
        if not pad and name in singles:
            total[name] = singles[name] * read(name, tables(0.5)[name][:3] + (1,), 1, 0)[0]
            continue
        total[name] = (
            SYNCS / len(FILL) * sum(read(name, tables(x)[name], PER_PASS[name], pad)[0] for x in FILL)
            + EP * read(name, tables(1)[name], PER_PASS[name], pad)[0]
        )
        if name == 'tags' and not pad:  # a second round after the day's receipt
            total[name] += read(name, tables(0.5)[name], PER_PASS[name], 0)[2]
    return total


def witnesses(rate, notes, pad, txid_tree=False):
    """Paths of new notes and history reads, the same for both wallets."""
    paths = private_day(
        lambda x: {'paths': channel_tables(rate, x, notes, pad, txid_tree)['paths']}, channel.NEED, pad
    )['paths']
    return paths + EP * channel.history(rate, pow2(notes) if pad else notes)


def baseline_day(rate, notes, pad):
    """Without witnesses."""
    return (
        sum(private_day(lambda x: baseline_tables(rate, x, notes, pad), dict(first=0.2, memo=1), pad).values())
        + HEADERS
        + DIGESTS
    )


def channel_day(rate, notes, pad, uncapped=False):
    """Without witnesses. Uncapped addresses list 24 bytes of each first tag in place of 8."""
    day = channel.day(rate, CHANNELS, notes, pad)
    return sum(day.values()) - day['paths'] - day['history'] + uncapped * 16 * 0.2 * 86400 * rate


def index_of_words(rate, notes, pad, words):
    """The day's reads of the index of words, if it holds this many of a payment's nine words in place of 5.5."""

    def tables(x):
        t = channel.tables(rate, x, CHANNELS, notes, pad)['words']
        return {'words': (t[0] * words / 5.5,) + t[1:]}

    return private_day(tables, {}, pad)['words']


def wider_passes(rate, notes, pad, spent, past):
    """The change in either wallet's day if a pass answers this many requests on spent notes and on past epochs."""

    def words(per_pass):
        at = lambda x: read('words', channel.tables(rate, x, CHANNELS, notes, pad)['words'], per_pass, pad)[0]
        return SYNCS / len(FILL) * sum(map(at, FILL)) + EP * at(1)

    def history(per_pass):  # channel.history, less its clear router
        count, size = runs(4 * rate * E, 128, 3)
        return EP * table(f3(count), size, size, per_pass, ceil((pow2(notes) if pad else notes) / per_pass))[0]

    return words(spent) - words(PER_PASS['words']) + history(past) - history(8)


def one_sync(tables):
    """One more padded sync: a round on each table of the open epoch, and the digests."""
    at = lambda x: sum(read(name, t, PER_PASS[name], 1)[0] for name, t in tables(x).items())
    return sum(map(at, FILL)) / len(FILL) + DIGESTS / (SYNCS + EP)


def scan_day(rate):
    return 86400 * rate * SCAN_BODY + HEADERS


def year_asleep(tables, clear_a_day):
    """One padded round on each missed epoch's tables, and the clear reads; history reads apart."""
    return Y * (sum(read(name, t, PER_PASS[name], 1)[0] for name, t in tables.items()) + clear_a_day / EP)


def year_of_receipts(tables, clear_a_day):
    """As year_asleep with history reads, while one note a day arrives. Each epoch counts the notes held at its end."""
    total = 0
    for epoch in range(ceil(Y)):
        share = min(1, Y - epoch)
        notes = NOTES + round((epoch + share) / EP)
        total += share * (year_asleep(tables(notes), clear_a_day) / Y + channel.history(RATE, pow2(notes)))
    return total


def send(rate):
    """One pass on the index of words, 128 headers and eight words of an epoch tree."""
    words = read('words', channel.tables(rate, 0.5, CHANNELS, NOTES, 0)['words'], 16, 1)[0]
    tree = min((table(f3(4 * rate * E), 32, 32, g, ceil(8 / g)) for g in (1, 2, 4, 8, 16, 32)), key=score)[0]
    return words + 128 * HEADERS / 1152 + tree


def light_day(rate, ledger):
    """The light wallet's measured day, and the same day with its private reads priced as checked reads."""
    path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), '../../wallets/seed-chain-payment-recovery/reader/day.out'
    )
    run = re.search(r'ledger %d rate %d.0 .*?DAY MB.*?\n' % (ledger, rate), open(path).read(), re.S).group()
    rows, trees, total = map(float, re.search(r'rows ([\d.]+) files ([\d.]+) = ([\d.]+)', run).groups())
    # all groups; first payments
    slots = [int(r) * int(b) for r, b in re.findall(r'table R (\d+): .* want (\d+)', run)[:2]]
    batches = 4 * (1 + 288 / 4096)  # four syncs, some of which cross into a new epoch
    batch = lambda n: min((table(f3(n), 1638, 1638, g, 4 // g) for g in (1, 2, 4)), key=score)[0]
    checked = batches * sum(map(batch, slots)) + EP * channel.history(rate, 16)
    return total, total - rows - trees + checked / 1e6


if __name__ == '__main__':
    cases = ((NOTES, 0), (NOTES, 1), (PILED, 1))
    row = lambda name, f: print('%-52s' % name + ''.join('%10.1f' % (f(n, p) / 1e6) for n, p in cases))
    print(
        'scanning wallet: MB a day at 10 and 6.7 a second %.0f %.0f; GB a year at 10 %.0f'
        % (scan_day(RATE) / 1e6, scan_day(CAP) / 1e6, 365 * scan_day(RATE) / 1e9)
    )
    print('\n%-52s%10s%10s%10s' % ('MB a day at ten payments a second', 'unpadded', 'padded', '377 notes'))
    row('baseline, finding payments', lambda n, p: baseline_day(RATE, n, p))
    row('channel, finding payments', lambda n, p: channel_day(RATE, n, p))
    row('channel, uncapped addresses', lambda n, p: channel_day(RATE, n, p, True))
    row('witnesses', lambda n, p: witnesses(RATE, n, p))
    row('witnesses, transaction-id tree', lambda n, p: witnesses(RATE, n, p, True))
    row('baseline with witnesses', lambda n, p: baseline_day(RATE, n, p) + witnesses(RATE, n, p))
    row('channel with witnesses', lambda n, p: channel_day(RATE, n, p) + witnesses(RATE, n, p))
    row(
        'channel with witnesses, transaction-id tree',
        lambda n, p: channel_day(RATE, n, p) + witnesses(RATE, n, p, True),
    )
    row('the same, uncapped addresses', lambda n, p: channel_day(RATE, n, p, True) + witnesses(RATE, n, p, True))
    row(
        'more, if the index holds all nine words',
        lambda n, p: index_of_words(RATE, n, p, 9) - index_of_words(RATE, n, p, 5.5),
    )
    ratio = lambda u: ' '.join('%.2f' % (channel_day(RATE, n, p, u) / baseline_day(RATE, n, p)) for n, p in cases)
    print('channel over baseline, finding payments:', ratio(False), '; uncapped:', ratio(True))
    print('clear lists, MB a day: %.1f' % (channel.lists(RATE) / 1e6))
    print(
        'at 6.7 a second, padded, with witnesses: baseline %.1f, channel %.1f'
        % tuple((f(CAP, NOTES, 1) + witnesses(CAP, NOTES, 1)) / 1e6 for f in (baseline_day, channel_day))
    )
    print('a send adds %.1f MB' % (send(RATE) / 1e6))
    more = lambda n: sum(channel.day(RATE, CHANNELS + 1, n).values()) - sum(channel.day(RATE, CHANNELS, n).values())
    print(
        'a 31st channel adds, padded: channel %.1f and %.1f MB; tags that the baseline asks for %d and then %d'
        % (more(NOTES) / 1e6, more(PILED) / 1e6, *(pow2(c + OPEN_ADDRESSES) for c in (CHANNELS, CHANNELS + 1)))
    )
    copies = channel.day(RATE)['repeats'], 86400 * RATE * 0.81
    gap = channel_day(RATE, NOTES, 1) - baseline_day(RATE, NOTES, 1)
    print(
        'copied tags, one per 100 payments, padded: table %.2f, list %.2f, together %.1f MB of a difference of %.1f'
        % (*(c / 1e6 for c in copies), sum(copies) / 1e6, gap / 1e6)
    )

    print('\nrequests a pass on spent notes and on past epochs, in place of 16 and 8; with witnesses')
    for spent, past in ((32, 16), (64, 16)):
        for name, day in (('baseline', baseline_day), ('channel', channel_day)):
            row(
                '%s, %d and %d' % (name, spent, past),
                lambda n, p: day(RATE, n, p) + witnesses(RATE, n, p) + wider_passes(RATE, n, p, spent, past),
            )
        row('  change', lambda n, p: wider_passes(RATE, n, p, spent, past))

    with_paths = lambda x, n: baseline_tables(RATE, x, n, 1) | {'paths': channel_tables(RATE, x, n, 1)['paths']}
    print('\nMB that one more padded sync adds, at 12 and 377 notes')
    print('baseline %.1f %.1f' % tuple(one_sync(lambda x: with_paths(x, n)) / 1e6 for n in (NOTES, PILED)))
    print('channel %.1f %.1f' % tuple(one_sync(lambda x: channel_tables(RATE, x, n, 1)) / 1e6 for n in (NOTES, PILED)))
    for syncs in (3, 4, 24):
        day = channel_day(RATE, NOTES, 1) + witnesses(RATE, NOTES, 1)
        day += (syncs - SYNCS) * one_sync(lambda x: channel_tables(RATE, x, NOTES, 1))
        print('channel, 12 notes, %d syncs: %.1f MB, scan over it %.1f' % (syncs, day / 1e6, scan_day(RATE) / day))

    print('\nGB after a year asleep, padded, history reads apart')
    tables = channel_tables(RATE, 1, NOTES, 1)
    lists = HEADERS + channel.lists(RATE)
    print(
        'baseline %.1f' % (year_asleep(baseline_tables(RATE, 1, NOTES, 1) | {'paths': tables['paths']}, HEADERS) / 1e9)
    )
    print('channel %.1f' % (year_asleep(tables, lists) / 1e9))
    print(
        'channel, transaction-id tree and uncapped addresses %.1f'
        % (year_asleep(channel_tables(RATE, 1, NOTES, 1, True), lists + 16 * 0.2 * 86400 * RATE) / 1e9)
    )
    print('history reads for the year: %.1f' % (Y * channel.history(RATE, pow2(NOTES)) / 1e9))
    print(
        'with history reads, as a note a day arrives: baseline %.1f, channel %.1f'
        % (
            year_of_receipts(lambda n: with_paths(1, n), HEADERS) / 1e9,
            year_of_receipts(lambda n: channel_tables(RATE, 1, n, 1), lists) / 1e9,
        )
    )
    print('posts of 4,128 bytes, one for 30 payments, a year back: %.0f GB' % (Y * RATE * E / 30 * 4128 / 1e9))
    print('\nlight wallet, MB a day: from one server, on checked reads')
    for rate, ledger in ((10, 1), (30, 1), (100, 2)):
        print('%d a second, ledger %d: %.1f %.1f' % (rate, ledger, *light_day(rate, ledger)))
