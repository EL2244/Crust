#!/usr/bin/env python3
"""Bytes on chain, daily reads and server work of the four wallets and the baseline wallet."""

import os, sys
from math import ceil, exp, lgamma, log, log2, sqrt

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../file-keeping-wallet'))
from lookup_cost import reads, pow2, E, Y

STAMP = int(open(os.path.join(HERE, '../../systems/prime-measured-costs/bytes.out')).read().split()[1])
BLOCK, DAY, FIRST = 2000000, 86400, 0.2  # bytes a block; seconds; share of first contacts
# bytes of a transaction outside its bundle (prime-design-rules/bytes.out)
OUTSIDE = 22
KEM = {'512': (800, 768), '768': (1184, 1088), '1024': (1568, 1568)}  # key, ciphertext
body = lambda n: 83 + 96 * n  # n actions, no memo (as in bytes.py)
words = lambda n: 2 * n + 1  # tachygrams of 32 bytes
entry = lambda ct: ct + 89 + 16  # memo standard, rule 5, with 16 bytes of text
# rule 6; the memo's length takes two more bytes
scanning = lambda n, ct: body(n) + 2 + 33 + max(1, n - 5) * entry(ct)

# The sketches' sizes.  memo: of a repeat payment; first, address: bytes beside the ciphertext and the KEM key;
# tags: indexed values beside the tachygrams; watch: tags asked per peer; labels: asked for first contacts;
# listed: bytes read in the clear for each first contact; rounds: on each epoch's tables when reading a year.
LOOKUP = {
    'baseline': dict(n=4, memo=64, first=0, address=32, tags=1, watch=2, labels=32, listed=0, rounds=1),
    'counter': dict(n=4, memo=99, first=108, address=52, tags=1, watch=2, labels=0, listed=20, rounds=1),
    'burst-leak': dict(n=6, memo=71, first=233, address=199, tags=6, watch=1, labels=0, listed=41, rounds=4),
}
# notes held; bytes of an index entry (8 of the value, 4 for its place)
NOTES, PRINT = 12, 12


def rate(mean, n):
    """Payments a second in full blocks, fully merged: each stamp covers 8,191 tachygrams, and lists 32 bytes a payment."""
    return max(min(k * 8191 / words(n), (BLOCK - k * STAMP) / (mean + OUTSIDE + 32)) for k in (1, 2, 3, 4)) / 75


def session(w, r, seconds, peers, rows, rounds=1):
    """Private reads on the tables of a range: the index, first payments, and other payments with their paths to a header.
    The index is asked once more than the others, since a tag that is found gives the next one to ask for."""
    N, path, b = r * seconds, 32 * ceil(log2(75 * r)), body(w['n']) + w['memo']
    names = pow2(w['watch'] * peers + w['labels'] + NOTES)
    index = ('look', N * (w['tags'] + words(w['n'])), PRINT, names)
    firsts, repeats = ('get', N * FIRST, b + w['first'] + 1568 + path, 2), ('get', N * (1 - FIRST), b + path, rows)
    # k passes on one hint
    times = lambda x, k: reads([x])[0] + (k - 1) * (reads([x], True)[0] - reads([x])[0])
    return times(index, rounds + 1) + times(firsts, rounds) + times(repeats, rounds)


day = lambda w, r, peers=30: 3 * session(w, r, 1024 * 75, peers, 4) + r * DAY * FIRST * w['listed']
lists = lambda w, r: 365.25 * r * DAY * FIRST * w['listed']
year = lambda w, r, rows=8, rounds=0: Y * session(w, r, E, 30, rows, rounds or w['rounds']) + lists(w, r)

print('On chain, with ML-KEM-1024: repeat, first, address, fee units, payments a second')
ek, ct = KEM['1024']
for name, w in LOOKUP.items():
    b = body(w['n']) + w['memo']
    print(
        '  %-11s %5d %5d %5d %2d %5.1f'
        % (name, b, b + ct + w['first'], ek + w['address'], w['n'] - 2, rate(b + FIRST * (ct + w['first']), w['n']))
    )
for name, (ek, ct) in KEM.items():
    b = scanning(4, ct)
    print('  %-11s %5d %5d %5d %2d %5.1f' % ('scan, ' + name, b, b, 48 + ek, 2, rate(b, 4)))

print('Reads, without headers: MB a day at 1 and 10 payments a second, GB for a year at 10')
row = lambda name, a, b, c: print('  %-44s %6.1f %7.1f %7.1f' % (name, a / 1e6, b / 1e6, c / 1e9))
linear = lambda name, b: row(name, b * DAY, 10 * b * DAY, 3652.5 * b * DAY)
for name, w in LOOKUP.items():
    row(name, day(w, 1), day(w, 10), year(w, 10))
for name, (ek, ct) in KEM.items():
    linear('scan, ML-KEM-' + name, scanning(4, ct))
# tachygrams, the memo's head, txid, fee note's word, fee: what rules 8, 9 and 11 read
OWN = 32 * words(4) + 33 + 32 + 32 + 8
linear('server scanning', OWN)
linear('server scanning, services see spends', 16 + 3)  # nonce and mark
linear('scan without ciphertexts', scanning(4, 0))
linear('64 public buckets, ML-KEM-1024', OWN + entry(1568) / 64)
print('  headers, MB a day: %.1f' % (1152 * 1500 / 1e6))
print(
    '  tachygrams, MB a day at 10: %.0f with four actions, %.0f with six'
    % (10 * DAY * 32 * words(4) / 1e6, 10 * DAY * 32 * words(6) / 1e6)
)
print(
    '  lists of first contacts, MB a day at 10:',
    ', '.join('%s %.1f' % (k, 10 * DAY * FIRST * w['listed'] / 1e6) for k, w in LOOKUP.items() if w['listed']),
)
print(
    '  the same, GB a day at 50,000:',
    ', '.join('%s %.0f' % (k, 50000 * DAY * FIRST * w['listed'] / 1e9) for k, w in LOOKUP.items() if w['listed']),
)
print('  with 365 peers, MB a day at 10:', ', '.join('%s %.0f' % (k, day(w, 10, 365) / 1e6) for k, w in LOOKUP.items()))
print(
    "  the counter wallet's year at 10, GB, by repeat payments fetched a round and rounds:",
    ', '.join(
        '%d and %d: %.1f' % (f, k, year(LOOKUP['counter'], 10, f, k) / 1e9) for f, k in ((8, 4), (64, 1), (64, 4))
    ),
)
print(
    '  the whole index for 1,024 blocks at 10, MB:',
    ', '.join(
        '%s %.0f' % (k, 10 * 1024 * 75 * (w['tags'] + words(w['n'])) * PRINT / 1e6)
        for k, w in LOOKUP.items()
        if w['listed']
    ),
)
# buckets as in lookup_cost.read
over = lambda a: sum(exp(j * log(a) - a - lgamma(j + 1)) for j in range(int(a + 6 * sqrt(a) + 4) + 1, 20 * a))
print(
    '  chance that a bucket of the index overflows, log2, by mean load:',
    ', '.join('%d: %.0f' % (a, log2(over(a))) for a in (8, 16, 32, 64, 128)),
)
print(
    '  entries that overflow an empty bucket, by mean load:',
    ', '.join('%d: %d' % (a, int(a + 6 * sqrt(a) + 4) + 1) for a in (8, 16, 32, 64, 128)),
)
print(
    '  load at which a scan reads 200 MB a day:',
    ', '.join('%.1f with ML-KEM-%s' % (200e6 / DAY / scanning(4, ct), k) for k, (ek, ct) in KEM.items()),
)

# An assumed mix.  Three payees take 8 actions (two inputs, change, two zeros); a sweep of 20 notes takes 22.
MIX = {4: 0.90, 8: 0.08, 22: 0.02}
print('Mixed load: bytes a payment, MB a day at 10, payments a second, ciphertexts a payment')
for name, (ek, ct) in KEM.items():
    b = sum(p * scanning(n, ct) for n, p in MIX.items())
    print(
        '  ML-KEM-%-5s %5.0f %5.0f %5.1f %5.2f'
        % (
            name,
            b,
            10 * b * DAY / 1e6,
            rate(b, sum(p * n for n, p in MIX.items())),
            sum(p * max(1, n - 5) for n, p in MIX.items()),
        )
    )

times = [
    (l[:66].strip(), float(l[66:].split()[0]) * 1e-6)
    for l in open(os.path.join(HERE, '../../delivery/trial-decapsulation/timing.out'))
    if l.startswith('8 keys')
]
print('Trials under eight keys, at ten payments a second (times from delivery/trial-decapsulation/timing.out)')
for name, t in (('in batches', times[0][1]), ('key by key', min(t for k, t in times if 'precomputed' in k))):
    print(
        '  %s, %.1f us: %.1f core-seconds a day, %.0f cores for a million wallets'
        % (name, t * 1e6, 10 * DAY * t, 10 * 1e6 * t)
    )
plain = next(
    float(l[66:].split()[0]) * 1e-6
    for l in open(os.path.join(HERE, '../../delivery/trial-decapsulation/timing.out'))
    if l.startswith('plain C')
)
print('  in batches, plain C, %.1f us: %.1f times as long' % (plain * 1e6, plain / times[0][1]))

# Theorem 1 for ten years of the counter wallet: two passes a sync, three syncs a day
w = LOOKUP['counter']
n, l = pow2(w['watch'] * 30 + w['labels'] + NOTES) * 2 * 3 * 3652.5, w['tags'] + words(w['n'])
print(
    'Theorem 1, ten years of counting: n = %.1e, l = %d, log2 1/(nl) = %.1f, log2 of the loss in (d) at advantages 2^-64 = %.1f'
    % (n, l, -log2(n * l), log2(sqrt(n * l / 2**64) + l / 2**64))
)
