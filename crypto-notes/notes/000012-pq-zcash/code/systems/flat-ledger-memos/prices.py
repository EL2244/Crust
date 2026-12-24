#!/usr/bin/env python3
# Bytes on chain, wallet reads and validator work for the flat ledger with channel memos (Sections 1 and 8 of the page).
# A pair of figures 'x (y)' gives the ledger of Section 3 and, in parentheses, the variant with an encrypted witness at
# parameter set W.
import math, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [
    HERE + '/../../wallets/file-keeping-wallet',
    HERE + '/../../shared/tachyon-sizes',
    HERE + '/../../shared/flat-oracles',
    HERE + '/../../sets/pruned-epoch-nonspend',
]
import figures
import light_wallet_reads as lw
import lookup_cost as lc
import noise
import tachyon_sizes as tachyon

TEXT = 24  # bytes of text in a memo
CT = {512: 768, 768: 1088, 1024: 1568}  # ML-KEM ciphertexts
THIN = 6 + 3 + 7 + TEXT  # tag, check, value, text
# a first contact adds a label in place of the tag and (j, z, zeta, handle) in the seal, besides the ciphertext
FIRST = (16 - 6) + (3 + 64)
# a stateless entry less its KEM ciphertext: value, rcm, text and the cipher's tag
ENTRY = 8 + 32 + TEXT + 16
SHARE_FIRST = 0.2  # share of payments that are first contacts
BLOCKS_DAY, YEAR, SPAN, BLOCK_BYTES = 1152, 365.25, 1024, 2**21

# Inputs. Block proof bytes by number of slots, at the least load listed for each; upload in kB by epochs; the share of
# one payment of class 4 or 16 in a full block's proof. Class 4 at K = 256 has as many row blocks as class 2 at K = 512;
# class 16 is estimated.
four = lambda name: figures.block(name, 910, K=512)['bytes'] / 910
sizes = lambda name: dict(
    proof={v['slots']: v['bytes'] for n, v in sorted(figures.blocks(name).items(), reverse=True)},
    upload={K: figures.wallet(name, K)['body'] / 1e3 for K in (128, 512)},
)
SETS = {
    'plain': dict(cm=57, stub=312, share={4: four('base'), 16: 700}, **sizes('base')),
    'W': dict(cm=60, stub=413, share={4: four('W'), 16: 400}, **sizes('W')),
}


def one_proof(s, n):
    "a block proof for n <= 1,024 payments: slots in powers of two up to 128, then in steps of 128, interpolated on a log scale"
    slots = max(16, 2 ** math.ceil(math.log2(n))) if n <= 128 else 128 * math.ceil(n / 128)
    p = SETS[s]['proof']
    if slots in p:
        return p[slots]
    lo, hi = max(k for k in p if k < slots), min(k for k in p if k > slots)
    return p[lo] + (p[hi] - p[lo]) * math.log(slots / lo) / math.log(hi / lo)


def proofs(s, n):
    q, r = divmod(n, 1024)
    return q * SETS[s]['proof'][1024] + (one_proof(s, r) if r else 0)


def varying(s, mean=910, draws=200000):
    "mean share of the block proofs when block sizes are exponential"
    rnd = random.Random(7)
    total = count = 0
    for _ in range(draws):
        n = int(rnd.expovariate(1 / mean))
        if n:
            total += proofs(s, n)
            count += n
    return total / count


# numbers 28, a 32, masked w 7; a commitment and 32(1 + 4607/32768) bytes of nullifiers a slot
version = lambda s, n: 67 + n * (SETS[s]['cm'] + 36.5)
bare = lambda s, n=2: version(s, n) + SETS[s]['stub']
# r and four bytes in part 0, a length a part, thin parts
memo = lambda n: 16 + n + (n - 1) * THIN
SHARE = {
    s: {'910': SETS[s]['proof'][1024] / 910, '75': SETS[s]['proof'][128] / 75, 'varying': varying(s)} for s in SETS
}


def payment(s, kind, load, kem=768, n=2):
    share = SHARE[s][load] if n == 2 else SETS[s]['share'][n] + SHARE[s][load] - SHARE[s]['910']
    extra = {
        'bare': 0,
        'repeat': memo(n),
        'first': memo(n) + FIRST + CT[kem],
        'stateless': (n - 1) * (ENTRY + CT[kem]),
    }[kind]
    return bare(s, n) + share + extra


pair = lambda f: '%s (%s)' % tuple(format(round(f(s)), ',') for s in SETS)
row = lambda name, value: print('  %-62s %s' % (name, value))

print('on chain, bytes a payment; ML-KEM-768 unless marked')
row('a thin part; memo of a repeat; a first contact adds', '%d; %d; %d + %d' % (THIN, memo(2), FIRST, CT[768]))
for load in ('910', '75', 'varying'):
    for kind in ('bare', 'stateless', 'first', 'repeat'):
        row('%s, %s' % (kind, load), pair(lambda s: payment(s, kind, load)))
for kind in ('stateless', 'repeat'):
    row('%s with a third input (class 4), varying' % kind, pair(lambda s: payment(s, kind, 'varying', n=4)))
repeat, stateless = payment('plain', 'repeat', '910'), payment('plain', 'stateless', '910')
mean = repeat + SHARE_FIRST * (FIRST + CT[768])
row('saved by a repeat at 910', '%.0f%%' % (100 - 100 * repeat / stateless))
row('mean at one first contact in five', format(round(mean), ','))
post = lambda state, sends: (repeat + state) / sends
row(
    'a post in 30 sends, state of 512, 1,024 | 1,536, 2,048 bytes',
    '%d, %d | %d, %d' % tuple(round(post(x, 30)) for x in (512, 1024, 1536, 2048)),
)
big = (post(1536, 30) + post(2048, 30)) / 2
row(
    'saved by the mean with the larger posts, daily; weekly sender',
    '%.0f%%; %.0f%%' % tuple(100 - 100 * (mean + k * big) / stateless for k in (1, 7)),
)
row(
    'mean, varying blocks, ML-KEM-1024, largest post',
    format(round(payment('plain', 'repeat', 'varying') + SHARE_FIRST * (FIRST + CT[1024]) + post(2048, 30)), ','),
)
T = lambda n, actions: tachyon.block(n, actions, memo(2)) / n
row(
    'Tachyon with this memo: 910; 75; 910 with a third new note',
    '%d; %d; %d' % (round(T(910, 3)), round(T(75, 3)), round(T(910, 4))),
)
row('a repeat over Tachyon: 910; 75', '%.2f; %.2f' % (repeat / T(910, 3), payment('plain', 'repeat', '75') / T(75, 3)))
row('upload, kB, at 128 and 512 epochs', '; '.join(pair(lambda s: SETS[s]['upload'][k]) for k in (128, 512)))

print('reads at ten payments a second (750 a block)')
rate, per_block = 10, 750
day = rate * 86400
headers = BLOCKS_DAY * (1500 + 256)  # as in ../flat-ledger-theorems-details/sizing/wallet_reads.py
column = headers + day * (64 + 114 + 79 + ENTRY + CT[768])
validating = headers + day * (bare('plain') + ENTRY + CT[1024]) + BLOCKS_DAY * proofs('plain', per_block)
row('stateless, GB a day: column 768; validating 1024', '%.2f; %.2f' % (column / 1e9, validating / 1e9))
row('stateless, TB for ten years of chain', '%.1f; %.1f' % (column * YEAR / 1e11, validating * YEAR / 1e11))
# The light wallet: one account, 30 channels, twelve notes, three sessions a day on tables of 1,024 blocks.
lw.OPEN = 1650 - CT[1024] + CT[768]  # the row of a first contact's label and ciphertext
n = rate * 75 * SPAN
# a position holds the place, [a]_8 and the check
NAMES, OPENINGS, ROWS, EXTRA, FALSE_LABELS, POSITION = 128, 2, 4, 8, 0.1, 3 + 8 + 3
labels = lw.bits(rate, 0, lw.LABELS, FALSE_LABELS, n / rate)
position_read = lambda rows: ('look', n, POSITION, rows + EXTRA)
row_reads = lambda names, openings, rows: [
    ('look', 3 * n, lw.PRINT, names),
    ('get', SHARE_FIRST * n, lw.OPEN, openings),
    lw.row('flat', rate, n, rows),
]
span_read = ('file', 3 * n, 128, 4)
positions = lambda rows: lc.reads([position_read(rows)])[0]
rows_of = lambda *counts: lc.reads(row_reads(*counts))[0]
# the last term is the path from the last tip's root
session = labels + positions(ROWS) + rows_of(NAMES, OPENINGS, ROWS) + 25 * 64
history = lc.EP * lw.gaps('flat', rate) + lw.D['flat']['day']
spans = BLOCKS_DAY / SPAN * lc.reads([span_read])[0]
light = 3 * session + history + spans
row(
    'a session, MB: label bits, positions, the rest; total',
    '%.2f, %.2f, %.2f; %.2f'
    % (labels / 1e6, positions(ROWS) / 1e6, (session - labels - positions(ROWS)) / 1e6, session / 1e6),
)
row(
    'a day, MB: three sessions, history and block roots, span trees',
    '%.2f, %.2f, %.2f' % (3 * session / 1e6, history / 1e6, spans / 1e6),
)
row('a day, MB; times below the column wallet', '%.1f; %.0f' % (light / 1e6, column / light))
# the shape of a private read, and what the wallet sends for it: 27 bits an entry and the keys, in each pass
shape = lambda k, N, L, q: lc.USED[k, lc.f3(N), round(L), q, 0][3]
sent = lambda s: s['chunks'] * s['passes'] * (s['entries'] * 3.375 + lc.KEY)
tables = [shape(*r) for r in [position_read(ROWS)] + row_reads(NAMES, OPENINGS, ROWS)]
words, node, epochs = lw.D['flat']['file']
sent_day = (
    3 * sum(map(sent, tables))
    + lc.EP * sent(shape('file', words * rate * lc.E, node, 4)) / epochs
    + BLOCKS_DAY / SPAN * sent(shape(*span_read))
)
row('of a day, MB of queries and keys uploaded', '%.1f' % (sent_day / 1e6))
row(
    "a session's private tables, with slots and pads: number; GB",
    '%d; %.1f' % (len(tables), sum(s['chunks'] * s['entries'] * s['blocks'] * 2048 for s in tables) / 1e9),
)
row(
    'a send, MB: 64 nullifiers, 2 rows, block roots of two servers',
    '%.1f' % ((rows_of(64, 0, 2) + 2 * 1024 * 64) / 1e6),
)
row('headers of 1,500 bytes, MB a day', '%.1f' % (lc.HEADERS / 1e6))
row(
    'an Audit, two rounds on each 4,096 blocks, GB a year of chain',
    '%.1f' % (lc.Y * lw.epoch('flat', rate, 2, lw.WIDE) / 1e9),
)
shapes = [x[3] for x in lc.USED.values()]
row(
    'pieces read privately: entries; most blocks; most items a pass',
    '%d to %d; %d; %d'
    % (
        min(s['entries'] for s in shapes),
        max(s['entries'] for s in shapes),
        max(s['blocks'] for s in shapes),
        max(s['needs'] for s in shapes),
    ),
)
# the range of the norm bound
assert all(
    2**15 <= s['entries'] <= 2**18.3 and s['entries'] % 2048 == 0 and s['blocks'] <= 64 and s['needs'] <= 64
    for s in shapes
)
refused = lambda s: noise.rejected(s['entries'], s['blocks'], s['needs'], 11.7, 2**19.8)
row('log2 of the largest rate at which a true reply is refused', '%.1f' % max(map(refused, shapes)))
head = 6 + 10 * SHARE_FIRST + 2 + 16  # head, lengths, [a]_12 and the four bytes
# all that the note tree hashes
checked = 28 + 2 * 57 + 39 + 2 * 32 + memo(2) + SHARE_FIRST * (FIRST + CT[768])
row(
    'scan of heads: bytes a payment; GB a year; GB in ten years',
    '%.0f; %.1f; %.0f' % (head, head * day * YEAR / 1e9, head * day * YEAR / 1e8),
)
row('checked scan: bytes a payment; GB a year', '%.0f; %.0f' % (checked, checked * day * YEAR / 1e9))

print('validators at 910 a block, and a flood of first contacts')
names = 3 * 910 * SPAN  # two nullifiers and a plan name a payment
row(
    'a span tree: MB; million hash calls; GB a year',
    '%.0f; %.1f; %.0f' % (32 * names / 1e6, 2 * names / 3 / 1e6, 32 * names * BLOCKS_DAY * YEAR / SPAN / 1e9),
)
row('payments a second at 2^13 pairs a block', '%.0f' % (2**13 / 2 / 75))  # two pairs a payment
body = bare('plain', 16) + memo(16) + 15 * (FIRST + CT[768])
k = max(
    k
    for k in range(1, 1024)
    if k * (body + SETS['plain']['share'][16] - SHARE['plain']['910']) + proofs('plain', k) <= BLOCK_BYTES
)
# part, a, nullifier, fee and j, cm, path in the block
fat_row = 16 + 3 + 7 + TEXT + CT[768] + 32 + 32 + 8 + 57 + 64 * math.ceil(math.log2(16 * k))
contacts = 15 * k * BLOCKS_DAY
row(
    'a day of 2 MB blocks: million first contacts; GB of rows; tags',
    '%.2f; %.1f; %.0e' % (contacts / 1e6, contacts * fat_row / 1e9, contacts * 2**16),
)
