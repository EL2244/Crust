# Payment sizes and daily reads of the wallets on the recursive design, from the wallets' own cost models.
import os, sys
from math import ceil

HERE = os.path.dirname(os.path.abspath(__file__))
for folder in ('wallets/file-keeping-wallet', 'shared/wallet-reads', 'shared/tachyon-sizes', 'systems/daily-reads'):
    sys.path.insert(0, os.path.join(HERE, '../..', folder))
import channel_wallet_reads as channel
import lookup_cost as lookup
import reads as checked
import wallets
import tachyon_sizes as tachyon

RATES = (1, 10, 30, 100)  # payments per second
BLOCK_PROOF = {81: 59840, 128: 107480}  # by variant
HEADERS = 1152 * 1500  # a day's block headers, at an assumed 1,500 bytes each


def body(actions, memo):
    """64 fixed bytes, one 32-byte word per group of four actions, two words per action, and the memo."""
    return 64 + 32 * -(-actions // 4) + 64 * actions + memo


def scan(rate, ciphertext=1568):
    return 86400 * rate * body(4, 352 + ciphertext) + HEADERS


ROOM = 2**21 - BLOCK_PROOF[81]  # bytes of a full block, besides its proof
# an action, its share of a group's word, and an entry of the channel wallet's memo
ENTRY = 64 + 8 + 160
DUST = ROOM // ENTRY  # notes in a block of dust


def dust_at_once(rate):
    """One channel filled with dust. The wallet looks two tags ahead, so each padded round finds two entries."""
    tables = channel.tables(rate, 0.5, 30, 12, 1)
    one_pass = lambda name: channel.rd(name, tables[name], channel.G[name], 1)[2]
    tag_passes = ceil(tables['tags'][3] / channel.G['tags']) + 1
    return DUST * (
        tag_passes * one_pass('tags') / 2 + sum(one_pass(k) / channel.G[k] for k in ('memo', 'words', 'paths'))
    )


def row(name, bytes_per_day):
    print('%-40s' % name + ''.join('%10.1f' % (bytes_per_day(r) / 1e6) for r in RATES), flush=True)


print('%-40s%10s%10s' % ('bytes, two inputs', 'first', 'later'))
for name, first, later in (  # (actions, memo bytes)
    ('baseline', (4, 1664), (4, 64)),
    ('  change folded into the fee note', (3, 1664), (3, 64)),
    ('channel', (4, 544 + 1568), (4, 544)),
    ('two-action', (6, 1792), (5, 64)),
    ('  change folded into the fee note', (5, 1792), (4, 64)),
    ('fee-note', (4, 1824), (5, 64)),
    ('scanning', (4, 1920), (4, 1920)),
):
    print('%-40s%10d%10d' % (name, body(*first), body(*later)))

print('\n%-40s' % 'MB per day, at payments per second' + ''.join('%10d' % r for r in RATES))
day = lambda steps: 1e6 * wallets.MB(steps)
row('baseline, lookup tables, unchecked', lambda r: day(wallets.baseline(r, 'tables', send=True)))
row('baseline, tag index, unchecked', lambda r: day(wallets.baseline(r, 'index', send=True)))
# the fourth sync precedes the send
row('two-action, unchecked', lambda r: day(wallets.two_action(r, sy=4, send=True)))
row('fee-note, unchecked', lambda r: day(wallets.fee_note(r, 30, padded=True)))
row('baseline, checked', lambda r: checked.baseline_day(r, 12, 0) + checked.witnesses(r, 12, 0) + checked.send(r))
row('channel, checked', lambda r: sum(channel.day(r).values()) + checked.send(r))
row('channel, checked, no send', lambda r: sum(channel.day(r).values()))
row('  witnesses in that', lambda r: channel.day(r)['paths'] + channel.day(r)['history'])
row('  with 377 notes', lambda r: sum(channel.day(r, notes=377).values()))
row('scanning, ML-KEM-1024', scan)
row('scanning, ML-KEM-768', lambda r: scan(r, 1088))
row('scanning, ML-KEM-512', lambda r: scan(r, 768))
for layout in ('filter', 'index', 'tables'):
    row('baseline, no send, unchecked, ' + layout, lambda r: day(wallets.baseline(r, layout)))
print(
    'GB for a restored year, at ten per second: two-action %.1f, fee-note %.1f'
    % tuple(wallets.YEAR * wallets.cost(w(10, year=True))[0] / 1e9 for w in (wallets.two_action, wallets.fee_note))
)

print('\nbreak-even with Tachyon at equal memos')
for variant, proof in BLOCK_PROOF.items():
    even = tachyon.draws_level(proof + 13, body(4, 0), 4)  # 13 bytes frame our proof
    print(
        '  %d kB variant: body %d bytes shorter, %d payments per block, %.1f per second'
        % (variant, tachyon.merged(4) - body(4, 0), even, even / 75)
    )

print('\njunk against the channel wallet')
print('  blocks full of repeated tags, 81 bytes each in the list: %.1f GB per day' % (1152 * DUST * 81 / 1e9))
copies = 4096 * (ROOM // (ENTRY + 1568))  # an epoch of blocks full of first payments that copy one tag
print(
    '  copies of a first tag, whose file is fetched whole at each sync: %.0f GB per day'
    % (copies * 1772 * (3 / 2 + lookup.EP) / 1e9)
)
print('  notes in a block of dust: %d' % DUST)
row('  reading them, MB', dust_at_once)
row(
    '  watching them, MB per day',
    lambda r: sum(channel.day(r, notes=12 + DUST).values()) - sum(channel.day(r).values()),
)
baseline = lambda r, notes, pad: checked.baseline_day(r, notes, pad) + checked.witnesses(r, notes, pad)
for name, pad in (('padded', 1), ('unpadded', 0)):
    row('  the same for the baseline, ' + name, lambda r: baseline(r, 12 + DUST, pad) - baseline(r, 12, pad))
