#!/usr/bin/env python3
"""Bytes, storage, work and bounds of the thin ledger (mostly Section H). A pair is (100, 50,000) payments per second."""

import math
import re
from dataclasses import dataclass

lg = math.log2
BLOCK_S, EPOCH = 75, 4096
EPOCH_DAYS = EPOCH * BLOCK_S / 86400
YEAR = 365.25 * 86400


@dataclass
class Load:
    name: str
    rate: int  # payments per second
    batches: int  # per block
    header: int  # bytes: a detection tag and 40 bits of value
    back: int  # bits
    short: int  # bits of a short tag

    per_block = property(lambda s: s.rate * BLOCK_S)
    per_batch = property(lambda s: s.per_block / s.batches)
    per_epoch = property(lambda s: s.per_block * EPOCH)


LOADS = (Load('100/s', 100, 1, 9, 48, 152), Load('50000/s', 50000, 256, 10, 56, 160))
pair = lambda f, fmt='%.1f': ' '.join((fmt % f(LOADS[0]), '[' + fmt % f(LOADS[1]) + ']'))

# ---- measured inputs
COUNTS, TIMES = open('circuits/counts.out').read(), open('circuits/bench_times.out').read()


def calls(load, circuit):
    part = COUNTS.split('== ' + load.name + ';')[1]
    return int(re.search(re.escape(circuit) + r'.*?: (\d+) calls', part)[1])


def steps(load):
    return int(re.search(r'Work \{ steps: (\d+)', COUNTS.split('== ' + load.name + ';')[1])[1])


def timed(name, what):
    line = next(l for l in TIMES.splitlines() if l.startswith(name + ':'))
    return float(
        re.search({'prove': r'prove ([\d.]+) s', 'check': r'check ([\d.]+) ms', 'kB': r'([\d.]+) kB'}[what], line)[1]
    )


BLOCK_PROOF = [1e3 * timed('100/s ' + n, 'kB') for n in ('final wrap after one more wrap', 'final wrap')]
WALLET_PROOF, MERGE = 1e3 * timed('100/s pay, two outputs', 'kB'), 1e3 * timed('100/s merge of 8 merges', 'kB')
# proofs with 384-bit digests, from ../../zero-knowledge/hiding-binary-iop/hashes.out (288 kB against 90)
P2_GROWTH = 3.2
# sorted trees built per core
KEYS_PER_S = 1e6 * float(re.search(r'([\d.]+) M keys/s', open('../registry-specification/tile_bench.out').read())[1])


# ---- bytes
def items(load, tag, word, digest=32):
    """Bytes of a payment with one output in a new block, without the block proof."""
    credit = load.header + word / 8
    return {
        'tag, ciphertext, small fields': tag / 8 + 7,
        'header': load.header,
        'credit and state word': word / 4,
        'fact output on 1 in 64': credit / 64,
        'back in 76 blocks': load.back / 8 * 76 / EPOCH,
        'sorting': -(lg(load.per_batch) - 2) / 8,
        'batch key and height': (digest + 8) / load.per_batch,
    }


def new(load, *w):
    return sum(items(load, *w).values())


def kept(load, tag, word, digest=32):
    cover = BLOCK_PROOF[1] * (1 if digest == 32 else P2_GROWTH) / 32
    return new(load, tag, word, digest) - word / 8 + digest / load.per_batch + cover / load.per_block


window = lambda load, bits: load.per_epoch * (bits - lg(load.per_epoch) + 2) / 8  # sorted and compressed
full, short = (lambda l: (256, 256)), (lambda l: (l.short, 256))

print('== bytes in a new block, full tags')
for k in items(LOADS[0], 256, 256):
    print(k, pair(lambda l: items(l, 256, 256)[k], '%.2f'))
print('== widths: new block, with the block proof, after pruning, compressed window in GB')
for name, w in (
    ('P1 full tags', full),
    ('P1 short tags', short),
    ('P1 short tags, 128-bit words', lambda l: (l.short, 128)),
    ('P2 384-bit tags and words', lambda l: (384, 384, 48)),
):
    grow = P2_GROWTH if name.startswith('P2') else 1
    share = ' '.join('%.1f-%.1f' % tuple(new(l, *w(l)) + grow * p / l.per_block for p in BLOCK_PROOF) for l in LOADS)
    print(
        name,
        '|',
        pair(lambda l: new(l, *w(l))),
        '|',
        share,
        '|',
        pair(lambda l: kept(l, *w(l))),
        '|',
        pair(lambda l: window(l, w(l)[0]) / 1e9, '%.3g'),
    )
print('== low loads, full tags: new block with the block proof; its share')
for rate in (1, 10, 100):
    l = Load('', rate, 1, 9, 48, 152)
    print(
        rate,
        'per second',
        [round(new(l, 256, 256) + p / l.per_block) for p in BLOCK_PROOF],
        [round(p / l.per_block) for p in BLOCK_PROOF],
    )
print('a 16-byte header adds', pair(lambda l: (16 - l.header) * 65 / 64))
print(
    'false matches of one watched detection tag per epoch',
    pair(lambda l: l.per_epoch / 2 ** (8 * l.header - 40), '%.4f'),
)
print('== first contacts, after pruning, 100 per second, full tags (ML-KEM-512, 768, 1024)')
base = kept(LOADS[0], 256, 256)
print('carrier part', [round(base + ct + 48 + 120) for ct in (768, 1088, 1568)])
for share in (0.01, 0.03, 0.1, 0.5, 1):
    print(share, [round(base + share * (base + ct + 48 + 120)) for ct in (768, 1088, 1568)])
print('== nearer designs, full tags')
SEAL_SAVES = 4.5  # the anchor (10 bits), the class (2 bits) and the place in the tree of merges (3 bytes)
print('notes and nullifiers', pair(lambda l: 2 * 32 + (l.header + 32) + (5 + 32) + 1 + items(l, 256, 256)['sorting']))
print(
    'account with evolving state', pair(lambda l: new(l, 256, 256) - items(l, 256, 256)['fact output on 1 in 64'] + 5)
)
print(
    'walk without the seal',
    pair(lambda l: new(l, 256, 256) + SEAL_SAVES),
    'after pruning',
    pair(lambda l: kept(l, 256, 256) + SEAL_SAVES),
)
# a binary path of 16 nodes against 10 calls
print(
    'without the seal: bytes per work statement',
    SEAL_SAVES + 32,
    '; extra calls in a pay proof, at most',
    4 * (16 - 10),
)
print('fact output on every spend, after pruning', pair(lambda l: kept(l, 256, 256) + (l.header + 32) * 63 / 64))
print('== the open batch, per payment at 100 per second')
print(
    'one stamp %.0f; 64 wallet proofs %.0f (%.1f MB)'
    % ((1024 * SEAL_SAVES + MERGE) / 7500, (1024 * SEAL_SAVES + 64 * WALLET_PROOF) / 7500, 64 * WALLET_PROOF / 1e6)
)
print(
    'checking 64 wallet proofs %.2f s, 64 merges %.1f s'
    % (0.064 * timed('100/s pay, two outputs', 'check'), 0.064 * timed('100/s merge of 8 merges', 'check'))
)
print(
    'checking every wallet proof, MB per second',
    pair(lambda l: l.rate * timed(l.name + ' pay, two outputs', 'kB') / 1e3),
)

# ---- storage
print('== storage')
print('log2 of payments per epoch', pair(lambda l: lg(l.per_epoch)), '; batch', pair(lambda l: l.per_batch, '%.0f'))
print(
    'window uncompressed GB: full',
    pair(lambda l: l.per_epoch * 32 / 1e9, '%.3g'),
    'short',
    pair(lambda l: l.per_epoch * l.short / 8e9, '%.3g'),
)
print(
    'bytes per compressed tag: full',
    pair(lambda l: window(l, 256) / l.per_epoch),
    'short',
    pair(lambda l: window(l, l.short) / l.per_epoch),
    '; index',
    pair(lambda l: lg(l.per_epoch) / 8),
)
print('prefixes GB', pair(lambda l: window(l, l.back) / 1e9, '%.2g'))
print(
    'hashes for K_e',
    pair(lambda l: l.per_epoch / 2 * 1.5, '%.2g'),
    '; core-seconds',
    pair(lambda l: l.per_epoch / KEYS_PER_S, '%.0f'),
)
print(
    'archive TB per year',
    pair(lambda l: l.rate * YEAR * kept(l, 256, 256) / 1e12, '%.3g'),
    '; state words of an epoch GB',
    pair(lambda l: l.per_epoch * 32 / 1e9, '%.3g'),
)
print(
    'caps of V0: epoch tree, full',
    14000 * EPOCH < 2 * 3**16,
    7.6e6 * EPOCH < 2 * 3**22,
    'short',
    14000 * EPOCH < 4 * 3**15,
    7.6e6 * EPOCH < 3 * 3**21,
)
print(
    'most credits in a batch',
    20736 // 17 * 32 + 2 * (20736 % 17),
    'of',
    6 * 3**8,
    '; debit places',
    2 * 3**9,
    3 * 3**8,
    '; subtrees',
    20736 // 54,
)

# ---- work
print('== proving')
print(
    'pay, one output: full tags',
    pair(lambda l: calls(l, 'Pay { outputs: 1 }'), '%d'),
    'short tags',
    pair(lambda l: calls(l, 'Pay { outputs: 1 }') - 14, '%d'),
)
merging = (
    lambda l, first, k: timed(l.name + ' ' + first, 'prove') / k + timed(l.name + ' merge of 8 merges', 'prove') / k / 7
)
print('merging, core-ms per payment', pair(lambda l: 1e3 * merging(l, 'merge of 16 pay proofs', 16)))
# level 7 takes 8 children, and we charge it a full merge
slot = lambda l: (timed('seal, 54 slots', 'prove') + merging(l, 'merge of 16 seal proofs', 8)) / 54
print(
    'sealing, core-ms per slot',
    pair(lambda l: 1e3 * slot(l)),
    '; share of merging',
    pair(lambda l: slot(l) / merging(l, 'merge of 16 pay proofs', 16), '%.2f'),
    '; core-seconds per block',
    pair(lambda l: slot(l) * l.per_block, '%.0f'),
)
print(
    'extra calls of a seal merge',
    9 * 13 + 4,
    '; calls per seal slot %.1f' % (int(re.search(r'54 seal slots: (\d+)', COUNTS)[1]) / 54),
)
print('== catching up')
gaps = [min(t for t in range(s, s + 40) if (t - 1 - 9) // 8 * 8 >= s) - s for s in range(800, 808)]
print(
    'blocks between main spends',
    min(gaps),
    'to',
    max(gaps),
    '; epoch %.3f days; 14 epochs %.0f days' % (EPOCH_DAYS, 14 * EPOCH_DAYS),
)
idle = math.ceil(365.25 / EPOCH_DAYS)
print('an idle year:', idle, 'paths, work proofs', pair(lambda l: math.ceil((idle - 14) / steps(l)), '%d'))
for mu in (14, 30, 90):
    first = sum(min(1, math.exp(-(15 - u / 100) * EPOCH_DAYS / mu)) for u in range(1600)) / 1600
    print('mean gap', mu, 'days: first spends %.2f, later spends %.3f' % (first, math.exp(-14.5 * EPOCH_DAYS / mu)))
print('extension bytes at a mean gap of 30 days %.2f' % (2 * math.exp(-14.5 * EPOCH_DAYS / 30)))
print('steps in 511 work proofs', pair(lambda l: 511 * steps(l), '%d'))
print('debits since the last fact output: mean 63, 99th percentile %.0f' % (math.log(0.01) / math.log(63 / 64)))
print('replay of 63 weeks: work proofs', pair(lambda l: math.ceil((126 + 63 * 7 / EPOCH_DAYS) / steps(l)), '%d'))
ten = lambda l: math.ceil((20000 + 10 * idle) / steps(l))
print(
    'replay of ten years: work proofs',
    pair(ten, '%d'),
    'seconds',
    pair(lambda l: ten(l) * timed(l.name + ' work', 'prove'), '%.0f'),
    'fee units',
    pair(lambda l: 2 * ten(l), '%d'),
)
print('cuts: share of fees that fills the allowance %.3f' % (1 / 8 / 9))


# ---- bounds, as log2 of the classical queries at which the bound reaches 1/2
def bits(f):
    lo, hi = 60.0, 260.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(2**mid) > 0.5 else (mid, hi)
    return lo


print('== foreign records, short tags')
active = lambda l: l.rate * 86400 * 30 / l.per_epoch
print('active accounts per payment of an epoch %.2f, main slots %.1f' % (active(LOADS[0]), 8 * active(LOADS[0])))
for name, T in (
    ('one account', lambda l: 260),
    ('an epoch of payments', lambda l: l.per_epoch),
    ('all main slots', lambda l: 8 * active(l) * l.per_epoch),
    ('with child slots', lambda l: 65 * 8 * active(l) * l.per_epoch),
):
    print(
        name,
        'bits',
        pair(lambda l: bits(lambda q: q * T(l) / 2**l.short + 2 * q * q / 2**256)),
        '; Grover',
        pair(lambda l: (l.short - lg(T(l))) / 2),
    )
print('128-bit words: bits %.1f' % bits(lambda q: q / 2**128 + 2 * q * q / 2**256))
print('== supply integrity by Theorem 4, round error 2^-132')
for L in (0, 13, 14, 15, 17, 19):
    print('L =', L, '%.1f' % bits(lambda q: (L + 1) * (q / 2**132 + q * q / 2**257) + (4 if L else 3) * q * q / 2**257))
# the search for a foreign record has from the beacon to the end of the epoch, at one step per nanosecond
depth = lg((EPOCH + 256) * BLOCK_S * 1e9)
print('== Grover with a limit on depth: log2 of nanoseconds %.1f; log2 of total steps' % depth)
for name, slots in (('an epoch of payments', 1), ('all main slots', 8), ('with child slots', 65 * 8)):
    T = lambda l: l.per_epoch * (slots * active(l) if slots > 1 else 1)
    print(name, pair(lambda l: l.short - lg(T(l)) - depth))


def exceeds(J, epochs, mean=EPOCH_DAYS / 30):
    """Probability that some three consecutive epochs hold more than J spends, for Poisson counts per epoch."""
    p = [math.exp(-mean) * mean**k / math.factorial(k) for k in range(J + 1)]
    alive = {(0, 0): 1.0}
    for _ in range(epochs):
        nxt = {}
        for (x, y), w in alive.items():
            for z in range(J + 1 - x - y):
                nxt[y, z] = nxt.get((y, z), 0) + w * p[z]
        alive = nxt
    return 1 - sum(alive.values())


print('== accounts that exceed J in ten years, mean gap 30 days')
for J in (3, 7):
    print('J =', J, '%.2g' % exceeds(J, round(3652.5 / EPOCH_DAYS)))
print('main slots with two unnamed candidates: bits lost %.1f' % lg(12 / 8))
print('== spend authority')
print('key tree: epochs %d, years %.1f' % (729 * 16, 729 * 16 * EPOCH_DAYS / 365.25))
keys = lambda l: lg(active(l) * l.per_epoch)
# the ladder hypertree at 2^30 keys: 2.22 * 2^-128 per query, plus 2^-79.2, which grows as the square of the keys
print('log2 of active accounts', pair(keys), '; additive term of the signature', pair(lambda l: 2 * keys(l) - 139.2))
print('signature games: bits %.2f' % bits(lambda q: 2.22 * q / 2**128))
print('seeds, quantum term at q = 2^64 and U = 2^37: log2 %.1f' % lg(2 * 2**64 * 2**18.5 / 2**128 + 2**74 / 2**257))
print('== time of extraction, t_X = 2^31')
top = dict(zip((l.name for l in LOADS), (17, 19)))
print('a century: log2', pair(lambda l: lg((top[l.name] + 1) * l.rate * 100 * YEAR * 2**31)))
print(
    '2^27 parts: days', pair(lambda l: 2**27 / l.rate / 86400), 'minutes', pair(lambda l: 2**27 / l.rate / 60, '%.0f')
)
print('== wraps of a block proof, seconds')
wraps = lambda l, *names: sum(timed(l.name + ' ' + n, 'prove') for n in ('wrap',) + names)
print(
    'two',
    pair(lambda l: wraps(l, 'final wrap')),
    'three',
    pair(lambda l: wraps(l, 'further wrap', 'final wrap after one more wrap')),
)
levels = [m if s == 0 else (4 + m) * 2 ** (s - 1) for s in range(16) for m in range(4)]
units = [2 + math.ceil((ct + 48 + 120) / 64) for ct in (768, 1088, 1568)]
print('carrier part: fee units', units, 'rounded to a level', [min(v for v in levels if v >= u) for u in units])
print('== privacy')
SHAPES = open('../../shared/blake3-proof/stamp/src/lib.rs').read()
for name, room in (('s at 100/s', 1951), ('s at 50000/s', 2175), ('l', 3711)):
    # nb, rows, lanes, zk, coset words, bin, nfin, then k, d, t of the first level
    nb, rows, _, _, sg, _, _, k, d, t = map(
        int, re.search(r'LEAF_%d: &str = "([\d,]+)' % room, SHAPES)[1].split(',')[:10]
    )
    n0 = t << d
    tape = 8 * (8 * n0 + 128 + 256 * rows + (3 << nb + 8 - k))
    print(
        '%s: true randomness %.1f MB, at 9 MB/s %.1f s; log2 of the first term of Theorem 6 at N = 1 %.1f'
        % (name, tape / 1e6, tape / 9e6, (1 + lg(n0) + 256 - 64 * sg) / 2)
    )
cap = dict(zip((l.name for l in LOADS), (14000 * EPOCH, 7.6e6 * EPOCH)))
print(
    'last term of Theorem 6 per absent tag, log2: full',
    pair(lambda l: lg(cap[l.name] + 2) - 200),
    'short',
    pair(lambda l: lg(cap[l.name] + 2) - (l.short - 56)),
)
print('quantum search for one of 2^40 keys of 256 bits: log2 %d' % ((256 - 40) / 2))
