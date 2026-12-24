#!/usr/bin/env python3
"""Figures for notes/systems/prime-design.md and prime-device-spec.md."""
import re
import sys
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / '../../shared/tachyon-sizes'))
import tachyon_sizes as tachyon

RATE, WALLETS = 10, 10**6      # payments per second; wallets, with one key each
DAY = RATE * 86400             # payments per day
EPOCH, GAP = 4096, 75          # blocks per epoch; seconds per block
BLOCK = 2000000                # bytes
# A stamp is a block proof with its anchor and name. bytes.out has its length on the first line.
STAMP = int((HERE / '../prime-measured-costs/bytes.out').read_text().split()[1])
BODY, WORDS = 467, 9           # the reference payment: bytes and tachygrams
REST = 607                     # a scanning payment without its ciphertext
SIG = 29436                    # the hash signer's signature
KEM = {'512': 768, '768': 1088, '1024': 1568}   # ciphertext bytes

print('Costs')
print("  stamp %d bytes, %.0f times Tachyon's; body shorter by %d; break-even at %d payments per stamp"
      % (STAMP, STAMP / (tachyon.BLOCK_PROOF + tachyon.STAMP), tachyon.body(4) - BODY,
         tachyon.draws_level(STAMP - 32, BODY + 32, 4)))
print('  change in the fee note: bodies %d and %d, break-even at %d; at %d if only Tachyon folds it'
      % (BODY - 96, tachyon.body(3), tachyon.draws_level(STAMP - 32, BODY - 96 + 32, 3),
         tachyon.draws_level(STAMP - 32, BODY + 32, 3)))
print('  Tachyon, bytes per payment: %d unmerged (%d in a block); merged at 10, 75, 910: %s'
      % (tachyon.alone(4), BLOCK // tachyon.alone(4),
         ', '.join('%.0f' % (tachyon.block(k, 4) / k) for k in (10, 75, 910))))
for name, key, sig in (('SLH-DSA-128f', 32, 17088), ('ML-DSA-44', 1312, 2420), ('ML-DSA-87', 2592, 4627)):
    print('  shielding a coin under %s: record and hash signature, %.1f kB' % (name, (81 + key + sig + SIG) / 1e3))
print('  tachygrams at ten payments per second: %.0f MB per day, %.0f GB per year (103 epochs)'
      % (DAY * WORDS * 32 / 1e6, 103 * EPOCH * GAP * RATE * WORDS * 32 / 1e9))
print('  longest honest approval with opaque memos (three epochs): %.1f days' % (3 * EPOCH * GAP / 86400))

print('Payments per second that the caps of rule 3 allow')
per_stamp = 8191 // WORDS
print('  131,071 tachygrams per block: %.0f' % (131071 // WORDS / GAP))
print('  254 stamps per block: %.0f' % (254 * per_stamp / GAP))

# The serializer in ../prime-design-rules reports the most tachygrams that a 2 MB block can hold.
full = int(re.search(r'with (\d+) tachygrams', (HERE / '../prime-design-rules/bytes.out').read_text()).group(1))
print('Fullest 2 MB block: %d tachygrams, %.1f times the load of ten payments per second'
      % (full, full / (RATE * GAP * WORDS)))

print('Device rules, with ML-KEM-768')
def fee(actions, coins, text):
    """Fee units by U6, for a checked memo with the count of entries of rule 6."""
    entries = max(1, actions - (4 if coins else 5))
    memo = 33 + entries * (KEM['768'] + 89 + text)
    return max(2, actions - 2, ceil(memo / 1300)) + 5 * coins
cap = fee(50 + 2, 0, 512)
print('  fee cap (50 notes, a payee, change, 512 bytes of text): %d units, or %d with a coin' % (cap, fee(52, 1, 512)))
# One note in; p payees, change and three zeros out, so that rule 6 gives p entries.
payees = max(p for p in range(2, 200) if fee(1 + p + 1 + 3, 0, 16) <= cap)
print('  outputs of 5,000 that one note can pay under the cap: %d, or %d base units' % (payees, 5000 * payees))
coins, output, record = 2000, 40, 17201
per_block = (BLOCK - STAMP) // (record + 32 + output)
print('  dust: %d coins take %d kB to pay, and %.1f MB or %d blocks to spend'
      % (coins, coins * output // 1000, coins * record / 1e6, ceil(coins / per_block)))

print('Ways out of the scan: server cores, scaled linearly from published times')
# Seconds for one message and one wallet.
for name, t in (
        ('fuzzy detection (2023/1148: 11.74 s for 2^20 keys)', 11.74 / 2**20),
        ('scalable fuzzy tracking (2023/1148: 3.424 ms for 2^20 keys)', 3.424e-3 / 2**20),
        ('a key per period (../../delivery/trial-decapsulation/timing.out: 33 us for eight keys)', 33e-6 / 8),
        ('oblivious detection (2021/1256: 0.021 s per message)', 0.021),
        ('SophOMD (2024/1814: 745 s for 2^19 messages)', 745 / 2**19),
        ('UnifOMD, second set (2026/910: 27 s for 2^19 messages)', 27 / 2**19)):
    print('  %s: %.2f' % (name, t * RATE * WALLETS))
print('  batch PIR (2022/1262: 4.08 s for 256 entries), one batch per day: %.0f'
      % (4.08 * WALLETS / 86400))
print('  batch PIR (2022/1262: 67.71 s and 38.07 s for 32 entries of 2 kB), one batch per day: %.0f and %.0f'
      % (67.71 * WALLETS / 86400, 38.07 * WALLETS / 86400))
print('  retrieval against detection (2021/1256: 0.145-0.155 s against 0.021 s per message): %.1f-%.1f times'
      % (0.145 / 0.021, 0.155 / 0.021))

print('Ways out of the scan: MB that a wallet reads per day')
print('  false matches at 2^-10: %.1f' % (DAY * (REST + 1568) / 2**10 / 1e6))
print('  UnifOMD, second set (5,120 KiB for 2^19 messages): %.1f' % (5120 * 1024 * DAY / 2**19 / 1e6))
for name, ct in (('ML-KEM-1024', 1568), ('ML-KEM-768', 1088), ('ML-KEM-512', 768),
                 ('no ciphertext', 0)):
    print('  scan, %s: %.0f' % (name, DAY * (REST + ct) / 1e6))
print('  ML-KEM-1024 keys for ten years, MB: %.1f at one per epoch, %.0f at one per hour'
      % (1027 * 1568 / 1e6, 87660 * 1568 / 1e6))

print('Beside the recursive design (body 352 bytes, four published words, block proof 107,480)')
print('  bytes per payment alone, at 75, 500 and 910: %s'
      % ', '.join('%.0f' % (352 + 107480 / k) for k in (1, 75, 500, 910)))
for name, words in (('prime', WORDS), ('recursive', 4)):
    n = EPOCH * GAP * RATE * words
    print('  %s: %.1f million words per epoch tree, %.2f GB in the window' % (name, n / 1e6, 2 * n * 32 / 1e9))
