#!/usr/bin/env python3
"""What a scanning wallet on the recursive design downloads, and how long a core of an Arm server takes to try the ciphertexts."""
import os

BLOCKS_A_DAY, YEAR = 86400 // 75, 365.25
BODY, HEADER, BLOCK_PROOF = 2272, 1500, 59840   # a payment with its memo; an assumed header; the 81 kB variant's block proof
RECORD = 1800  # the bytes of a ciphertext with its record, rounded down; a block allows 2^21 bytes of bodies

rows = dict(line.split('\t') for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'measured/trial.txt')))
trial = lambda setting: float(rows[setting]) / 1e6

print('payments a second | MB a day: bodies and headers, with block proofs | GB a year | seconds a day: one account, eight accounts')
for rate in (0.1, 1, 500 / 75):
    payments = 86400 * rate
    day = payments * BODY + BLOCKS_A_DAY * HEADER
    seconds = (payments * trial(s + ', list of 4') for s in ('8 keys', 'eight accounts'))
    print('%.1f | %.0f %.0f | %.0f | %.2g %.2g' % (rate, day / 1e6, (day + BLOCKS_A_DAY * BLOCK_PROOF) / 1e6, YEAR * day / 1e9, *seconds))
print('block proofs, MB a day: %.0f' % (BLOCKS_A_DAY * BLOCK_PROOF / 1e6))
full = 2**21 // RECORD * BLOCKS_A_DAY
minutes = (full * trial('eight accounts, list of ' + n) / 60 for n in ('4', '4,095'))
print('a day of full blocks: %.1f million records; minutes with eight accounts, lists of 4 and 4,095: %.1f %.1f' % (full / 1e6, *minutes))
print('a year at one payment a second, minutes, one account and eight: %.0f %.0f'
      % tuple(YEAR * 86400 * trial(s + ', list of 4') / 60 for s in ('8 keys', 'eight accounts')))
