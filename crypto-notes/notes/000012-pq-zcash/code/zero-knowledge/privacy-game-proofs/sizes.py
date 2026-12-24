"""Sizes quoted in the privacy game and its proofs.  Usage: python3 sizes.py > sizes.out"""
import os, re
CT = 1568                                         # ML-KEM-1024 ciphertext
# Recursive design: a body has 60 + 32c + 64n bytes and an expiry of 4; the memo has 3 + (6 + t + l)c words of 32 bytes.
entry = 6 + 2 + CT // 32
print('recursive: a group with its memo entry', 32 + 4 * 64 + 32 * entry, 'bytes; most groups in a memo of 2^15 words', (2**15 - 3) // entry)
rec = 60 + 4 + 32 + 4 * 64 + 32 * (3 + entry)
# Logged design: bundle sizes come from the design's own table; a payee's part and its send record in part 0.
here = os.path.dirname(os.path.abspath(__file__))
table = open(here + '/../../systems/logged-design/bytes/tables.out').read()
form = dict(zip((2, 3, 4, 8, 16), eval(re.search(r'16 actions (\[.*?\])', table)[1])))
part = 31 + CT + 19 + 58
print('logged: memo per action', part, 'bytes; bundle of 2, 3, 4 actions', form[2], form[3], form[4])
print('logged: padding from 2 actions to 4, opaque memos, adds', form[4] - form[2], 'bytes; from 2 to 3, memos in band,', form[3] - form[2] + part)
step = (form[16] - form[8]) / 8                   # bytes per further action, before its memo part
for proofs in (0, 90000, 180000):
    print('logged: actions with memos in a block of 4 MB, beside %d bytes of block proofs: %d' % (proofs, (4e6 - proofs) // (step + part)))
# A decade of chain, memos included.  Part 0 of a logged memo has 32 bytes beside its send records.
decade = 10 * 365.25 * 86400
# The plain wallet pads a logged payment to three actions, in two groups.  Ten a second is 750 a block, or 1,500 groups.
proofs = 1000 * int(re.search(r'1500 payments, block proofs (\d+) kB', table)[1])   # first stage, 1,500 payments of one group
for name, size in (('recursive bodies', rec), ('padded logged payments', form[3] + 2 * part + 32 + proofs / 750)):
    print('decade of %s of %.2f kB: %.1f TB at 10 a second' % (name, size / 1000, size * 10 * decade / 1e12))
capped = (500 * rec + 60000) * decade / 75 / 1e12
print('decade of recursive blocks of 500 payments and a proof of 60 kB: %.1f TB' % capped)
year = 365.25 * 86400 / 75
print('years: 4,097 epochs of 4,096 blocks %.1f; 513 of 2^15 %.1f; 513 of 4,096 %.1f; days in 2^15 blocks %.1f' % (
      4097 * 4096 / year, 513 * 2**15 / year, 513 * 4096 / year, 2**15 * 75 / 86400))
