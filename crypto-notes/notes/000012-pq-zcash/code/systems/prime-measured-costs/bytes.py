#!/usr/bin/env python3
# Byte and load counts of the prime design at ten payments a second (750 a block, 4,096 blocks an epoch; 1,027 epochs are ten years).
# Inputs: measured lengths of the upload proof, the block proof and the hash signer's signature; standard key, ciphertext and signature sizes.
# The layout is that of ../prime-design-rules/ledger, whose serialized transactions give the same counts.
from math import exp
UPLOAD, BLOCK = 127859, 107459
CAP = 2000000                # bytes a block
size = lambda n: 1 if n < 253 else 3 if n < 65536 else 5     # a count or length
stamp = lambda k: 64 + size(k - 1) + 32 * (k - 1) + size(BLOCK) + BLOCK   # anchor, name, the other txids, proof
STAMP = stamp(1)
OUTER = 22                   # format, network, branch, lock, expiry, and the counts of transparent inputs and outputs
COINBASE = OUTER + 33 + 40 + 1
PAY = 750 * 4096             # payments an epoch
print('stamp', STAMP)
n = 4                        # actions a payment
# flag byte, vBal, count, fcw, memo length, fee, change; rk and a pair of words an action
bundle = lambda n, memo=0: 1 + 8 + size(n) + 32 + size(memo) + memo + 8 + 32 + 96 * n
body, words = bundle(n), 2 * n + 1
cap = 8191 // words
block = lambda txs, rest: size(txs + 1) + COINBASE + rest
most = lambda f, top: max(k for k in range(1, top) if f(k) <= CAP)
merged = lambda b: most(lambda k: block(k, k * (OUTER + b) + k // cap * stamp(cap) + (stamp(k % cap) if k % cap else 0)), 8000)
print('actions', n, 'bare body', body, 'payments a stamp at most', cap, 'stamps a block %.2f' % (1 / (1 - exp(-cap / 750))))
print('kept a payment, stamps of 1, 10, 75, %d:' % cap, *(body + round(stamp(k) / k) for k in (1, 10, 75, cap)))
print('with the %d bytes outside the bundle:' % OUTER, *(OUTER + body + round(stamp(k) / k) for k in (1, 10, 75, cap)))
print('single-payment stamps in 2 MB', most(lambda k: block(k, k * (OUTER + body + STAMP)), 255))
print('merged payments in 2 MB', merged(body), 'a second %.1f' % (merged(body) / 75))
print('block of 4,095 actions', block(1, OUTER + bundle(4095) + STAMP))
print('words filed an epoch', PAY * words, 'file %.1f GB' % (PAY * words * 32e-9), 'window of two epochs %.2f GB' % (2 * PAY * words * 32e-9), 'files of 1,027 epochs %.2f TB' % (1027 * PAY * words * 32e-12))
print('mempool intake an epoch %.0f GB' % (PAY * UPLOAD / 1e9))
print('mergeable proofs of 100 blocks, received singly, %.1f GB' % (100 * 750 * UPLOAD / 1e9))
stamps = 4096 / (1 - exp(-cap / 750))   # an epoch; each payment but a stamp's carrier adds its 32-byte txid
print('blocks of an epoch, without memos, %.1f GB' % ((PAY * (OUTER + body + 32) + stamps * (STAMP - 32) + 4096 * COINBASE) / 1e9))
# scanning wallet by ML-KEM set (key, ciphertext): memo head of 33 bytes and max(1, n - 5) entries (ciphertext, 89 bytes, 16 bytes of text)
for name, ek, ct in (('512', 800, 768), ('768', 1184, 1088), ('1024', 1568, 1568)):
    entry = ct + 89 + 16
    b = bundle(n, 33 + entry)
    print('ML-KEM-' + name, 'payment', b, 'address', 48 + ek, 'MB a day at 1, 10: %.0f %.0f' % (b * .0864, b * .864), 'GB a year %.0f' % (b * .864 * .36525),
          'payments a second %.1f' % (merged(b) / 75), 'action with entry', 96 + entry,
          'actions in 2 MB', most(lambda a: block(1, OUTER + bundle(a, 33 + max(1, a - 5) * entry) + STAMP), 4096))
# record of a transparent input: key, signature and 81 bytes, which are amount (8), salt (32), upgrade word (32), least height (4)
# and one byte each for kind, scheme, threshold, number of keys and seat;
# a block holds one stamped payment and a transaction with an id and an output (72 bytes) for each record
for name, pk, sg in (('SLH-DSA-128f', 32, 17088), ('SLH-DSA-128s', 32, 7856), ('hash signer', 32, 29436), ('ML-DSA-44', 1312, 2420), ('ML-DSA-65', 1952, 3309), ('ML-DSA-87', 2592, 4627)):
    r = 81 + pk + sg
    print(name, 'record', r, 'records a block', most(lambda k: block(2, OUTER + body + STAMP + 21 + 2 * size(k) + k * (r + 72)), 600))
