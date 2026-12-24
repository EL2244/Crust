#!/usr/bin/env python3
"""A second implementation of the txid, the sighash, ids and owner words, from the bytes of a transaction.
Reads vectors.out, whose lines are: transaction, txid, sighash, id of output 0, message signed for input 0."""
import hashlib, struct
from pathlib import Path

KEY, SIG = {1: 32, 2: 32, 3: 32, 4: 1312, 5: 1952, 6: 2592}, {1: 17088, 2: 7856, 3: 29436, 4: 2420, 5: 3309, 6: 4627}
word = lambda w: b'\1' + w
uint = lambda n: b'\2' + struct.pack('<Q', n)
sint = lambda n: b'\3' + struct.pack('<q', n)
blob = lambda b: b'\4' + struct.pack('<Q', len(b)) + b
count = lambda n: b'\5' + struct.pack('<Q', n)
b2 = lambda tag, *items: hashlib.blake2b(b''.join(items), digest_size=32, person=b'pq-prime.' + tag.encode()).digest()

def digests(raw):
    at = 0
    def take(n):
        nonlocal at
        at += n
        return raw[at - n:at]
    num = lambda n: int.from_bytes(take(n), 'little')
    def size():
        b = num(1)
        return b if b < 253 else num(2 << b - 253)
    head = [num(4) for _ in range(5)]
    ids, spent = [], []
    for _ in range(size()):
        ids.append(take(32))
        if num(1) == 2:
            spent.append(uint(2) + uint(0) + word(bytes(32)))
            continue
        amount, salt, uw, alg, t, n, least = num(8), take(32), take(32), num(1), num(1), num(1), num(4)
        seats = take(t)
        keys = [b2('key', blob(take(KEY[alg]))) if s in seats else take(32) for s in range(n)]
        take(t * SIG[alg])
        policy = b2('policy', uint(alg), uint(t), uint(n), uint(least), word(b2('keys', count(n), *map(word, keys))))
        spent.append(uint(1) + uint(amount) + word(b2('owner', word(salt), word(policy), word(uw))))
    outputs = [word(take(32)) + uint(num(8)) for _ in range(size())]
    if num(1):
        vbal = int.from_bytes(take(8), 'little', signed=True)
        rks = [take(32) for _ in range(size())]
        fcw, memo = take(32), take(size())
        bundle = b2('bundle', word(b2('rks', count(len(rks)), *map(word, rks))), sint(vbal), word(fcw), word(b2('memo', blob(memo))))
    else:
        bundle = b2('bundle')
    txid = b2('txid', *map(uint, head), word(b2('ids', count(len(ids)), *map(word, ids))), word(b2('outputs', count(len(outputs)), *outputs)), word(bundle))
    m = b2('sighash', word(txid), word(b2('spent', count(len(spent)), *spent)))
    return [txid, m, b2('id', uint(1), word(txid), uint(0)), b2('record', word(m), word(ids[0] if ids else bytes(32)))]

lines = (Path(__file__).resolve().parent / 'vectors.out').read_text().split('\n')[:-1]
for line in lines:
    raw, *want = map(bytes.fromhex, line.split())
    assert digests(raw) == want
print('digests agree on', len(lines), 'transactions')
