#!/usr/bin/env python3
# check_hashes.py: checks that the hidden layers hash with SHAKE128 at 24 rounds and with TurboSHAKE128 at 12.
#
# usage: ../bin/print-hashes | python3 check_hashes.py
# The reference is a plain sponge of rate 168 with domain byte 0x1F. It is first compared with hashlib at 24 rounds,
# and with the vectors of RFC 9861 at 12.
import hashlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)) + '/../../../shared/keccakf.py'))
from keccakf import keccak_rounds


def permute(a, rounds):
    return keccak_rounds(a, 24 - rounds, rounds)


def sponge(m, rounds):
    m = bytearray(m + b'\x1f' + bytes(-(len(m) + 1) % 168))
    m[-1] ^= 128
    a = [0] * 25
    for o in range(0, len(m), 168):
        a = permute([x ^ int.from_bytes(m[o + 8 * i:o + 8 * i + 8], 'little') if i < 21 else x
                     for i, x in enumerate(a)], rounds)
    return b''.join(x.to_bytes(8, 'little') for x in a[:4])


def expected(rounds, form, data, tag):
    tagged = lambda b: (tag + (b << 40)).to_bytes(8, 'little')[:7]
    if form == 1:  # 167 bytes and the slice number in each inner block; the tag closes the last
        n = (len(data) + 173) // 167
        inner = b''.join(data[167 * b:167 * b + 167].ljust(167, b'\0') + bytes([tag >> 36 & 15]) for b in range(n - 1))
        return sponge(inner + data[167 * (n - 1):].ljust(160, b'\0') + tagged(n - 1), rounds)
    h, b = sponge(data[:160].ljust(160, b'\0') + tagged(0), rounds), 1
    for o in range(160, len(data), 128):
        h, b = sponge(h + data[o:o + 128].ljust(128, b'\0') + tagged(b), rounds), b + 1
    return h


pattern = lambda n: bytes(i % 251 for i in range(n))
rfc = {0: '1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c',
       1: '55cedd6f60af7bb29a4042ae832ef3f58db7299f893ebb9247247d856958daa9',
       17: '9c97d036a3bac819db70ede0ca554ec6e4c2a1a4ffbfd9ec269ca6a111161233'}
results = {'reference at 24 rounds against hashlib':
           [sponge(pattern(n), 24) == hashlib.shake_128(pattern(n)).digest(32) for n in (0, 1, 167, 168, 500)],
           'reference at 12 rounds against RFC 9861': [sponge(pattern(n), 12).hex() == v for n, v in rfc.items()]}
for line in sys.stdin:
    rounds, form, n, tag, digest = line.split()
    data = bytes((7 * i + 3) % 256 for i in range(int(n)))
    name = ('chained blocks', 'framed sponge', 'eight-way node')[int(form)] + f', {rounds} rounds'
    results.setdefault(name, []).append(expected(int(rounds), int(form), data, int(tag, 16)).hex() == digest)
for name, ok in results.items():
    print(f'{name}: {sum(ok)} of {len(ok)}')
if [len(ok) for ok in results.values()] != [5, 3] + [10, 10, 1] * 2:
    sys.exit('print-hashes did not print all its lines')
sys.exit(not all(map(all, results.values())))
