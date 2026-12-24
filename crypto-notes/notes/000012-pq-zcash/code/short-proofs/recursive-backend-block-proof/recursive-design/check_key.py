#!/usr/bin/env python3
"""check_key.py DIR : recomputes the registry key from the circuit files and the block file k, and compares it with
DIR/key. The words that are hashed are those of section 4 of notes/recursion/self-verifying-proof-relations.md."""
import glob, hashlib, sys
import numpy as np
from blake3 import blake3

POOL = [12, 52, 1, 3, 8, 1, 1 << 32 | 496, 2, 6, 13, 48, 21, 5, 13, 16, 16, 102, 862, 4]
SEAL = [11, 52, 1, 2, 0, 1, 3 << 32 | 496, 2, 6, 14, 36, 21, 4, 14, 14, 20, 113, 895, 4]
BIG = [17, 106, 1, 2, 0, 1, 2 << 32 | 960, 3, 7, 11, 237, 16, 4, 10, 91, 14, 4, 9, 32, 14, 98, 1252, 5]
MID = [14, 106, 1, 2, 0, 1, 4 << 32 | 640, 2, 7, 12, 63, 17, 5, 11, 21, 16, 99, 935, 5]
# id, rank, slots, id bits, in the order of the key
LINES = [(5, 1, 0, 5), (6, 2, 2, 5), (7, 2, 1, 5), (65, 3, 1, 5), (8, 0, 0, 5), (9, 0, 1, 5), (11, 2, 1, 5),
         (1, 0, 0, 3), (2, 0, 2, 3), (10, 1, 1, 5), (3, 0, 0, 3), (4, 0, 1, 3), (16, 2, 64, 5), (17, 2, 8, 5),
         (18, 2, 1, 5), (19, 2, 1, 5)]
d = sys.argv[1]
load = lambda n: np.fromfile(d + '/' + n, '<u8')
pack = lambda v: np.array(v, '<u8').tobytes()
if sorted(int(f.split('.')[-1]) for f in glob.glob(d + '/c.*')) != sorted(l[0] for l in LINES):
    sys.exit('the circuit files, from which the table is made, are not those that the key names')
k, o, lists = load('k'), 0, []
for q in range(6):
    n = int(k[o + 16384])
    lists.append((k[o:o + 16385].astype(int), k[o + 16385:o + 16385 + n].astype(int)))
    o += 16385 + n
    if q == 2:
        narrow = k[:o].tobytes()
planes = np.zeros((256, 3 * 16384), '<u8')  # plane w holds, for each row, the bits of word w that the row reads
for q, (start, col) in enumerate(lists[3:]):
    row = np.repeat(np.arange(16384), np.diff(start)) + 16384 * q
    np.bitwise_xor.at(planes, (col & 255, row), np.uint64(1) << (col >> 8).astype('<u8'))
if planes[200:].any():
    sys.exit('k: a row reads a word that the key leaves out')
wide = b''.join(blake3(p.tobytes()).digest() for p in planes[:200]) + k[o:].tobytes()
m = pack([1]) + blake3(b'', derive_key_context='pq shielded testagg').digest() + wide
for id, rank, slots, bits in LINES:
    c, shape = load('c.%d' % id), {65: SEAL, 16: BIG, 17: BIG, 18: MID}.get(id, POOL)
    h, p = blake3(pack(shape) + c[4:6].tobytes()), 8
    for q in range(64):
        n, z = int(c[p]), int(c[p + 1])
        e = p + 2 + n + 4 * z
        if e > len(c) or z != (c[p + 1 + n] if n else 0):  # the digest leaves out z, the end of the last row
            sys.exit(f'c.{id}: the rows of matrix {q} do not end at its last entry')
        h.update(c[p:p + 1].tobytes() + c[p + 2:e].tobytes())
        p = e
    if p != len(c):
        sys.exit(f'c.{id}: words after the last matrix')
    h.update(wide * (shape[8] == 7) + narrow)
    m += pack([id, rank, rank, slots, bits]) + h.digest()
ok = hashlib.blake2b(m, digest_size=32, person=b'pqreg').digest() == open(d + '/key', 'rb').read()
print('registry key:', 'equal' if ok else 'DIFFERENT')
sys.exit(not ok)
