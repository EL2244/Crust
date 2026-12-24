"""Bytes of handle, entry, handshake, header and stream record."""

import random
from model import *

R = random.Random(1)
rb = R.randbytes
for j in (2, 4, 8):
    h = Handle(rb(32), 0, j)
    eta, loc, ent = h.seal()
    blob = open_handle(eta, ent, 0, rb(32), rb(32))[1]
    print('mode %s: handle %d, entry %d, handshake %d' % (h.mode, len(eta), len(ent), sum(map(len, blob or ()))))
print('header', len(note(rb(32), rb(32), 0, 0, 1, 0, b'', b'')[0][2]), 'stream head', len(build_block(0, [])[2]))
for B in (4097, 15000, 37500):
    outs, _, st = build_block(1, [(rb(32), 0, rb(16)) for _ in range(B)])
    _, _, u, by, _ = read_stream(st)
    assert all(prefix(outs[i][2][:8], u) == p for p in by for i, _, _ in by[p])
    print('B = %d: %.2f bytes a record' % (B, (len(st) - 43) / B))
