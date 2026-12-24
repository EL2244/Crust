#!/usr/bin/env python3
# rebatch.py select BLOCKS RECORDS SIZE all:N|STATEMENT : writes part.0, .. with the first N records, or with the records of
#   the statement's payments that lie outside batches 0 and 1; prints the numbers of the parts
# rebatch.py cells BLOCKS BATCH : appends the cells to a new batch
import struct, sys
SLOTS = 1024
def slots(blocks):  # item of V -> (listed part, cell), over the six batches
    for k in range(6):
        b = open(f'{blocks}/batch.{k}', 'rb').read()
        for i in range(SLOTS):
            yield k, b[64 * i:64 * i + 32], b[len(b) - 66 * (SLOTS - i):][:66]
if sys.argv[1] == 'cells':
    cell = {item: c for _, item, c in slots(sys.argv[2])}
    b = open(sys.argv[3], 'rb').read()
    open(sys.argv[3], 'ab').write(b''.join(cell[b[64 * i:64 * i + 32]] for i in range(SLOTS)))
else:
    blocks, records, size, which = sys.argv[2], open(sys.argv[3], 'rb'), int(sys.argv[4]), sys.argv[5]
    if which.startswith('all:'):
        chosen = range(int(which[4:]))
    else:
        listed = lambda p: (lambda s: [s[16 + 64 * i:48 + 64 * i] for i in range(struct.unpack_from('<Q', s)[0] // 2)])(open(p, 'rb').read())
        left = set(listed(which)) - {c[:32] for k, _, c in slots(blocks) if k < 2}
        chosen = [i for i, part in enumerate(listed(f'{blocks}/statement.6144')) if part in left]
    for k in range(0, len(chosen), SLOTS):
        with open(f'part.{k // SLOTS}', 'wb') as g:
            for i in chosen[k:k + SLOTS]:
                records.seek(size * i)
                g.write(records.read(size))
        print(k // SLOTS)
