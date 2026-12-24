#!/usr/bin/env python3
# false_child.py records out : the first 1,024 records, with another signature item in slot 3
# false_child.py hollow program share : keeps only the first part of the constraints of the wallet proofs' verifier
# false_child.py block batch b0 out : appends the slots' other data to a batch, and lists its first 512 slots
import struct
import sys

SLOTS = 1024
if sys.argv[1] == 'hollow':
    data, at, out = open(sys.argv[2], 'rb').read(), 24, []
    for i, size in enumerate((24, 56, 4, 4, 8, 8, 16, 16, 48)):  # lists 3 and 8 hold the constraints
        count = struct.unpack_from('<Q', data, at)[0]
        keep = int(count * float(sys.argv[3])) if i in (3, 8) else count
        out.append(struct.pack('<Q', keep) + data[at + 8:at + 8 + size * keep])
        at += 8 + size * count
    open(sys.argv[2], 'wb').write(data[:24] + b''.join(out))
elif sys.argv[1] == 'block':
    batch, cells = open(sys.argv[2], 'rb').read(), open(sys.argv[3], 'rb').read()[-66 * SLOTS:]
    open(sys.argv[4], 'wb').write(batch + cells)
    open(sys.argv[4] + '.list', 'wb').write(b''.join(cells[66 * i:66 * i + 32] + batch[64 * i + 32:64 * i + 64] for i in range(512)))
else:
    size = struct.unpack_from('<I', open('union.prog', 'rb').read(16), 12)[0]
    records = bytearray(open(sys.argv[1], 'rb').read(size * SLOTS))
    records[3 * size + 40] ^= 1
    open(sys.argv[2], 'wb').write(records)
