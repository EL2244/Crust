#!/usr/bin/env python3
# blocks.py DIR room batches count
# Makes test blocks from the batch files DIR/b0, b1, ... (1,024 pairs of items | proof | for each slot D, anchor, two
# bytes), which are used in turn. The anchors are those of DIR/table. Writes DIR/in-ROOM (the given number of batches) and
# DIR/list-ROOM.i for i < count: D and the signature item of ROOM slots, chosen and ordered at random. The file
# DIR/statement-ROOM.i has the same list and the table in the form that the tower's block proof reads.
# The files in-first, list-first and statement-first hold all of b0, for programs that take the slots in their order.
import glob
import random
import re
import struct
import sys

SLOTS = 1024
folder, (room, batches, count) = sys.argv[1], map(int, sys.argv[2:5])
names = sorted((f for f in glob.glob(folder + '/b*') if re.search(r'/b\d+$', f)), key=lambda f: int(f.rsplit('b', 1)[1]))
files = [open(f, 'rb').read() for f in names]
lift = lambda b, i: b[len(b) - 66 * (SLOTS - i):][:64]
table = open(folder + '/table', 'rb').read()
used = [files[i % len(files)] for i in range(batches)]
open('%s/in-%d' % (folder, room), 'wb').write(b''.join(used))
groups = [lift(b, i)[:32] + b[64 * i + 32:64 * i + 64] for b in used for i in range(SLOTS)]
for i in range(count):
    chosen = b''.join(random.Random(i).sample(groups, room))
    open('%s/list-%d.%d' % (folder, room, i), 'wb').write(chosen)
    open('%s/statement-%d.%d' % (folder, room, i), 'wb').write(
        struct.pack('<2Q', 2 * room, len(table) // 32) + chosen + table)
print('room %d: %d batches, %d distinct groups in them, %d anchors' % (room, batches, len(set(groups)), len(table) // 32))
cells = files[0][-66 * SLOTS:]
indices = lambda i: b''.join(cells[66 * j + 64:66 * j + 66] for j in range(i, i + 8)) if i % 8 == 0 else b''
first = b''.join(groups[:SLOTS])
open(folder + '/in-first', 'wb').write(files[0][:-66 * SLOTS] + b''.join(lift(files[0], i) + indices(i) for i in range(SLOTS)))
open(folder + '/list-first', 'wb').write(first)
open(folder + '/statement-first', 'wb').write(struct.pack('<2Q', 2 * SLOTS, len(table) // 32) + first + table)
