#!/usr/bin/env python3
"""pack.py IMAGE RECORDS DIR [groups [TABLE]] : writes the first groups of RECORDS, repeated if more are asked for, to DIR/records,
and two lists: DIR/list, whose plain tail is TABLE or else the anchors in use, and DIR/list-marked, with a full table and a bound for each group."""
import hashlib, sys
from files import *
h, sec = sections(open(sys.argv[1], 'rb').read())
v, b = Program(sec[16]).rec, open(sys.argv[2], 'rb').read()
size = v + Program(sec[15]).rec
have = len(b) // size
n = int(sys.argv[4]) if sys.argv[4:] else have
groups = [b[i % have * size:(i % have + 1) * size] for i in range(n)]
if sys.argv[5:]:
    t = open(sys.argv[5], 'rb').read()
    anchors = [t[i:i + 32] for i in range(0, len(t), 32)]
else:
    anchors = list(dict.fromkeys(g[32:64] for g in groups))
index = {a: j for j, a in reversed(list(enumerate(anchors)))}
items = b''.join(g[:32] + g[v:v + 32] for g in groups)
write = lambda name, b: open(sys.argv[3] + '/' + name, 'wb').write(b)
head = lambda tail: n.to_bytes(4, 'little') + (len(tail) // 32).to_bytes(4, 'little') + items + tail
write('records', b''.join(groups))
write('list', head(b''.join(anchors)))
table = anchors + [hashlib.sha256(b'%d' % i).digest() for i in range(len(anchors), 8192)]
bounds = b''.join(min(8191, index[g[32:64]] + i % 3 * 1000).to_bytes(2, 'little') for i, g in enumerate(groups))
write('list-marked', head(b''.join(table) + bounds + bytes(-len(bounds) % 32) + b'\xff' * 32))
