#!/usr/bin/env python3
# statements.py STATEMENT OUT SPEC : a statement made from the groups of another one.
# SPEC is first:N (the list repeated as often as needed), or keep:P (P percent of the groups, spread evenly).
import struct, sys
src, out, spec = sys.argv[1:]
b = open(src, 'rb').read()
n, nt = struct.unpack_from('<2Q', b)
groups = [b[16 + 64 * i:80 + 64 * i] for i in range(n // 2)]
table = b[16 + 32 * n:16 + 32 * (n + nt)]
kind, x = spec.split(':')
x = int(x)
if kind == 'first':
    groups = (groups * (x // len(groups) + 1))[:x]
else:
    groups = [g for i, g in enumerate(groups) if (i + 1) * x // 100 > i * x // 100]
open(out, 'wb').write(struct.pack('<2Q', 2 * len(groups), nt) + b''.join(groups) + table)
