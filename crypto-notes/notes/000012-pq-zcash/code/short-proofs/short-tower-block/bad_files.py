#!/usr/bin/env python3
# bad_files.py FOLDER OUT : copies of a program and its formats, each with one fault; prints their names
import os, struct, sys
src, out = sys.argv[1:]
prog, fmt = (open(f'{src}/top.{x}', 'rb').read() for x in ('prog', 'fmt'))
h = struct.unpack_from('<64I', prog)
C, ns, nx, nview, nphi, natom, nform, nent, ncoef, nword, nop = (h[i] for i in (0, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15))
names = 'view coef phi atom fo ent a b c x op loc ct'.split()
sizes = [2048 * nview, 16 * ncoef, 8 * nphi, 12 * natom, 4 * nform + 4, 8 * nent, 4 * ns, 4 * ns, 4 * ns, 4 * nx, 4 * nop, 4 * nword, 4096 * C]
at, o = {}, 256
for n, z in zip(names, sizes): at[n], o = o, o + (z + 63 & -64)
get = lambda s, i: struct.unpack_from('<I', prog, at[s] + 4 * i)[0]
pads, free, row = h[45], h[47], h[22] + 5
def put(data, *edits):
    b = bytearray(data)
    for offset, value in edits: struct.pack_into('<I', b, offset, value)
    return bytes(b)
slot = lambda s, i, v: (at[s] + 4 * i, v)
cases = {
    'two-queries': (prog, put(fmt, (4 * 15, 2), (4 * 16, 5))),
    'no-queries': (prog, put(fmt, (4 * 15, 0))),
    'no-margin': (prog, put(fmt, (16, 0))),
    'fewer-samples': (prog, put(fmt, (4 * 18, 13))),
    'short-message': (prog, put(fmt, (20, 2))),
    'two-words-in-one-place': (put(prog, slot('loc', 9, get('loc', 8))), fmt),
    'live-bit-is-a-word': (put(prog, *[slot('a', e, get('b', 0)) for e in range(4)], slot('x', 15, get('b', 0)), slot('b', 0, get('a', 0))), fmt),
    'anchor-under-another-bit': (put(prog, slot('a', 2, get('a', 4))), fmt),
    'index-bit-is-a-word': (put(prog, slot('x', 0, get('x', pads + 100)), slot('x', pads + 100, get('x', 0))), fmt),
    'anchor-slot-on-an-odd-item': (put(prog, slot('a', 6, get('a', 4)), slot('b', 6, get('b', 4))), fmt),
    'pad-used-twice': (put(prog, slot('x', pads + 100, get('x', pads + 101))), fmt),
    'pad-read-by-a-row': (put(prog, slot('a', row, get('x', pads + 100))), fmt),
    'product-slot-holds-a-pad': (put(prog, slot('x', pads + 2, get('x', pads + 100))), fmt),
    'pad-slot-holds-an-item': (put(prog, slot('x', pads + 100, get('b', 0)), slot('b', 0, get('x', pads + 100))), fmt),
    'free-product-moved': (put(prog, (4 * 47, free - 1)), fmt),
    'cut-short': (prog[:-64], fmt),
}
for name, (p, f) in cases.items():
    os.makedirs(f'{out}/{name}', exist_ok=True)
    open(f'{out}/{name}/top.prog', 'wb').write(p)
    open(f'{out}/{name}/top.fmt', 'wb').write(f)
    print(name)
