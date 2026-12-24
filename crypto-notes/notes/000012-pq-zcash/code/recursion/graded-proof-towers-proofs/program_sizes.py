# program_sizes.py FOLDER: the sizes that Assumption (program sizes) caps, read from a folder of circuit files
# (V.prog, S.prog, V.circ, S.circ, top.prog, as ../../systems/proof-tower-machine-checks/image/compile.py writes them).
import os, struct, sys
import numpy as np

read = lambda name: open(os.path.join(sys.argv[1], name), 'rb').read()

# ops, wires, plain terms, zeros, multiples, products, constants, maps, lane constraints
for name in ('V.prog', 'S.prog'):
    b, o, n, at = read(name), 24, [], []
    for size in (24, 56, 4, 4, 8, 8, 16, 16, 48):
        n.append(struct.unpack_from('<Q', b, o)[0])
        at.append(o + 8)
        o += 8 + n[-1] * size
    wires = np.frombuffer(b, np.uint8, n[1] * 56, at[1]).reshape(-1, 56)
    view = (wires[:, 0] == 0) | (wires[:, 0] == 3)
    ones = np.unpackbits(np.frombuffer(b, np.uint8, n[7] * 16, at[7])).reshape(-1, 128 * 128).sum(axis=1)
    gates = ones[wires[view, 4:8].copy().view('<u4')[:, 0]].mean()
    print(
        '%s: %d views (%d gates on average), %d multiples, %d products, %d terms in all; %d plain additions'
        % (name, view.sum(), gates, n[4], n[5], view.sum() + n[4] + n[5], n[2])
    )

for name in ('V.circ', 'S.circ'):
    a, o, total = np.frombuffer(read(name), '<u8'), 8, [0, 0]
    for single in (0, 1):
        for _ in range(32):
            total[single] += int(a[o + 1])
            o += 2 + int(a[o]) + 4 * int(a[o + 1])
    print('%s: %d terms of glue' % (name, (total[0] << int(a[4])) + total[1]))

b, o = read('top.prog'), 256
slots, extra, views, places, atoms, forms, entries, coefs = struct.unpack_from('<8I', b, 20)


def section(size, kind):
    global o
    a = np.frombuffer(b, kind, size // np.dtype(kind).itemsize, o)
    o += (size + 63) & -64
    return a


view, _, place, atom = (
    section(2048 * views, '<u8'),
    section(16 * coefs, '<u8'),
    section(8 * places, '<u4'),
    section(12 * atoms, '<u4').reshape(-1, 3),
)
_, entry = section(4 * forms + 4, '<u4'), section(8 * entries, '<u4').reshape(-1, 2)
S = [section(4 * x, '<u4') for x in (slots, slots, slots, extra)]
bits = (view.reshape(views, 128, 2) != 0).any(axis=2).sum(axis=1)
print(
    'top.prog: %d slots, %d pairs (form, kind), %d terms, %d with a coefficient other than 1, %d pairs (word, view) that read %d bits, %d pairs (place, view)'
    % (
        slots,
        sum(len(np.unique(s[s != 0])) for s in S),
        entries,
        (entry[:, 1] != 0).sum(),
        atoms,
        bits[place[2 * atom[:, 1] + 1]].sum(),
        places,
    )
)
