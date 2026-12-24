#!/usr/bin/env python3
# make_formats.py levels.tsv top.prog out [live|position] [name prefix] : the format records of the block proof,
# 448 bytes each, from the level parameters that ../folded-tower-openings computes and the header of the program.
import struct, sys
levels, prog, out = sys.argv[1:4]
live = int((sys.argv[4:5] or ['live'])[0] == 'live')
prefix = (sys.argv[5:6] or ['top'])[0]
MARGIN = 4
C, H = struct.unpack('<2I', open(prog, 'rb').read(8))
rows = [l.split()[1:] for l in open(levels) if l.startswith('level\t' + prefix)]
data = b''
for g in range(len({r[0] for r in rows})):
    mine = [[int(x) for x in r[1:]] for r in rows if r[0] == prefix + str(g)]
    segments = ((4 * C + H + (3 >> g) + 1) << g) + 1
    ln = 8
    while segments > 2 << ln: ln += 1
    k, words, shape = ln + 5, [], ''
    for l, R, l0, n, msg, t, gq, gf, samples, coded in mine:
        fold = R if l else 1
        if l: k -= fold
        assert l or l0 == ln + 17
        words += [fold, n >> k, k, t, gq, gf - MARGIN, samples, 0]
        shape += '(%d,%d,%d,%d)' % (fold, (n >> k + 4).bit_length() - 1 if l else n >> k, gq, gf - MARGIN)
    last = -(-256 * segments >> ln + 5 - k)
    assert last == mine[-1][4], 'the program does not have the size that the levels assume'
    head = [g, 3, 1, live, MARGIN, -(-segments >> ln - 3), 1, ln, len(mine), last, g, 1]
    data += struct.pack('<84I', *(head + words + [0] * 72)[:84]) + shape.encode().ljust(112, b'\0')
open(out, 'wb').write(data)
