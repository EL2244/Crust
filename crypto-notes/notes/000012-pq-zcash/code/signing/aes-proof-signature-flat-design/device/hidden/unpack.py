# Writes unpack.h: the inverse of pack, as the images of the 64 bits of a word.
import os, re
os.chdir(os.path.dirname(os.path.abspath(__file__)))
TO = [int(x, 16) for x in re.findall(r'\{(0x[0-9a-f]+),0x0\}', open('../../../../shared/aes-signer/device/tables32.h').read().split('TO[16]=')[1])[:8]]
def times_x(a): a <<= 1; return a ^ (1 << 64 | 0x1b) if a >> 64 else a
rows = []   # (pack of one input bit, that bit)
for j in range(8):
    for i in range(8):
        a = TO[i]
        for _ in range(j): a = times_x(a)
        rows.append([a, 1 << 8 * j + i])
for b in range(64):
    p = next(k for k in range(b, 64) if rows[k][0] >> b & 1); rows[b], rows[p] = rows[p], rows[b]
    for k in range(64):
        if k != b and rows[k][0] >> b & 1: rows[k] = [rows[k][0] ^ rows[b][0], rows[k][1] ^ rows[b][1]]
open('unpack.h', 'w').write('// written by unpack.py\nstatic const u64 UNPACK[64]={%s};\n' % ','.join(hex(r[1]) for r in rows))
