# Device totals that the pages build from single calls, in millions of cycles. The calls of ML-DSA-87 are read from run.out.
import os, sys, re; HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, '../device-kit'); from kit import *
row = {l.split()[1]: [float(x) for x in re.findall(r'[\d.]+', l.split(None, 3)[3])] for l in open('run.out') if re.match(r'87  (small|least|fast|shared) ', l)}
m = dict(em.run(link('build/calls.elf', ['calls.c', KIT + '/mlkem.c', KIT + '/shake.c']), b'')['marks']); enc, kmac = (m[2] - m[1]) / 1e6, (m[3] - m[2]) / 1e6
print('one ML-KEM-1024 encapsulation %.2f, one KMAC256 call %.3f' % (enc, kmac))
print('\nhidden standard signatures: KeyGen, Sign and Verify; the handle; totals with the handle when the accepted attempt, or all but the handle, is repeated; RAM')
for k, (g, h, s, _, v, a, _, b, _, _, _, ram) in row.items(): print('%-7s %5.1f %5.1f %5.1f %5.1f %6d' % (k, g + s + v, h, a + h, b + h, ram))
print('\nstandard parts: four KeyGen, two Sign and one Verify; three key digests, one encapsulation and 30 KMAC calls; both')
for k in ('fast', 'small', 'least'): g, h, s, _, v = row[k][:5]; x, y = 4 * g + 2 * s + v, 3 * h + enc + 30 * kmac; print('%-7s %5.1f %5.1f %5.1f' % (k, x, y, x + y))
print('\nwallet options: 32 key generations, each with four KMAC calls, once and twice')
for k in ('small',): g = 32 * (row[k][0] + 4 * kmac); print('%-7s %5.1f %5.1f' % (k, g, 2 * g))
