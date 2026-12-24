# Writes kat_answers.h: for each set the first seed whose signature on itself takes one attempt, and a digest of tr and the signature.
import struct; from blake3 import blake3; from mldsa import *
o = '// written by kat.py\n'
for n in (44, 65, 87):
  s = Set(n); i = 0
  while True:
    i += 1; x = struct.pack('<I28x', i); pk, sk = s.keygen(x); g, a = s.sign(sk, x, b'', x)
    if a == 1: break
  o += '#if SET == %d\n#define KAT_SEED %d\n#define KAT_ANSWER {%s}\n#endif\n' % (n, i, ', '.join('0x%08x' % w for w in struct.unpack('<4I', blake3(sk[2] + g).digest(16))))
open('kat_answers.h', 'w').write(o)
