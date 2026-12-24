# Writes kat_answers.h, from a direct transcription of the functions of FIPS 205 and the public key that OpenSSL computes.
import hashlib, struct; from sets import *
def answer(name):
  n, full, d, a, k = SHAPE[name[-4:]]; s = blake3(bytes(32)).digest(3 * n); sk, prf, pub = s[:n], s[n:2 * n], s[2 * n:]; pk = reference(name, bytes(32), bytes(32), sign=False)
  root = pk[n:]; m = bytes(34); big = hashlib.sha256 if n == 16 else hashlib.sha512; B = big().block_size
  if name.startswith('SHAKE'):
    T = lambda t, z, i, x: hashlib.shake_256(pub + bytes(16) + struct.pack('>4I', t, 0, z, i) + x).digest(n)
    R = hashlib.shake_256(prf + pub + m).digest(n); dg = hashlib.shake_256(R + pub + root + m).digest(n)
  else:
    T = lambda t, z, i, x: (big if z else hashlib.sha256)(pub.ljust(B if z else 64, b'\0') + bytes(9) + struct.pack('>B3I', t, 0, z, i) + x).digest()[:n]
    import hmac; R = hmac.new(prf, pub + m, big).digest()[:n]; dg = big(R + pub + big(R + pub + root + m).digest() + bytes(4)).digest()[:n]
  v = [T(3, 0, i, T(6, 0, i, sk)) for i in range(1 << a)]
  for z in range(1, a + 1): v = [T(3, z, i, v[2 * i] + v[2 * i + 1]) for i in range(len(v) // 2)]
  return bytes(x ^ y ^ w for x, y, w in zip(v[0], root, dg))
o = '// written by kat.py\n'
for name in ('SHA2-128f', 'SHA2-128s', 'SHA2-192f', 'SHAKE-128f', 'SHAKE-128s'):
  w = answer(name); n, _, d, _, _ = SHAPE[name[-4:]]
  o += '#if N == %d && LAYERS == %d && SHAKE == %d\n#define KAT_ANSWER {%s}\n#endif\n' % (n, d, name[2] == 'A' and name[3] == 'K', ', '.join('0x%08x' % x for x in struct.unpack('<%dI' % (n // 4), w)))
open(HERE + '/kat_answers.h', 'w').write(o)
