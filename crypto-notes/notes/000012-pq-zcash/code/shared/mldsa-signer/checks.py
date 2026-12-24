# Each check of the device's verifier is needed: a signature that breaks only that check is refused by the three verifiers, and passes once the check is deleted from mldsa.h.
import os, sys, random; HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, '../device-kit')
from kit import *; from mldsa import *; import openssl
KERNELS = [KIT + '/' + f for f in ('shake.c', 'ntt_asm.s', 'mac_asm.s', 'sparse_asm.s')]
def signature(s, sk, m, want):
  """The first signature, under counted randomness, whose hints satisfy want."""
  for i in range(9999):
    g = s.sign(sk, m, b'', i.to_bytes(32, 'little'))[0]; h = bytearray(g[-s.omega - s.k:])
    if want(h): return g[:-len(h)], h
def long_z(s, sk, m):
  """Signed with the key, with z a little past its bound."""
  t = Set(10 * s.k + s.l); t.beta = 0
  for i in range(9999):
    g = t.sign(sk, m, b'', i.to_bytes(32, 'little'))[0]; z = s.parse(g)[1]
    if abs(z).max() >= s.g1 - s.beta and t.check(sk[2], s.Y, m, b'', g): return g
def padding(s, sk, m): g, h = signature(s, sk, m, lambda h: h[-1] < s.omega); h[s.omega - 1] = 1; return g + h
def repeated(s, sk, m):
  """The last hint is listed twice."""
  g, h = signature(s, sk, m, lambda h: h[-2] < h[-1] < s.omega); h[h[-1]] = h[h[-1] - 1]; h[-1] += 1; return g + h
def falling(s, sk, m):
  """A row has no hints, and its count falls below the one before. Such rows turn up only in ML-DSA-87."""
  empty = lambda h: [i for i in range(s.omega + 1, len(h)) if h[i] == h[i - 1] > 0]
  if s.k == 8: g, h = signature(s, sk, m, empty); h[empty(h)[0]] -= 1; return g + h
CASES = [('z past its bound', long_z, 'if (bad >> 31) return 2;', 'bad = 0;'), ('a hint listed twice', repeated, 'if (at > f && x->hint[at - 1] >= x->hint[at]) return 1;', ';'),
         ('nonzero padding after the hints', padding, 'if (x->hint[at]) return 1;', ';'), ('a falling count of hints', falling, 'e < at || ', '')]
for n in (44, 65, 87):
  s = Set(n); R = random.Random(n); m = R.randbytes(32); pk, sk = s.keygen(R.randbytes(32)); s.Y = s.expand(pk)[1]; e = link('build/whole%d.elf' % n, ['verify_test.c'] + KERNELS, '-DSET=%d' % n)
  g = s.sign(sk, m, b'', bytes(32))[0]; assert em.run(e, m + pk + g)['cnt'] == [0] and s.verify(pk, m, b'', g) and openssl.verify(n, pk, m, b'', g), 'an honest signature is refused'
  def without(old, new):
    os.makedirs('build/cut', exist_ok=True); t = open('mldsa.h').read(); assert t.count(old) == 1; open('build/cut/mldsa.h', 'w').write(t.replace(old, new)); open('build/cut/v.c', 'w').write(open('verify_test.c').read())
    return link('build/cut/v.elf', ['build/cut/v.c'] + KERNELS, '-DSET=%d' % n)
  for name, make, old, new in CASES:
    g = make(s, sk, m)
    if g is None: continue
    g = bytes(g); print(n, name + ': accepted by the device %s, mldsa.py %s, OpenSSL %s; by the device without the check %s' % (em.run(e, m + pk + g)['cnt'] == [0], s.verify(pk, m, b'', g), openssl.verify(n, pk, m, b'', g), em.run(without(old, new), m + pk + g)['cnt'] == [0]), flush=True)
  z = np.zeros((s.l, 256), np.int64); g = bytes(s.ct) + pack(s.g1 - z, s.zb) + bytes(s.omega + s.k)
  print(n, 'a signature made with no key: accepted by the device %s; without the last comparison %s' % (em.run(e, m + pk + g)['cnt'] == [0], em.run(without('(bad | differ(d, x->ct, CT))', 'bad'), m + pk + g)['cnt'] == [0]), flush=True)
e = bare('build/ctx.elf', ['plain.c'] + KERNELS, '-DSET=44 -DCHECK=2')
for k in (255, 256): print('a context of %d bytes: code %d, %d bytes sent' % (k, *em.run(e, request(1, bytes(32), aux=bytes(k)))['cnt']))
