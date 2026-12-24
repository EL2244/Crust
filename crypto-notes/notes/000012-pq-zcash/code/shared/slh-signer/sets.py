# Parameter sets, images and the comparison with OpenSSL 3.5.
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + '/../device-kit', HERE + '/../mldsa-signer']
from kit import *; from openssl import call; from blake3 import blake3
SHAPE = {'128f': (16, 66, 22, 6, 33), '128s': (16, 63, 7, 12, 14), '192f': (24, 66, 22, 8, 33)}
def sources(name, plain=False):
  """The files and flags of the signer for a set such as SHA2-128f."""
  h, s = name.split('-'); f = '-DN=%d -DFULL=%d -DLAYERS=%d -DA=%d -DTREES=%d -DSHAKE=%d' % (*SHAPE[s], h == 'SHAKE') + ' -DPLAIN_C' * plain
  return [HERE + '/slh.c'] + [KIT + '/' + x for x in ([] if h == 'SHAKE' else ['sha2.c'] + ['sha256.s', 'sha512.s'] * (not plain))], f
def image(name, passes=2, plain=False, flags='-O2'): s, f = sources(name, plain); return bare('build/%s-%d%d.elf' % (name, passes, plain), s, '%s -DPASSES=%d %s' % (f, passes, flags))
def reference(name, seed, m, sign=True, seeds=None, options='deterministic:1'):
  """The public key and the signature. seeds: the 3n bytes themselves."""
  n = SHAPE[name[-4:]][0]; c = 'openssl genpkey -algorithm SLH-DSA-%s -pkeyopt hexseed:%s -out k && openssl pkey -in k -pubout -outform DER' % (name, (seeds or blake3(seed).digest(3 * n)).hex())
  status, o = call(c + sign * (' && openssl pkeyutl -sign -rawin -inkey k -in m' + ''.join(' -pkeyopt ' + x for x in options.split())), m=m)
  assert status == 0, 'needs OpenSSL 3.5'; o = o[18:]
  return (o[:2 * n], o[2 * n:]) if sign else o
