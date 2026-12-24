# The signer on the emulator: replies against OpenSSL and mldsa.py, altered signatures against both verifiers, and millions of cycles.
import os, sys, random; HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, '../device-kit')
from multiprocessing import Pool; from kit import *; from mldsa import *; from fit import fit; import openssl; from blake3 import blake3
KERNELS = [KIT + '/' + f for f in ('shake.c', 'ntt_asm.s', 'mac_asm.s', 'sparse_asm.s')]; RHO = H(b'shared matrix', 32); RUNS = 300
LAYOUT = {'small': '', 'least': '-DKEEP_T=0', 'fast': '-DMATRIX=2 -DKEEP_S=1', 'shared': '-DMATRIX=1', 'shared+s': '-DMATRIX=1 -DKEEP_S=1'}
def one(a):
  n, shared, e2, e3, i = a; s = Set(n); r = random.Random(i); xi, m, rnd = r.randbytes(32), r.randbytes(32), r.randbytes(32); ctx = r.randbytes(i % 9)
  pk, sk = s.keygen(xi, RHO if shared else None); g, k = s.sign(sk, m, ctx, rnd); u, v = (em.run(e, request(1, xi, m, rnd, aux=ctx)) for e in (e2, e3))
  ok = u['out'][:s.pk + s.sig] == v['out'][:s.pk + s.sig] == pk + g and (openssl.verify(n, pk, m, ctx, g) if shared else openssl.sign(n, xi, m, ctx, rnd) == (pk, g))
  return ok, k, dict(u['marks']), dict(v['marks']), u['flash'], u['ram'] + u['stack']
def altered(a):
  n, e, i = a; s = Set(n); r = random.Random(i); m = r.randbytes(32); pk, sk = s.keygen(r.randbytes(32)); g = bytearray(m + pk + s.sign(sk, m, b'', bytes(32))[0]); h = len(g) - s.omega - s.k
  if i % 4 == 1: g[r.randrange(len(g))] ^= 1 << r.randrange(8)
  if i % 4 == 2: g[r.randrange(h, len(g))] ^= 1 << r.randrange(8)
  if i % 4 == 3: j = r.randrange(h, h + 20); g[j], g[j + 1] = g[j + 1], g[j]
  g = bytes(g); d = em.run(e, g)['cnt'][0] == 0; x = (g[32:32 + s.pk], g[:32], b'', g[32 + s.pk:]); return d, d == s.verify(*x) == openssl.verify(n, *x)
if __name__ == '__main__':
  P = Pool(int(os.environ.get('PROCS', 4)))
  print('set layout    equal  KeyGen handle  Sign (p99)  Verify | with the accepted attempt repeated (p99), with all repeated (p99) | test  flash    RAM')
  for n in (87, 65, 44):
    os.makedirs('build/%d' % n, exist_ok=True); a = pack(Set(n).matrix(RHO), 24) + bytes(4)
    open('build/%d/matrix.h' % n, 'w').write('static const u8 shared_rho[32] = {%s};\nstatic const u8 shared_a[] __attribute__((aligned(4))) = {%s};\n' % (','.join(map(str, RHO)), ','.join(map(str, a))))
    for name, f in LAYOUT.items():
      if n != 87 and name[0] == 's' and name != 'small': continue
      e2, e3 = (bare('build/%d%s%d.elf' % (n, name, c), ['plain.c'] + KERNELS, '-DSET=%d -DCHECK=%d -Ibuild/%d %s' % (n, c, n, f)) for c in (2, 3)); k = em.run(e2, request(0, bytes(32))); km = dict(k['marks'])
      R = P.map(one, [(n, 'shared' in name, e2, e3, i) for i in range(RUNS)]); mean = lambda a, b: sum(x[2][b] - x[2][a] for x in R) / RUNS / 1e6
      t = dict(em.run(e2, request(2, bytes(32)))['marks'])[98] - dict(em.run(e2, request(1, bytes(32)))['marks'])[98] if 'shared' not in name else 0
      print('%d  %-8s %2d/%d %6.2f %6.2f %5.1f (%.1f) %6.2f | %5.1f (%.1f), %5.1f (%.1f) | %4.1f %6d %6d' % (n, name, sum(x[0] for x in R), RUNS, mean(0, 1), (km[98] - km[1]) / 1e6,
        *fit([(x[1], x[2][2] - x[2][1]) for x in R], n)[:2], mean(2, 3), *fit([(x[1], x[2][98]) for x in R], n)[:2], *fit([(x[1], x[3][98]) for x in R], n)[:2], t / 1e6, R[0][4], max(x[5] for x in R)), flush=True)
  for n in (87, 65, 44):
    e = link('build/v%d.elf' % n, ['verify_test.c'] + KERNELS, '-DSET=%d' % n); R = P.map(altered, [(n, e, i) for i in range(200)])
    print('%d  verifier: %d of 200 accepted (50 are unaltered), verdict as OpenSSL and mldsa.py in %d' % (n, sum(x[0] for x in R), sum(x[1] for x in R)), flush=True)
