# Compares single trials with the exact model, on random streams and on streams crafted to reach every cell of the tables, and checks their time.
from model import *
import random, subprocess as sp
os.chdir(HERE); R = random.Random(1)
def vectors(n): return [[int(x) if i in (0, 6) else bytes.fromhex(x) for i, x in enumerate(l.split())] for l in sp.check_output('cargo run -q --release --manifest-path %s/shifted-keys/Cargo.toml --bin many -- vectors %d' % (SH, n), shell=True, text=True).splitlines()]
def secret(v): s, t, k0, kappa = key(v[2]); r, e, t1, sr, mu = shift(t, kappa, v[5]); return np.r_[s[:10] + r, s[10:] - e], t1, mu
if __name__ == '__main__':
  V = vectors(8); e = link('build/test.elf', [HERE + '/test.c'] + sources('build/test.d')[1:], '-Ibuild/test.d -I%s/shifted-key-device -DRUNS=1' % SH)
  big = lambda b: mp.mpf(int.from_bytes(b[:28], 'little')) * mp.power(2, struct.unpack('<i', b[28:])[0] - 224)
  def run(v, w, steps=None):
    m = trial(*secret(v), w, steps); n = 256 + 2 * len(m['kept']); w = w[:n] + m['used'] + w[n + 256:]
    r = em.run(e, request(1, v[2], v[5][130:], v[4], v[3], v[5]).ljust(512, b'\0') + struct.pack('<%dI' % len(w), *w)); o = r['out']
    same = list(struct.unpack('<256b', o[64:320])) == m['y0'] and list(struct.unpack('<256i', o[320:1344])) == m['k'] and o[1344:2880] == m['w1'].astype(np.uint8).tobytes() and (r['cnt'][1] == 0) == m['passed']
    if os.environ.get('FN'): print({k: c for k, c in r['fn'].items() if k in ('sweep', 'trial', 'coin', 'mask', 'survey', 'power', 'normal', 'mantissas', 'close_inner', 'setup')})
    err = max(abs(big(o[:32]) / m['num'] - 1), abs(big(o[32:64]) / m['den'] - 1)); t = dict(r['marks'])
    return same and err < 2.0 ** -174, err, t[5] - t[3], m, r['cnt'][1]
  rand = lambda: [R.getrandbits(32) for _ in range(12000)]
  res = [run(V[i % 8], rand()) for i in range(40)]
  print('random streams: %d of 40 trials equal the model, %d pass; products within 2^%.1f of the exact ones' % (sum(r[0] for r in res), sum(r[3]['passed'] for r in res), mp.log(max(r[1] for r in res), 2)))
  ends = lambda w: [int(x) + d for x in np.cumsum(w)[:-1] for d in (-1, 0)] + [0, 2**32 - 1]
  a, b = ends(M0), ends(MX[::-1]); res = []
  for i in range(0, len(a), 2):   # a few extreme words in each stream, with the draw kept
    w = rand(); w[5], w[200] = a[i:i + 2]
    u = b[i // 2]; w[300] = u; w[301] &= 16383; w[9000] = u; w[9001] &= 16383
    res.append(run(V[i // 2 % 8], w))
  print('both ends of each of the %d and %d cells of the mask tables: %d of %d trials equal the model' % (len(M0), len(MX), sum(r[0] for r in res), len(res)))
  w = rand(); w[256:256 + 80] = sum(([3 << 30, v | s << 13 | n << 14] for v in (0, 1, 8191, 4000, 77) for s in (0, 1) for n in (0, 2**18 - 1, 2**18 - 2, 2**17)), [])
  res = [run(V[0], w)] + [run(V[s], rand(), lambda i, c: int(c[(i + s) % 8]) - (i >> 3 & 1) if i % 37 == s else R.getrandbits(31)) for s in range(8)]
  print('zero, signs and the cap of n; both ends of the cells of a step: %d of %d equal' % (sum(r[0] for r in res), len(res)))
  w = rand(); n = 256 + 2 * len(trial(*secret(V[0]), w)['kept']); res = [run(v, w[:n] + rand()[:300]) for v in V for _ in range(4)]
  print('one mask, 8 keys, fresh words for the steps and the test: cycles', sorted({r[2] for r in res}), 'outcomes', sorted({r[4] for r in res}))
  kept = trial(*secret(V[0]), w)['kept']; res = []
  for v in V:   # other masks with the same pattern of kept and discarded draws
    u = rand(); m = trial(*secret(v), u)['kept']; yes = iter([i for i, k in enumerate(m) if k]); no = [i for i, k in enumerate(m) if not k]
    res.append(run(v, u[:256] + sum((u[256 + 2 * i:258 + 2 * i] for i in (next(yes) if k else R.choice(no) for k in kept)), []) + rand()[:1000]))
  print('8 other masks with the same pattern of discarded draws: cycles', sorted({r[2] for r in res}), 'all equal the model', all(r[0] for r in res))
  W = [w for w in (rand() for _ in range(150)) if not trial(*secret(V[0]), w)['bad']]
  print('damage to n coefficients of one polynomial of the mask, on %d streams: w > W0 is found / the trial passes' % len(W))
  for kind, name in enumerate(('zero', 'constant', 'repeated')):
    for follow in (0, 1):
      out = lambda n, w: em.run(e, request(1, V[0][2], V[0][5][130:], V[0][4], V[0][3], V[0][5]).ljust(508, b'\0') + bytes([n, kind, follow, 0]) + struct.pack('<%dI' % len(w), *w))['cnt'][1]
      print('  %s, %s:' % (name, 'weights follow' if follow else 'weights stay'), '; '.join('n = %d: %d / %d' % (n, o.count(3), o.count(0)) for n in (1, 2, 4, 16, 128) for o in [[out(n, w) for w in W]]))
