# Tests the signer against the exact model and the reference, and reports cycles and memory. Usage: run.py [signatures a build]
from model import *
import random, multiprocessing as par
from attack import left
os.chdir(HERE); N = int(sys.argv[1]) if len(sys.argv) > 1 else 300; R = random.Random(1); BUILD = bytes(range(32))
ask = lambda v, i, mode=1: request(mode, v[0], v[1][:32], i.to_bytes(32, 'little'), BUILD, v[2])
def one(a): e, v, i = a; r = em.run(e, ask(v, i)); m = r['marks']; return r['out'][:r['cnt'][-1]], m[-2][1] - m[0][1], m, r['stack'], r['cnt']
def model(a): S, v, i = a; return sign(S, v, BUILD, i.to_bytes(32, 'little'))
def single(S, e, v, w):
  m = trial(S, v, w); r = em.run(e, ask(v, 0).ljust(1024, b'\0') + struct.pack('<%dI' % len(w), *w)); o = r['out']; t = dict(r['marks'])
  B = [mp.mpf(int.from_bytes(o[i:i + 28], 'little')) * mp.power(2, struct.unpack('<i', o[i + 28:i + 32])[0]) for i in (0, 32, 64, 96)]; err = max(abs(B[0] / B[1] / m['p'][0] - 1), abs(B[2] / B[3] / m['p'][1] - 1))
  y = np.frombuffer(o[128 + S.m2:], '<i2' if S.d == 128 else '<i4')[:9 * 256].reshape(9, S.d, -1).transpose(0, 2, 1).reshape(-1, S.d); k = 5 * 256 // S.d
  same = (np.r_[y[:S.l1], y[k:k + S.l2]] == m['y']).all() and o[128:128 + S.m2] == m['w'].astype(np.uint8).tobytes() and (r['cnt'][-1] == 0) == m['passed']
  return same and (err < 2.0**-180 or abs(m['y']).max() > 20 * S.s2), err, t[5] - t[3] - r['fn']['challenge'] - r['fn']['small_mul'], m
if __name__ == '__main__':
  P = par.Pool(int(os.environ.get('PROCS', 4))); rand = lambda: [R.getrandbits(32) for _ in range(7500)]
  for n in (1, 2, 3):
    S = Set(n); V = requests(S, N); a, b = S.B
    print('set %s: draws are kept at rates %.3f and %.3f; nu <= %.5f; mass outside the support <= 2^%.0f' % ('I' * n, a.rate, b.rate, mp.mpf(S.nu), mp.log(mp.mpf(S.tail), 2)))
    e = link('build/t%d.elf' % n, [HERE + '/test.c'] + sources('build/t.d', S)[1:], flags_of('build/t.d', 1)); res = [single(S, e, V[i], rand()) for i in range(10)]
    print('  random streams: %d of 10 trials equal the model; both ratios within 2^%.0f of the exact ones' % (sum(r[0] for r in res), mp.log(max(r[1] for r in res), 2))); res = []
    for blk, at in ((a, 20), (b, -700)):
      for u in [int(x) + k for x in np.cumsum(blk.m[::-1])[:-1] for k in (-1, 0)] + [0, 2**32 - 1]:
        w = rand(); i = at % (2 * len(trial(S, V[0], w)['kept'])) & ~1; w[i] = u; w[i + 1] &= (2 << blk.kb) - 1; res.append(single(S, e, V[0], w))
    print('  both ends of each cell of the two tables: %d of %d trials equal the model' % (sum(r[0] for r in res), len(res)))
    kept = trial(S, V[0], rand())['kept']; cut = [i for i, c in enumerate(np.cumsum(kept)) if c == S.m1][0] + 1; res = []
    for v in V[:8]:   # other nonces and keys with the same pattern of kept and discarded draws
      u = rand(); m = trial(S, v, u)['kept']; c = [i for i, x in enumerate(np.cumsum(m)) if x == S.m1][0] + 1; w = []
      for pat, lo, hi in ((kept[:cut], 0, c), (kept[cut:], c, len(m))):
        yes = iter([i for i in range(lo, hi) if m[i]]); no = [i for i in range(lo, hi) if not m[i]]; w += sum((u[2 * i:2 * i + 2] for i in (next(yes) if k else R.choice(no) for k in pat)), [])
      res.append(single(S, e, v, w + rand()[:100]))
    t = [r[2] for r in res]; print('  8 keys and nonces with one pattern of discarded draws: cycles outside the expansion of the challenge differ by %d' % (max(t) - min(t)))
    k = min(N, 40); T = P.map(model, [(S, V[i], i) for i in range(k)]); want = encode(S, [t for t, _ in T])
    for runs, name in ((1, 'once'), (2, 'setup and accepted trial twice'), (3, 'setup and every trial twice')):
      e = image('build/s%d%d.elf' % (n, runs), S, runs, '-DREPORT'); r = P.map(one, [(e, v, i) for i, v in enumerate(V)]); info = em.run(e, ask(V[0], 0)); c = np.array([x[1] for x in r]) / 1e6
      tr = np.array([len([y for y in x[4][:-2] if y != 100]) for x in r]); ky = np.array([v[4] for v in V]); X = np.c_[np.ones(N), tr, ky]; w = np.linalg.lstsq(X, c, rcond=None)[0]
      g = np.random.default_rng(1); sim = w[0] + w[1] * g.geometric(1 / (S.M * float(mp.mpf(S.nu))), 10**6) + w[2] * g.geometric(1 / ky.mean(), 10**6)
      print('  %s: %d of %d replies equal the model, %d of %d verify after the shift; trials %.1f; million cycles: mean %.0f; from the fitted costs %.0f, 99th percentile %.0f; a trial %.2f, a try of the key %.2f; flash %d, RAM %d + stack %d'
        % (name, sum(x[0] == y and t[1] == z for x, y, t, z in zip(r, want, T, tr)), k, sum(check(S, [x[0] for x in r])), N, tr.mean(), c.mean(), sim.mean(), np.percentile(sim, 99), w[1], w[2], info['flash'], info['ram'], max(x[3] for x in r)), flush=True)
    q = V[0][2]; alter = lambda a: em.run(e, request(1, V[0][0], V[0][1][:32], bytes(32), BUILD, a))['cnt'][-2]
    print('  key digest equal: %s; words left unwiped after a signature: %d; a request with another message, or of another length, is refused: %s' % (em.run(e, request(0, V[0][0]))['out'][:S.lam] == V[0][3],
      left(e, ask(V[0], 0)), all(alter(a) == 1 for a in (q[:-S.lam] + bytes([q[-S.lam] ^ 1]) + q[1 - S.lam:], q[:-1], q + b'\0', b''))))
