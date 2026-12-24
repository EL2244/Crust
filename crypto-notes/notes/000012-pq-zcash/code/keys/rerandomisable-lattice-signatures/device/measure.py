# Runs the signer on the vectors of shared/shifted-keys, compares the bytes, and reports cycles and memory. Usage: measure.py [signatures a build]
from test import *
import multiprocessing as mp2
from attack import left
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
SIGS, _, _, _, ALL, PASS = map(int, re.search(r'full pooled.*?\[(.*?)\]', open('../runs.out').read())[1].split(','))
ask = lambda v, mode=1, q=None: request(mode, v[2], v[5][130:], v[4], v[3], v[5] if q is None else q)
def one(a):
  e, v = a; r = em.run(e, ask(v)); m = r['marks']
  return r['out'][:r['cnt'][-1]] == v[7] and len(r['cnt']) - 2 == v[6], m[-2][1] - m[0][1], r['cnt'][:-2], [(b[1] - a[1]) / 1e6 for a, b in zip(m, m[1:]) if b[0] == 5], r['stack'], (m[2][1] - m[1][1]) / 1e6
if __name__ == '__main__':
  V = vectors(N); P = mp2.Pool(int(os.environ.get('PROCS', 4)))
  for runs, name in ((2, 'setup and accepted trial twice'), (3, 'setup and every trial twice'), (1, 'once')):
    e = image('build/m%d.elf' % runs, runs, '-DREPORT'); R = P.map(one, [(e, v) for v in V]); c = np.array([r[1] for r in R]) / 1e6; t = sum((r[3] for r in R), []); o = sum((r[2] for r in R), []); info = em.run(e, ask(V[0]))
    # the number of trials is geometric: the mean and, by resampling, the percentile follow from the costs of the two kinds of failed trial at the rates of ../runs.out
    X = np.array([[1, r[2].count(1), r[2].count(2)] for r in R]); w = np.linalg.lstsq(X, c, rcond=None)[0]; g = np.random.default_rng(1); n = g.geometric(SIGS / ALL, 10**6) - 1; late = g.binomial(n, (PASS - SIGS) / (ALL - SIGS)); sim = w[0] + w[1] * (n - late) + w[2] * late
    print('%s: %d of %d replies equal; trials %.2f, of which %.3f pass the exact test; million cycles: mean %.1f, 99th percentile %.0f; from the fitted costs %.1f and %.0f; setup %.2f, a trial %.2f (%.2f to %.2f), first success %.1f'
      % (name, sum(r[0] for r in R), N, len(o) / N, 1 - o.count(1) / len(o), c.mean(), np.percentile(c, 99), w @ [1, (ALL - PASS) / SIGS, (PASS - SIGS) / SIGS], np.percentile(sim, 99), R[0][5], np.mean(t), min(t), max(t), w[0]))
    print('  flash %d bytes, RAM %d + stack %d' % (info['flash'], info['ram'], max(r[4] for r in R)) + '; words left unwiped after a signature: %d' % left(e, ask(V[0])), flush=True)
  e = image('build/m.elf'); x = [em.run(e, request(3, v[2])) for v in V[:20]]; k = [em.run(e, request(0, v[2])) for v in V[:20]]; a, b = (dict(em.run(e, ask(V[0], m))['marks']) for m in (1, 2))
  def word(ex):
    t = host.unpack(ex[:-64], 23).reshape(6, 256); h = t + 32 >> 6; pl = np.zeros((13, 256), np.int64)
    for p in range(102): pl[p // 8] |= (h[p % 6] >> p // 6 & 1) << p % 8
    return host.H(196, F('salt', ex[-64:] + host.pack(t - (h << 6) + 32, 6), 64) + pl.astype(np.uint8).tobytes())
  print('exports equal %d of 20, %.2f million cycles; key words equal %d of 20, %.2f; known-answer test %.2f' % (sum(r['out'][:4480] == v[8] for r, v in zip(x, V)), dict(x[0]['marks'])[98] / 1e6, sum(r['out'][:32] == word(v[8]) for r, v in zip(k, V)), dict(k[0]['marks'])[98] / 1e6, (b[98] - a[98]) / 1e6))
  r = em.run(e, ask(V[0])); tot = sum(r['fn'].values()); print('share of Keccak %.2f, of the transforms %.2f' % (sum(r['fn'][f] for f in ('kfo', 'ul', 'il')) / tot, sum(r['fn'][f] for f in ('ntt', 'ntt2', 'intt', 'intt2')) / tot))
  os.environ['WS'] = '1'; print('slowdown with flash wait states %.2f and %.2f' % em.run(e, ask(V[0]))['waits']); del os.environ['WS']
  q = V[0][5]; res = [em.run(e, ask(V[0], 1, a))['cnt'][0] for a in [q[:i] + bytes([q[i] ^ 1]) + q[i + 1:] for i in range(len(q))] + [q[:-1], q + b'\0', b'']]
  print('a bit flipped in each byte of the request, and three wrong lengths: refusals by code', {c: res.count(c) for c in sorted(set(res))})
  def named(test):   # a draw whose norms of r and e meet the test, named with its true digest
    s, t, k0, kappa = key(V[0][2])
    for n in range(10**5):
      a = q[:1] + n.to_bytes(64, 'little') + q[65:]; r, x, t1, _, _ = shift(t, kappa, a)
      if t1.max() < Q // 512 and test(int((r * r).sum()), int(((2 * x + 1) ** 2).sum())): break
    pl = np.zeros((11, 256), np.int64); kd = PID
    for p in range(84): pl[p // 8] |= (t1[p % 6] >> p // 6 & 1) << p % 8
    for i in range(22): kd = hashlib.shake_128(kd + pl.astype(np.uint8).tobytes()[128 * i:128 * i + 128] + bytes([16, a[97], i, 0, 0, 0, 0])).digest(32)
    return em.run(e, ask(V[0], 1, a[:98] + kd + a[130:]))['cnt'][0]
  a, b, c, d = map(num, ('R1L', 'R1H', 'R2L', 'R2H'))
  print('a draw named with its true digest: code %d if it passes; r too short %d, too long %d; e too short %d, too long %d' % tuple(map(named, (lambda r, x: a <= r <= b and c <= x <= d,
    lambda r, x: r < a and c <= x <= d, lambda r, x: r > b and c <= x <= d, lambda r, x: a <= r <= b and x < c, lambda r, x: a <= r <= b and x > d))))
