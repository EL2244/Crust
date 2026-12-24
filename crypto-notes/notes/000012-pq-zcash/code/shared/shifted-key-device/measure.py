# Runs each signer on the vectors of ../shifted-keys, compares the bytes, and reports cycles and memory. Usage: measure.py [signatures a build]
import subprocess as sp, multiprocessing as mp, numpy as np
from build import *
from attack import left
os.chdir(HERE); N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
def vectors(n):
  o = sp.check_output('cargo run -q --release --manifest-path ../shifted-keys/Cargo.toml --bin shifted-keys -- vectors %d' % n, shell=True, text=True)
  return [[int(x) if i in (0, 4) else bytes.fromhex(x) for i, x in enumerate(l.split())] for l in o.splitlines()]
MSG = {1: 132, 2: 131, 3: 200}
def ask(v, mode=1): q = v[3]; return request(mode, v[2], q[MSG[v[0]]:MSG[v[0]] + 32], image=q[1:33], aux=q)
def one(a):
  e, v = a; r = em.run(e, ask(v)); m = r['marks']; n = r['cnt'][-1]
  return r['out'][:n] == v[5] and len(r['cnt']) - 2 == v[4], m[-2][1] - m[0][1], r['cnt'][:-2], m, r['stack'], r['fn']
if __name__ == '__main__':
  V = vectors(N); P = mp.Pool(int(os.environ.get('PROCS', 4)))
  names = {1: 'one message (tower)', 2: 'one message (debt)', 3: 'shifted twice'}
  for s in (1, 2, 3):
    S = host.Scheme(s); v = [x for x in V if x[0] == s]
    for runs, fixed in ((2, 0), (2, 1), (1, 0)):
      e = image('build/s%d%d%d.elf' % (s, runs, fixed), s, runs, fixed, '-DREPORT'); R = P.map(one, [(e, x) for x in v])
      c = np.array([r[1] for r in R]) / 1e6; t = np.array([len(r[2]) for r in R]); info = em.run(e, ask(v[0]))
      # cycles = fixed part + a cost for each trial; the number of trials is geometric, and a failed trial's cost depends on the test that stops it
      X = np.array([[1] + [r[2].count(k) for k in range(2, 17)] for r in R]); w = np.linalg.lstsq(X, c, rcond=None)[0]
      pz, pw = 1 - (2 * S.beta + 1) / (2 * S.g), (2 * (host.G2 - S.beta) - 1) / (host.Q / 16); ok = [pz ** 256] * 7 + [pw ** 256] * 8
      p = np.array([np.prod(ok[:k]) * (1 - ok[k]) for k in range(15)]); g = np.random.default_rng(1); n = g.geometric(1 - p.sum(), 10 ** 6) - 1
      cost = np.cumsum(np.r_[0, w[1:][g.choice(15, n.sum(), p=p / p.sum())]]); sim = w[0] + np.diff(np.r_[0, cost[np.cumsum(n)]])
      print('%s, %d run%s%s: %d of %d replies equal; trials %.2f (expected %.2f); million cycles: mean %.1f, 99th percentile %.0f; from the fitted costs %.1f and %.0f (fit within %.3f); first success %.2f, a failed trial %.2f to %.2f'
        % (names[s], runs, 's' * (runs > 1), ', all tests' * fixed, sum(r[0] for r in R), len(R), t.mean(), 1 / (1 - p.sum()), c.mean(), np.percentile(c, 99), sim.mean(), np.percentile(sim, 99), abs(X @ w - c).max(), w[0], w[1:].min(), w[1:].max()))
      if fixed:   # functions whose cycles are not fixed by the number of trials
        T = np.c_[np.ones(len(R)), t]; off = {f: np.abs(y - T @ np.linalg.lstsq(T, y, rcond=None)[0]).max() for f in R[0][5] for y in [np.array([r[5].get(f, 0) for r in R], float)]}
        print('  time varies with more than the number of trials only in', ', '.join(sorted(f for f in off if off[f] > .5)))
      print('  flash %d bytes, RAM %d + stack %d' % (info['flash'], info['ram'], max(r[4] for r in R)) + '; words left unwiped after a signature: %d' % left(e, ask(v[0])))
    e = image('build/s%d.elf' % s, s); x = [em.run(e, request(3, y[2])) for y in v[:20]]; k = [em.run(e, request(0, y[2])) for y in v[:20]]; a, b = (dict(em.run(e, ask(v[0], m))['marks']) for m in (1, 2))
    print('  exports equal %d of 20, %.2f million cycles; key words equal %d of 20, %.2f; known-answer test %.2f' % (sum(r['out'][:5952] == y[6] for r, y in zip(x, v)), dict(x[0]['marks'])[98] / 1e6,
      sum(r['out'][:32] == S.word(y[6]) for r, y in zip(k, v)), dict(k[0]['marks'])[98] / 1e6, (b[98] - a[98]) / 1e6))
    os.environ['WS'] = '1'; print('  slowdown with flash wait states %.2f and %.2f' % em.run(e, ask(v[0]))['waits']); del os.environ['WS']
    q = v[0][3]; flip = lambda i: q[:i] + bytes([q[i] ^ 1]) + q[i + 1:]; res = []
    for i in range(len(q)):
      r = em.run(e, request(1, v[0][2], q[MSG[s]:MSG[s] + 32], image=q[1:33], aux=flip(i))); res.append(r['cnt'][0])
    for a in (q[:-1], q + b'\0', b''): res.append(em.run(e, request(1, v[0][2], q[MSG[s]:MSG[s] + 32], image=q[1:33], aux=a))['cnt'][0])
    print('  a bit flipped in each byte of the request, and three wrong lengths: refusals by code', {c: res.count(c) for c in sorted(set(res))})
    named = lambda *w: em.run(e, request(1, v[0][2], bytes(32), image=q[1:33], aux=S.plan(v[0][6], q[1:33], bytes(32), bytes(160), want=w)['request']))['cnt'][0]
    print('  a try named with its true digest: code %d if it passes, %d with t1 out of range' % (named(True, True), named(False, True)) + (', %d with e out of range' % named(True, False) if s == 3 else ''))
    if s == 3:   # only draws of two or three rows are well formed
      rows = lambda n: q[:161] + bytes([n]) + q[162:167] + b'\0' + q[168:232] + bytes(32 * n)
      print('  a draw of 0, 1, 2, 3 or 4 rows with other words: codes', [em.run(e, request(1, v[0][2], q[200:232], image=q[1:33], aux=rows(n)))['cnt'][0] for n in range(5)])
