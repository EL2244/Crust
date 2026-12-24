# The signers of schemes 2 and 3 inside the wallet shell: a default payment from reset to wipe. Usage: whole.py [payments]
from build import *
sys.path.insert(0, HERE + '/../device-shell'); import re, shell, wallet as w, random, numpy as np, multiprocessing as mp
os.chdir(HERE); N = int(sys.argv[1]) if len(sys.argv) > 1 else 200; host.CHAIN = w.CHAINID
def wide(acct, c):
  """a payment of c groups, with c payees; for c = 100, one group and a transparent input"""
  R = random.Random(c); x = None
  if c == 100: c = 1; x = w.Section(900, 50, [R.randbytes(32)], [[0, 890, 1, R.randbytes(32)]], ks=[0])
  y = [w.Payee(w.stranger(R).address(w.idx(R.randbytes(32))), 1000, b'invoice', R.randbytes(32)) for _ in range(c)]
  return w.Plan(acct, R, [w.coin(acct, R, 1500) for _ in range(c)], y, 500 * c - 100, 100, 100, till=1056, section=x).close()
def one(a):
  s, e, d, export, build, n = a; S = host.Scheme(s); p = w.default_payment(d.acct, n) if n >= 0 else wide(d.acct, -n); R = random.Random(n)
  q = S.plan(export, build, p.msg(), R.randbytes(128) + p.txid()); p.aux = q['request']; r = shell.run(e, p.request(), d.seed); r['reply'] = r['reply'][:4672 + len(q['tau'])]
  return r['code'] == 0 and S.verify(q['t1'], q['mu'], r['reply'][-4672:]) and r['reply'][:-4672] == q['tau'], r['at'], r['cnt'][:3], r['ram'], r['flash'], r['code']
if __name__ == '__main__':
  P = mp.Pool(int(os.environ.get('PROCS', 4)))
  for s, name in ((2, 'one message (debt)'), (3, 'shifted twice')):
    kat = int(open(image('build/k.elf', s) + '.d/constants.h').read().split()[-1][:-1])
    for m in ('', ' -DMEASURE'):
      e = shell.build('build/w%d.elf' % s, sources('build/w.d', s, kat), '-Ibuild/w.d -I%s -DSCHEME=%d -DRUNS=2 -DFIXED=0 -DROWS=2 -DKAT_IN_SIGN=1 -DKECCAK_STACK -DSTACK_IN_WORK%s' % (HERE, s, m), lane=shell.LANE_IN_WORK, ram=20000 if m else 16384, shell='-DKECCAK_STACK')
      d = shell.Device(e, bytes(range(32))); S = host.Scheme(s); export = S.export(w.H(31, w.H(208, w.L(87, d.seed), 0, 0), 5, 1)); assert S.word(export) == d.key
      fl = em.image(e)[1]; at = shell.symbols(e)['image_digest'] - 0x08000000
      R = P.map(one, [(s, e, d, export, fl[at:at + 32], n) for n in range(N if not m else 4)]); t = lambda a, b: np.array([r[1][b] - r[1][a] for r in R]) / 1e6
      if m:
        y = shell.symbols(e); x = P.map(one, [(s, e, d, export, fl[at:at + 32], -c) for c in (2, 5, 12, 100)])
        print('  RAM: static %d, stack %d in the self-tests, %d while signing, %d with a transparent signature as well; the checks run on a stack inside the static part' % (y['_bss_end'] - y['_ram'], max(r[2][0] for r in R), max(r[2][2] for r in R + x[:3]), x[3][2][2]))
      else:
        x = P.map(one, [(s, e, d, export, fl[at:at + 32], -c) for c in (2, 5, 12, 100)])
        print('%s: %d of %d replies verify; million cycles: tests %.2f, key %.2f, checks and screen %.2f, signer %.1f, whole %.1f (99th percentile %.0f); flash %d' % (name, sum(r[0] for r in R), N,
        t(0, 70).mean(), t(70, 73).mean(), t(73, 74).mean(), t(74, 98).mean(), t(0, 99).mean(), np.percentile(t(0, 99), 99), R[0][4]))
      if not m:
        a, b, k = map(float, re.search(re.escape(name) + r', 2 runs:.*?fitted costs ([\d.]+) and (\d+)[\s\S]*?known-answer test ([\d.]+)', open('measure.out').read()).groups()); k += (t(0, 99) - t(74, 98)).mean()
        print('  with the fitted costs of measure.out: whole %.1f, 99th percentile %.0f' % (a + k, b + k))
      if not m: print('  in 16,384 bytes, payments of 2, 5 and 12 groups with as many payees, and one with a transparent signature:', ', '.join('signed, checks %.1f million cycles' % ((r[1][74] - r[1][73]) / 1e6) if r[0] else 'refused %d' % r[5] for r in x))
    e = shell.build('build/x.elf', sources('build/w.d', s, kat), '-Ibuild/w.d -I%s -DSCHEME=%d -DRUNS=2 -DFIXED=0 -DROWS=2 -DKAT_IN_SIGN=1 -DMEASURE' % (HERE, s), lane=shell.LANE_IN_WORK, ram=40000); y = shell.symbols(e)
    depth = lambda q: shell.run(e, q, d.seed, 1)['cnt'][0]; room = int.from_bytes(em.image(e)[1][y['signer_work_len'] - 0x08000000:][:4], 'little')
    print('  that stack: %d bytes while the key word is made, of %d free; at most %d in payments, of %d free' % (depth(w.ask_single(1)), room - 6232, max(depth(wide(d.acct, c).request()) for c in (1, 12, 100)), room - 4640))
