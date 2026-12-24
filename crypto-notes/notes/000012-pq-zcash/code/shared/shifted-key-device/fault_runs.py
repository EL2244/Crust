# Fault runs on the signers of schemes 1 and 3. Usage: fault_runs.py [requests for each census]
from build import *
from attack import *
import random, collections
os.chdir(HERE); N = int(sys.argv[1]) if len(sys.argv) > 1 else 1; PROCS = int(os.environ.get('PROCS', 4)); R = random.Random(1)
show = lambda C: '; '.join('%s %d' % x for x in sorted(C.items()))
def target(e, s, trials, slack):
  while True:
    c = Case(s, R)
    if len(em.run(e, c.input)['cnt']) - 2 == trials: t = Target(e, c.input, slack=slack, procs=PROCS); return c, t, t.clean['out']
def census(c, t, good, J):
  C = collections.Counter(); W = collections.Counter()
  for j, r in zip(J, t.run([job(*j) for j in J])):
    k = c.kind(good, r); C[k] += 1
    if k not in ('same reply', 'halt', 'refusal', 'trap or hang'): W[k, t.fn(j[0][2])] += 1
  return C, W
phase = lambda t, mark, last=True: [i + 1 for i, m in enumerate(t.clean['marks']) if m[0] == mark][-1 if last else 0]
for s, name in ((1, 'one message'), (3, 'shifted twice')):
  for runs in (1, 2):
    e = image('build/f%d%d.elf' % (s, runs), s, runs, 0, '-DREPORT -mllvm -ifcvt-limit=0'); print('%s, %d run%s' % (name, runs, 's' * (runs > 1)))
    A, B, M, S, G, X, L = (collections.Counter() for _ in range(7)); where = collections.Counter(); read = lasting = 0
    for n in range(N):
      c, t, good = target(e, s, 2, 15 if runs == 1 else 3);   # a run is cut off at this multiple of the honest time
      W = t.sym['signer_work']; p3 = phase(t, 3)
      # one coefficient of A y is moved by 2^18 before it is rounded, in the accepted trial
      pc = calls(t, 'commit', 'row_of')[0][0] + 4
      A += census(c, t, good, [[mem(p3, pc, R.randint(1, 8), W + 216 + 7168 + 4 * R.randrange(256) + 2, 4)] for _ in range(100)])[0]
      # the branch that ends the loop of trials
      k = calls(t, 'sign', 'keep_w1')[0][0]; J = [[skip(p, a, 1)] for p, a, _ in t.sites if t.fn(a) == 'sign' and p == phase(t, 5) - 1 and a < k]; t.limit *= 10; B += census(c, t, good, J)[0]; t.limit //= 10
      # a skip at every instruction of every phase, at a random one of its executions; a twentieth of those in the hash and transform kernels
      J = [[skip(p, a, R.randint(1, k))] for p, a, k in t.sites if t.fn(a) not in ('kfo', 'ntt', 'intt', 'b3_short') or R.random() < .05]; a, b = census(c, t, good, J); S += a; where += b
      # a bit of RAM or of a register flipped at a random moment
      wt = [k for p, a, k in t.sites]; top = 0x20040000; pick = lambda: (lambda p, a, k: (p, a, R.randint(1, k)))(*R.choices(t.sites, wt)[0])
      a, b = census(c, t, good, [[mem(*pick(), R.choice([W + R.randrange(t.ram), top - 1 - R.randrange(1000)]), 1 << R.randrange(8))] for _ in range(1500)]); M += a; where += b
      a, b = census(c, t, good, [[reg(*pick(), R.randrange(15), 1 << R.randrange(32))] for _ in range(1500)]); G += a; where += b
      # each bit of the address and the length of the reply
      p7 = phase(t, 7); X += census(c, t, good, [[reg(p7, t.sym['port_send'], 1, r, 1 << b)] for r in (0, 1) for b in range(16)])[0]
      # a jump: a call returns to the code that sends the reply
      first = sending(t, p7)
      J = [[reg(p, t.sym[to], 1, 14, (a + 4) ^ first)] for f in {t.fn(a) for _, a, _ in t.sites} - {'kfo'} for a, to in calls(t, f) for p in {p for p, b, _ in t.sites if b == a} if p < p7]
      L += census(c, t, good, J)[0]
      # a lasting fault: the seed of the masks is never absorbed
      t.limit *= 30; o = t.run([job(skip(phase(t, 3, False), calls(t, 'sp_seed', 'sp_absorb')[0][0], 0))])[0]; z = c.S.parse(o['out']); y = c.S.mask(b'', len(o['cnt']) - 3)
      lasting += c.S.verify(c.p['t1'], c.p['mu'], o['out']) and all((host.div(z[1][j] - y[j], z[0]) - c.p['r'][j] - c.p['a'][j] == c.x[j]).all() for j in range(7))
      r = t.run([job(mem(1, t.sym['signer_sign'], 1, t.sym['cell'] + i // 8, 1 << i % 8, CLEAR)) for i in range(256)])
      read += sum((x['out'] != good) << i for i, x in enumerate(r)) == int.from_bytes(c.seed, 'little'); t.close()
    print('  commitment moved in the accepted trial:', show(A)); print('  skip near the end of the accepted trial:', show(B)); print('  skip at each instruction:', show(S))
    print('  a bit of RAM:', show(M)); print('  a bit of a register:', show(G))
    if runs > 1: print('  where the three found something:', '; '.join('%s in %s %d' % (*k, v) for k, v in sorted(where.items())))
    print('  a bit of the address or length sent:', show(X)); print('  return to the code that sends:', show(L)); print('  seed read by 256 bit resets: %d of %d; s1 from one valid row, if a skip lasts through all trials: %d of %d' % (read, N, lasting, N), flush=True)
