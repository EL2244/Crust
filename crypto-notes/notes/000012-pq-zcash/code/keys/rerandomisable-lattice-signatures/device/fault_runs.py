# Fault runs on the signer. Usage: fault_runs.py [requests for each census]
from test import *
from faults import *
import collections
from attack import calls, sending
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1; PROCS = int(os.environ.get('PROCS', 4)); show = lambda C: '; '.join('%s %d' % x for x in sorted(C.items()))
FZ, F0 = tab('FZ'), tab('F0')
def decode(sig):
  """z0 and z1"""
  x = int.from_bytes(sig[3840:3844], 'big'); sig += b'\1'; it = iter(sig[3844:]); o = []
  for n in range(256 + 2560):
    f = F0 if n < 256 else FZ; v = x & 32767; s = next(i for i in range(len(f) - 1) if f[i + 1] > v); x = (f[s + 1] - f[s]) * (x >> 15) + v - f[s]; o.append(s)
    while x < 1 << 23: x = x << 8 | next(it, 1)
  return np.array(o[:256]) - 8, ((np.array(o[256:]) - 16 << 12) + host.unpack(sig[:3840], 12)).reshape(10, 256)
def valid(v, outs): return list(map(int, sp.check_output('%s/shifted-keys/target/release/many verify' % SH, input=''.join('%s %s %s\n' % (v[8].hex(), v[5].hex(), o.hex()) for o in outs), text=True, shell=True).split()))
def learned(v, x, good, out):
  """polynomials of x1 that follow from the output, alone or with the honest reply for the same random word"""
  found = set(); w = np.frombuffer(out[:len(out) // 1024 * 1024], '<i4').reshape(-1, 256).astype(np.int64)
  for j, u in enumerate(w[:10]):
    if (u == x[j]).all() or (host.cen(host.intt(u)) == x[j]).all(): found.add(j)
  if x[0].astype('<i2').tobytes() in out: found |= set(range(10))
  if len(out) == len(good):
    (a, b), (c, d) = decode(good), decode(out)
    for j in range(10):
      q = host.div(b[j] - d[j], a - c) if (a != c).any() else None
      if q is not None and (q == x[j]).all(): found.add(j)
  return len(found)
def census(v, x, t, J, where=None):
  good = t.clean['out']; res = t.run([job(*j) for j in J]); C = collections.Counter(); odd = [r['out'] for r in res if len(r['out']) == len(good) and r['out'] != good]; ok = dict(zip(odd, valid(v, odd)))
  for j, r in zip(J, res):
    o = r['out']
    if o == good: k = 'same reply'
    elif v[2] in o: k = 'seed sent'
    elif len(o) >= 65536: k = 'trap or hang'   # stray writes to the emulator's own port
    elif len(o) <= 1 or r['cnt'][-2:] == [6, 1]: k = 'trap or hang' if r['status'] else 'halt' if o[-1:] == b'\6' else 'refusal'
    else: n = learned(v, x, good, o); k = ('another valid signature' if ok.get(o) else 'other bytes') + (', %d of 10 secret polynomials' % n if n else '')
    C[k] += 1
    if where is not None and k not in ('same reply', 'halt', 'refusal', 'trap or hang', 'another valid signature'): where[k, t.fn(j[0][2])] += 1
  return C
BLOCK = 30664   # where the work area holds the block of randomness in use
STREAM = [int(u) for u in host.unpack(host.shake(bytes(2), 48000), 32)]; CS = np.array(tab('CS')); FORMS = np.array([CS[(np.arange(256) + 64 * t) * (2 * a + 1) & 511] for a in range(128) for t in range(4)])
def succeeds(x, t1, m):
  """the exact test, the spectral test and the norm"""
  k = np.array(m['k']); z = m['y'] + host.mul(k, x); w = (rows(np.r_[m['y'][:10], np.array(m['y0'])[None]]) - host.mul(np.array(m['y0']), 512 * t1) + m['y'][10:]) % Q
  u = z[10:] - host.cen(w - GAM * m['w1']); return m['passed'] and abs(FORMS @ (m['y0'] + k)).max() <= num('T1C') and (z[:10] ** 2).sum() + (u * u).sum() <= num('B2S')
V = vectors(64); ask = lambda v: request(1, v[2], v[5][130:], v[4], v[3], v[5]); phase = lambda t, mark: [i + 1 for i, m in enumerate(t.clean['marks']) if m[0] == mark]
for runs, name in ((1, 'once'), (2, 'setup and accepted trial twice'), (3, 'setup and every trial twice')):
  e = image('build/f%d.elf' % runs, runs, '-DREPORT -mllvm -ifcvt-limit=0'); print(name); A, S, M, G, X, L, where = (collections.Counter() for _ in range(7)); read = kept = 0
  for v in [v for v in V if v[6] == 2][:N]:
    t = Target(e, ask(v), slack=4, procs=PROCS); x = secret(v)[0]; W = t.sym['signer_work']; p3 = phase(t, 3)[-1]; p7 = phase(t, 7)[0]
    # the random word of one step changes in the accepted trial, and the device's random source repeats
    A += census(v, x, t, [[mem(p3, t.sym['moved'], i, W + BLOCK + 4 * k + 3, 128)] for i in (40, 120, 200) for k in range(34)])
    S += census(v, x, t, [[skip(p, a, R.randint(1, k))] for p, a, k in t.sites if R.random() < (.02 if t.fn(a) in ('kfo', 'ntt', 'intt', 'ntt2', 'intt2') else .5 if p < p7 else 1)], where)
    wt = [k for p, a, k in t.sites]; pick = lambda: (lambda p, a, k: (p, a, R.randint(1, k)))(*R.choices(t.sites, wt)[0])
    M += census(v, x, t, [[mem(*pick(), R.choice([W + R.randrange(t.ram), 0x20040000 - 1 - R.randrange(1000)]), 1 << R.randrange(8))] for _ in range(1000)], where)
    G += census(v, x, t, [[reg(*pick(), R.randrange(15), 1 << R.randrange(32))] for _ in range(1000)], where)
    X += census(v, x, t, [[reg(p7, t.sym['port_send'], 1, r, 1 << b)] for r in (0, 1) for b in range(16)])
    first = sending(t, p7)
    C = [(p, a, to) for f in {t.fn(a) for _, a, _ in t.sites} - {'kfo'} for a, to in calls(t, f) for p in {p for p, b, _ in t.sites if b == a} if p < p7]
    L += census(v, x, t, [[reg(p, t.sym[to], 1, 14, (a + 4) ^ first)] for p, a, to in C])
    r = t.run([job(mem(1, t.sym['signer_sign'], 1, t.sym['cell'] + i // 8, 1 << i % 8, CLEAR)) for i in range(256)]); read += sum((y['out'] != t.clean['out']) << i for i, y in enumerate(r)) == int.from_bytes(v[2], 'little')
    # a jump past the wipes: a call that signer_sign makes returns to the end of the frame
    end = max(a for p, a, _ in t.sites if t.fn(a) == '_start' and p == phase(t, 98)[0] - 1); a = calls(t, 'signer_sign', 'sign')[0][0]
    r = t.run([job(reg(1, t.sym['sign'], 1, 14, (a + 4) ^ end), dump=True), job(dump=True)]); kept += [x[0].astype('<i2').tobytes() in y['ram'] for y in r] == [True, False]
    t.close()
  print('  a bit of the block of randomness, during the steps of the accepted trial:', show(A)); print('  skips:', show(S)); print('  a bit of RAM:', show(M)); print('  a bit of a register:', show(G))
  if runs > 1: print('  where these three found something:', '; '.join('%s in %s %d' % (*k, n) for k, n in sorted(where.items())))
  print('  a bit of the address or length sent:', show(X)); print('  return to the code that sends:', show(L))
  print('  seed read by 256 bit resets: %d of %d; the shifted secret stays in RAM after a jump past the wipes: %d of %d' % (read, N, kept, N))
  # The seed of the first trial's stream is not absorbed, so the host knows the trial's randomness. The device's reaction shows whether the trial gave a signature.
  C = collections.Counter(); wrong = 0
  for v in V[:24]:
    t = Target(e, ask(v), slack=4, procs=1); o = t.run([job(skip(phase(t, 3)[0], calls(t, 'sp_seed', 'sp_absorb')[0][0]))])[0]['out']; t.close(); x, t1, mu = secret(v); m = trial(x, t1, mu, STREAM)
    q = [host.div(b - y, np.array(m['k'])) for b, y in zip(decode(o)[1], m['y'])] if len(o) > 1 else []
    C['the trial %s, and the device %s' % ('succeeds' if succeeds(x, t1, m) else 'fails', 'halts' if not q else 'sends x1' if all(a is not None and (a == b).all() for a, b in zip(q, x)) else 'replies')] += 1
    y = np.array([R.sample(list(a), 256) for a in x]); wrong += succeeds(y, t1, trial(y, t1, mu, STREAM)) != succeeds(x, t1, m)
  print('  first trial on randomness that the host knows, 24 keys: %s; another secret of the same length would change the outcome in %d' % (show(C), wrong), flush=True)
  n = 0   # the same skip at every trial: a lasting fault
  for v in V[:8]:
    t = Target(e, ask(v), slack=30, procs=1); r = t.run([job(skip(phase(t, 3)[0], calls(t, 'sp_seed', 'sp_absorb')[0][0], 0))])[0]; t.close(); x, t1, mu = secret(v)
    m = trial(x, t1, mu, [int(u) for u in host.unpack(host.shake(struct.pack('<H', len(r['cnt']) - 3), 48000), 32)]); z0, z1 = decode(r['out']); n += all((host.div(b - y, z0 - m['y0']) == a).all() for a, b, y in zip(x, z1, m['y']))
  print('  the same skip in every trial gives x1 for %d of 8 keys' % n, flush=True)
