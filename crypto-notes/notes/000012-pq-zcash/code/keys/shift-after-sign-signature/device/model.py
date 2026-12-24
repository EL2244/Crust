# The device's signing loop in exact numbers.
from build import *
import hashlib
shake = lambda x, n: hashlib.shake_256(x).digest(n)
def mul(a, b): c = np.convolve(a, b); c[:len(a) - 1] -= c[len(a):]; return c[:len(a)]
def trial(S, v, words):
  it = iter(words); y = []; den = 1; kept = []; d = S.d
  for b, m in zip(S.B, (S.m1, S.m2)):
    ends = np.cumsum(b.m[::-1]); m += len(y)
    while len(y) < m:
      u, w = next(it), next(it); x = b.cells - 1 - int(np.searchsorted(ends, u, 'right')); t = w & (1 << b.kb) - 1; neg = w >> b.kb & 1; z = x << b.kb | t; n = b.n(x, t)
      kept.append(w >> b.kb + 1 < n and bool(z or not neg))
      if kept[-1]: y.append(-z if neg else z); den *= b.m[x] * n
  y = np.array(y).reshape(-1, d); y1, y2 = y[:S.l1], y[S.l1:]; E = lambda a, b: mp.exp(-mp.mpf(int(a)) / (2 * S.s1**2) - mp.mpf(int(b)) / (2 * S.s2**2))
  U = lambda: sum(next(it) << 32 * i for i in range(6)) / mp.mpf(2)**192
  p1 = mp.mpf(S.K) * E((y1 * y1).sum(), (y2 * y2).sum()) / den; ok = U() < p1 and max((y1 * y1).sum(), (y2 * y2).sum()) < 2**36
  f = (np.array([sum(mul(S.A[i, j], y1[j]) for j in range(S.l1)) for i in range(S.l2)]) + y2) % S.q; w = (2 * f * S.J + S.q) // (2 * S.q) % S.J
  h = shake(b'H' + S.pid + w.astype(np.uint8).tobytes() + v[2][4:4 + S.lam] + v[5] + v[1], 800); sg = int.from_bytes(h[:8], 'little'); c = np.zeros(d, np.int64); b = iter(h[8:])
  for i in range(d - S.k, d): j = next(x & d - 1 for x in b if x & d - 1 <= i); c[i] = c[j]; c[j] = 1 - 2 * (sg & 1); sg >>= 1
  cs = np.array([mul(c, s) for s in v[6].reshape(-1, d)]); e = cs * (2 * y + cs); p2 = E(e[:S.l1].sum(), e[S.l1:].sum()) / S.M
  return dict(passed=bool(U() < p2 and ok), p=(p1, p2), y=y, z=y + cs, w=w, kept=kept, cs=cs)
def sign(S, v, build, rnd):
  q = v[2]; L = S.lam; seed = shake(b'n' + v[0] + S.pid + build + q[:4] + v[3] + q[4 + L:68 + L] + rnd + q[4:4 + L] + v[5] + v[1], 64)
  for j in range(128 * S.M):
    t = trial(S, v, map(int, np.frombuffer(shake(seed + struct.pack('<H', j), 30000), '<u4')))
    if t['passed']: return t, j + 1
def encode(S, T): return [bytes.fromhex(l) for l in sp.check_output([host_program(), str(S.n), 'requests', str(len(T)), 'encode'], input='\n'.join(ints(t['z'][:S.l1].flat) .replace(',', ' ') + ' ' + ints(t['w'].flat).replace(',', ' ') for t in T), text=True).split()]
