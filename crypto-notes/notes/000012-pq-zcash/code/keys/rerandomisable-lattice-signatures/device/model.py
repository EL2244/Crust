# Appendix B in exact integers: one trial on a given stream of 32-bit words.
from build import *
from fractions import Fraction
import mpmath as mp; mp.mp.prec = 400
EC, MX, M0, KM = tab('EC'), tab('MX'), tab('M0'), tab('KM'); GAM, C2C, CEC = num('GAM'), num('C2C'), num('CEC')
F = host.F
def ex(e):
  f = e << 6 & 0xffffffff; y = EC[7]
  for c in EC[6::-1]: y = c - (y * f >> 32)
  return y >> min(e >> 26, 31)
def rows(x): return host.intt((A * host.ntt(x) % Q).sum(1))
def key(seed):
  k = F('key', seed + PID, 192); v = [host.unpack(host.shake(k[:64] + struct.pack('<H', j), 272), 4) for j in range(16)]
  s = np.array([2 - t[t < 15][:256] % 5 for t in v]); one = np.eye(1, 256, dtype=np.int64)
  return s, (rows(np.r_[s[:10], one]) + s[10:]) % Q, k[64:128], k[128:]
def shift(t, kappa, q):
  """r, e, t1, sr and mu, which the host knows"""
  sr = F('sr4', q[1:65] + PID + kappa + q[65:98], 64); b = host.unpack(F('shift', sr, 6000), 16); r = (b[b < 65280][:2560] % 384 - 192).reshape(10, 256)
  u = (t + rows(np.r_[r, np.zeros((1, 256), np.int64)]) + 256) % Q
  return r, (u & 511) - 256, u >> 9, sr, host.shake(q[98:130] + PID + q[130:] + struct.pack('<Q', q[97] + (3 << 16)), 64)
def inner(x, y):   # x* y over the integers
  o = np.zeros(256, np.int64)
  for a, b in zip(x, y): c = np.convolve(np.r_[a[0], -a[:0:-1]], b); o += c[:256]; o[:255] -= c[256:]
  return [int(v) for v in o]
def cell(u, w): 
  for i, m in enumerate(w):
    if u < m: return i
    u -= m
def trial(x, t1, mu, words, steps=None):
  """steps(i, ends) may choose the random word of step i from the ends of its cells"""
  it = iter(words); den = num_ = 1; y0 = []; y = []; kept = []
  for _ in range(256): j = cell(next(it), M0); y0.append(j - 32); den *= M0[j]
  while len(y) < 4096:
    u, b = next(it), next(it); h = 31 - cell(u, MX[::-1]); v = b & 8191; z = (h << 13) + v; n = min((ex(5 * v * (v + (h << 14)) >> 4) >> 13) + 2, 1 << 18); neg = b >> 13 & 1
    kept.append(b >> 14 < n and bool(z or not neg))
    if kept[-1]: y.append(-z if neg else z); den *= MX[h] * n
  y = np.array(y).reshape(16, 256); z0 = np.array(y0)
  w = (rows(np.r_[y[:10], z0[None]]) - host.mul(z0, 512 * t1) + y[10:]) % Q; w1 = (w + GAM // 2) // GAM % 256
  c = host.unpack(host.shake(mu + w1.astype(np.uint8).tobytes(), 32), 1)
  Gm = [5 * v for v in inner(x, x)]; Gm[0] += 1 << 28; V = Gm[0]; V4 = V >> 4; rV = (1 << 57) // V4; iE = int(mp.floor(mp.sqrt(CEC * V4)))
  G = [5 * g + (a << 28) for g, a in zip(inner(x, y), y0)]; n1 = int((y * y).sum()); n0 = int((z0 * z0).sum()); bad = n1 + n0 > 1 << 40; E = 5 * n1 + (n0 << 28); k = []; used = []
  for i in range(256):
    j = y0[i]; g = G[i] + sum(k[m] * Gm[i - m] for m in range(i)); a = g - j * V
    if abs(a) >= 1 << 35: bad = True; a = 0
    t = (a >> 4) * (rV >> 1) + (1 << 55) >> 56; ap = a - t * V >> 4; c0 = ((ap * ap >> 20) * rV >> 37) + 2
    tm = lambda u: ex(min(V4 * u * u + 2 * ap * u + c0, 2**31 - 1)) * iE >> 31
    Kt = {u: max(tm(u) - 128, 0) for u in range(-8, 9) if u}; Kt[0] = 2**32 - sum(Kt.values()); K = Kt.get(j + t, 0)
    J = range(-8 + int(c[i]), 8, 2); hs = [(C2C * tm(u + t) >> 31) + 256 for u in J]; u = next(it)
    if steps: u = steps(i, np.cumsum(hs))
    used.append(u); s = cell(u, hs); none = s is None or not K; bad |= none   # a failed step still multiplies by nonzero words
    num_ *= K | none; den *= (0 if s is None else hs[s]) | none; d = 0 if s is None else J[s] - j; k.append(d); E += 2 * d * g + d * d * V
  km = sum(m << 32 * i for i, m in enumerate(KM)); num_ = mp.mpf(num_) * mp.power(2, -mp.mpf(E) / 2**30) * km * mp.power(2, num('KE') - 192)
  U = sum(next(it) << 32 * i for i in range(6))
  return dict(y0=y0, y=y, k=k, w1=w1, num=num_, den=mp.mpf(den), bad=bool(bad), passed=not bad and U * mp.mpf(den) / 2**192 < num_, kept=kept, used=used, G=G, V=V)
