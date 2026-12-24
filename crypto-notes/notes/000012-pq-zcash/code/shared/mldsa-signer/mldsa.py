# ML-DSA (FIPS 204) in plain Python with numpy: the host's reference for the device code. Verification is split at the expanded key.
from hashlib import shake_128, shake_256
import numpy as np
Q = 8380417; H = lambda x, n: shake_256(x).digest(n)
ZETA = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(256)]
def ntt(a):
  a = np.array(a, dtype=np.int64) % Q; l = 128; k = 1
  while l:
    v = a.reshape(a.shape[:-1] + (128 // l, 2, l)); t = v[..., 1, :] * np.array(ZETA[k:2 * k])[:, None] % Q
    a = np.stack([v[..., 0, :] + t, v[..., 0, :] - t], -2).reshape(a.shape) % Q; l //= 2; k *= 2
  return a
def intt(a):
  l = 1; k = 128
  while l < 256:
    v = a.reshape(a.shape[:-1] + (128 // l, 2, l)); z = np.array(ZETA[2 * k - 1:k - 1:-1])[:, None]
    a = np.stack([v[..., 0, :] + v[..., 1, :], (v[..., 1, :] - v[..., 0, :]) * z], -2).reshape(a.shape) % Q; l *= 2; k //= 2
  return a * pow(256, -1, Q) % Q
cen = lambda a: (a + Q // 2) % Q - Q // 2
def pack(a, b): return np.packbits((np.asarray(a).reshape(-1, 1) >> np.arange(b) & 1).astype(np.uint8), bitorder='little').tobytes()
def unpack(s, b): return (np.unpackbits(np.frombuffer(s, np.uint8), bitorder='little').reshape(-1, 256, b).astype(np.int64) << np.arange(b)).sum(-1)
class Set:
  def __init__(s, n):
    s.k, s.l = divmod(n, 10); s.eta, s.tau, s.omega, s.ct, s.zb, s.wb, d = {44: (2, 39, 80, 32, 18, 6, 88), 65: (4, 49, 55, 48, 20, 4, 32), 87: (2, 60, 75, 64, 20, 4, 32)}[n]
    s.g1, s.g2, s.beta = 1 << s.zb - 1, (Q - 1) // d, s.tau * s.eta; s.pk, s.sig = 32 + 320 * s.k, s.ct + 32 * s.zb * s.l + s.omega + s.k
  def matrix(s, rho):
    def e(i, j):
      b = np.frombuffer(shake_128(rho + bytes([j, i])).digest(1008), np.uint8).reshape(-1, 3).astype(np.int64); v = b[:, 0] | b[:, 1] << 8 | (b[:, 2] & 127) << 16
      return v[v < Q][:256]
    return np.array([[e(i, j) for j in range(s.l)] for i in range(s.k)])
  def small(s, seed, j):
    b = np.frombuffer(H(seed + bytes([j, 0]), 544), np.uint8).astype(np.int64); t = np.stack([b & 15, b >> 4], 1).ravel()
    return (2 - t[t < 15] % 5 if s.eta == 2 else 4 - t[t < 9])[:256]
  def split(s, r):
    r = r % Q; lo = (r + s.g2 - 1) % (2 * s.g2) - (s.g2 - 1); top = r - lo == Q - 1
    return np.where(top, 0, (r - lo) // (2 * s.g2)), lo - top
  def ball(s, ct):
    b = H(ct, 272); c = [0] * 256; g = int.from_bytes(b[:8], 'little'); p = 8
    for i in range(256 - s.tau, 256):
      while b[p] > i: p += 1
      j = b[p]; p += 1; c[i] = c[j]; c[j] = 1 - 2 * (g & 1); g >>= 1
    return np.array(c)
  times = staticmethod(lambda A, v: intt((A * v % Q).sum(1) % Q))
  def keygen(s, xi, shared=None):
    """The public key, and the secret key as a tuple. shared: a fixed rho in place of the derived one."""
    e = H(xi + bytes([s.k, s.l]), 128); rho = shared or e[:32]; A = s.matrix(rho); x = np.array([s.small(e[32:96], j) for j in range(s.k + s.l)])
    t = (s.times(A, ntt(x[:s.l])) + x[s.l:]) % Q; t1 = t + 4095 >> 13; pk = rho + pack(t1, 10)
    return pk, (A, e[96:], H(pk, 64), x[:s.l], x[s.l:], t - (t1 << 13))
  mu = staticmethod(lambda tr, m, ctx: H(tr + bytes([0, len(ctx)]) + ctx + m, 64))
  def sign(s, sk, m, ctx, rnd):
    """The signature and the number of attempts."""
    A, key, tr, s1, s2, t0 = sk; mu = s.mu(tr, m, ctx); seed = H(key + rnd + mu, 64); h1, h2, h0 = ntt(s1), ntt(s2), ntt(t0)
    for n in range(814):
      y = s.g1 - unpack(b''.join(H(seed + (n * s.l + j).to_bytes(2, 'little'), 32 * s.zb) for j in range(s.l)), s.zb)
      w = s.times(A, ntt(y)); w1 = s.split(w)[0]; ct = H(mu + pack(w1, s.wb), s.ct); c = ntt(s.ball(ct))
      z = y + cen(intt(c * h1 % Q)); r = w - intt(c * h2 % Q); u = cen(intt(c * h0 % Q)); h = s.split(r + u)[0] != s.split(r)[0]
      if abs(z).max() < s.g1 - s.beta and abs(s.split(r)[1]).max() < s.g2 - s.beta and abs(u).max() < s.g2 and h.sum() <= s.omega:
        return ct + pack(s.g1 - z, s.zb) + bytes(np.nonzero(h)[1].tolist()).ljust(s.omega, b'\0') + bytes(h.sum(1).cumsum().tolist()), n + 1
  def expand(s, pk):
    """tr and the matrix with the transform of -2^13 t1 as its last column."""
    return H(pk, 64), np.concatenate([s.matrix(pk[:32]), ntt(-unpack(pk[32:], 10) << 13)[:, None]], 1)
  def parse(s, sig):
    e = s.ct + 32 * s.zb * s.l; y = sig[e:]; h = np.zeros((s.k, 256), np.int64); a = 0
    for i in range(s.k):
      b = y[s.omega + i]
      if b < a or b > s.omega or any(y[j - 1] >= y[j] for j in range(a + 1, b)): return None
      h[i, list(y[a:b])] = 1; a = b
    return None if any(y[a:s.omega]) else (sig[:s.ct], s.g1 - unpack(sig[s.ct:e], s.zb), h)
  def check(s, tr, Y, m, ctx, sig):
    p = s.parse(sig) if len(sig) == s.sig else None
    if p is None: return False
    ct, z, h = p; w1, lo = s.split(s.times(Y, ntt(np.concatenate([z, s.ball(ct)[None]])))); w1 = (w1 + h * np.where(lo > 0, 1, -1)) % ((Q - 1) // (2 * s.g2))
    return bool(abs(z).max() < s.g1 - s.beta) and H(s.mu(tr, m, ctx) + pack(w1, s.wb), s.ct) == ct
  def verify(s, pk, m, ctx, sig): return len(pk) == s.pk and len(ctx) < 256 and s.check(*s.expand(pk), m, ctx, sig)
