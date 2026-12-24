# The host's side in Python, from the format in ../shifted-keys: keys, requests, the verifier, and ring arithmetic for reading faulty replies.
import struct, hashlib, numpy as np
from Crypto.Hash import cSHAKE256
from blake3 import blake3
Q, K, L, G2 = 8380417, 8, 7, 261888
NET, CHAIN = struct.pack('<Q', 1), bytes([0x11]) * 32   # those of the test vectors
shake = lambda x, n: hashlib.shake_256(x).digest(n)
F = lambda tag, x, n: cSHAKE256.new(x, custom=b'shifted-keys/' + tag.encode()).read(n)
H = lambda t, x, chain=None: blake3(b'pq-hash\0' + struct.pack('<QQ', 0, t) + NET + (chain or CHAIN) + x).digest()
ROOT = np.array([pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(256)], dtype=np.int64)
def ntt(a):
  a = np.array(a, dtype=np.int64) % Q; s = a.shape; l = 128
  while l:
    b = a.reshape(-1, 128 // l, 2, l); t = b[:, :, 1] * ROOT[128 // l:256 // l, None] % Q
    a = np.stack([b[:, :, 0] + t, b[:, :, 0] - t], 2) % Q; l //= 2
  return a.reshape(s)
def intt(a):
  a = np.array(a, dtype=np.int64) % Q; s = a.shape; l = 1
  while l < 256:
    b = a.reshape(-1, 128 // l, 2, l); z = -ROOT[128 // l:256 // l][::-1, None]
    a = np.stack([b[:, :, 0] + b[:, :, 1], (b[:, :, 0] - b[:, :, 1]) * z], 2) % Q; l *= 2
  return a.reshape(s) * pow(256, -1, Q) % Q
cen = lambda a: (a + Q // 2) % Q - Q // 2
mul = lambda a, b: cen(intt(ntt(a) * ntt(b) % Q))
def div(a, c):
  """a / c in the ring, or None if c vanishes in a slot"""
  h = ntt(c)
  return cen(intt(ntt(a) * np.array([pow(int(v), -1, Q) for v in h]) % Q)) if h.all() else None
def unpack(b, bits): return np.unpackbits(np.frombuffer(b, np.uint8), bitorder='little')[:len(b) * 8 // bits * bits].reshape(-1, bits).astype(np.int64) @ (1 << np.arange(bits))
def pack(a, bits): return np.packbits((np.array(a).reshape(-1, 1) >> np.arange(bits) & 1).astype(np.uint8), bitorder='little').tobytes()
def planes(a, bits): return b''.join(sum((a[k] >> p & 1) << k for k in range(K)).astype(np.uint8).tobytes() for p in range(bits))
RHO = shake(b'shifted-keys/matrix 87', 32)
def entry(i, j): v = unpack(hashlib.shake_128(RHO + bytes([j, i])).digest(840), 24) & 0x7fffff; return v[v < Q][:256]
A = np.array([[entry(i, j) for j in range(L)] for i in range(K)])
times = lambda x: intt((A * ntt(x) % Q).sum(1))
def short(seed):
  v = [unpack(shake(seed + struct.pack('<H', j), 272), 4) for j in range(K + L)]
  return np.array([2 - t[t < 15][:256] % 5 for t in v])
def hi(a): return ((a % Q + G2 - 1) // (2 * G2)) % 16
def ball(ct):
  b = shake(ct, 136); c = np.zeros(256, np.int64); i = 196
  for j in b[8:]:
    if i < 256 and j <= i: c[i] = c[j]; c[j] = 1 - 2 * (b[(i - 196) // 8] >> (i - 196) % 8 & 1); i += 1
  return c if i == 256 else None

class Scheme:
  def __init__(s, n):
    s.n = n; s.g, s.beta, s.r, s.e, s.Z = (3 << 17, 240, (4094, 4093), (4094, 4093), 523657) if n == 3 else (1 << 18, 120, (4096, 4095), (4095, 4096), 507783)
    s.U = 392960; s.pid = F('pid', bytes([n]) + RHO + struct.pack('<9I', s.g, s.beta, *s.r, *s.e, s.Z, s.U, 120) + NET + CHAIN, 32)
  def key(s, seed):
    k = F('key', seed + s.pid, 192); x = short(k[:64]); return x, (times(x[:L]) + x[L:]) % Q, k[128:]
  def export(s, seed): x, t, kappa = s.key(seed); return pack(t, 23) + kappa
  def word(s, export):
    t = unpack(export[:-64], 23).reshape(K, 256); h = t + 1023 >> 11
    salt = F('debt-salt', export[-64:] + export[:-64], 64) if s.n == 2 else F('salt', export[-64:] + pack(t - (h << 11) + 1023, 11), 64)
    return H(196, salt + planes(h, 12))
  def digest(s, key, row):
    if s.n > 1: return H(198, key, s.pid)
    st = s.pid
    for i in range(20): st = hashlib.shake_128(st + key[128 * i:128 * i + 128] + bytes([16, row, i, 0, 0, 0, 0])).digest(32)
    return st
  def mu(s, key, phi, row, bw=b''): return shake(s.digest(key, row) + s.pid + phi + bw + (row + (1 << 16 + (s.n == 3))).to_bytes(8 - (s.n == 3), 'little'), 64)
  def plan(s, export, build, msg, rnd, row=0, words=None, want=(True, True)):
    """The request for a message, with what the host knows: the shifts r and a, the shifted key and mu. rnd: 160 random bytes. want: whether t1 and e are to be in range."""
    t = unpack(export[:-64], 23).reshape(K, 256); kappa = export[-64:]; theta, zeta, iota = rnd[:64], rnd[64:128], rnd[128:160]; seats = bytes([2, 0, 255, 255]); a = np.zeros((K + L, 256), np.int64)
    if s.n == 1: sr = F('sr1', theta + s.pid + kappa + build + msg + bytes([row]), 64)
    if s.n == 2: sr = F('sr2', kappa + theta + build + msg, 64)
    if s.n == 3: sr = F('sr3', theta + seats + s.pid + kappa + bytes([row]), 64); a = short(F('narrow', sr, 64)); t = t + times(a[:L]) + a[L:]
    for n in range(65536):
      tr = struct.pack('<H', n); size = 429 if s.n == 3 else 416; b = F('shift', sr + tr, L * size)
      v = [unpack(b[size * j:size * j + size], 13) for j in range(L)]; v = [u[u < 2 * s.r[0]][:256] for u in v]
      if min(map(len, v)) < 256: continue
      r = np.array(v) - s.r[0]; u = (t + times(r)) % Q; t1 = u + 4095 >> 13; e = u - (t1 << 13)
      if (t1.min() >= 1 and t1.max() <= 1022, e.min() >= -s.e[0] and e.max() <= s.e[1]) == want: break
    key = planes(t1, 10); kd = s.digest(key, row); head = bytes([s.n]) + build + theta; phi, bw, tau = msg, b'', b''
    if s.n == 1: q = head + tr + bytes([row]) + kd + msg
    if s.n == 2: tau = H(1053, F('xi', sr + tr, 32) + msg); phi = H(1057, tau + iota); q = head + tr + kd + msg + iota
    if s.n == 3:
      words = words or b''.join(F('word', zeta + seats + bytes([i]) + build + msg, 32) for i in range(2)); bw = F('words', s.pid + words, 32)
      q = head + zeta + seats + tr + bytes([row]) + kd + msg + words
    return dict(request=q, key=key, t1=t1, r=r, e=e, a=a, mu=s.mu(key, phi, row, bw), tau=tau, tries=n + 1)
  def mask(s, rho, j):
    y = []
    for i in range(L):
      b = shake(rho + struct.pack('<H', L * j + i), 680)
      if s.n < 3: y.append(s.g - (unpack(b[:640], 20) >> 1)); continue
      d = [v // 3 ** k % 3 for v in b[576:] if v < 243 for k in range(5)]; y.append(s.g - unpack(b[:576], 18) - (np.array(d[:256]) << 18))
    return y
  def parse(s, sig):
    """challenge, response and hints, or None if the encoding is not canonical"""
    if len(sig) != 4672: return None
    c = ball(sig[:64]); z = (1 << 19) - unpack(sig[64:4544], 20).reshape(L, 256); h = np.zeros((K, 256), np.int64); at = 0; pos = sig[4544:4664]
    for i, end in enumerate(sig[4664:]):
      if end < at or end > 120 or any(pos[j] >= pos[j + 1] for j in range(at, end - 1)): return None
      h[i, list(pos[at:end])] = 1; at = end
    return None if c is None or any(pos[at:]) else (c, z, h)
  def verify(s, t1, mu, sig):
    p = s.parse(sig)
    if p is None or t1.min() < 1 or t1.max() > 1022: return False
    c, z, h = p; v = (times(z) - mul(c, t1 << 13)) % Q; w = hi(v); lo = cen(v - 2 * G2 * w); w = (w + h * np.where(lo > 0, 1, -1)) % 16; u = cen(v - 2 * G2 * w)
    return bool(abs(z).max() <= s.Z and u.max() <= s.U and u.min() > -s.U and shake(mu + pack(w, 4), 64) == sig[:64])
