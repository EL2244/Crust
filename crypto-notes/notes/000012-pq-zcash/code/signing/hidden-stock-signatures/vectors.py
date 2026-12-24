# Writes the vectors for lean/signing/hidden-stock-signatures/Vectors.lean, each with the verdict of OpenSSL 3.5:
# ML-DSA signatures made by OpenSSL with altered copies, and strings built to sit on the edge of one test of the verifier.
#   python3 vectors.py > vectors.txt
import os, random, subprocess, tempfile
from hashlib import shake_128, shake_256
random.seed(1); tmp = tempfile.TemporaryDirectory(); os.chdir(tmp.name)
ssl = lambda *a: subprocess.run([os.environ.get('OPENSSL', 'openssl'), *a], capture_output=True, check='-verify' not in a)
q, g2 = 8380417, 261888
def emit(opt, base, t):
  open('s', 'wb').write(t)
  e = [(o, x ^ y) for o, (x, y) in enumerate(zip(base + bytes(len(t) - len(base)), t)) if x != y or o >= len(base)] or [(0, 0)]
  print('xor', ','.join(f'{o}:{x}' for o, x in e), int(ssl('pkeyutl', '-verify', *opt, '-sigfile', 's').returncode == 0))
def edges(ct, tau):   # does SampleInBall meet a byte j = i, and a byte j = i + 1?
  i, seen = 256 - tau, set()
  for j in shake_256(ct).digest(400)[8:]:
    if i == 256: break
    seen.add(j - i); i += j <= i
  return {0, 1} <= seen
zeta = [pow(1753, int(f'{i:08b}'[::-1], 2), q) for i in range(256)]
def entry(rho, i, j):   # A[i][j] as a polynomial
  b = shake_128(rho + bytes([j, i])).digest(1008)
  a = [x for x in (int.from_bytes(b[n:n + 3], 'little') & 0x7fffff for n in range(0, 1008, 3)) if x < q][:256]
  m, n = 256, 1
  while n < 256:
    for s in range(0, 256, 2 * n):
      m -= 1
      for u in range(s, s + n): a[u], a[u + n] = (a[u] + a[u + n]) % q, zeta[m] * (a[u + n] - a[u]) % q
    n *= 2
  return [x * 8347681 % q for x in a]
def use(h, r):
  r0 = r % (2 * g2); r0 -= 2 * g2 * (r0 > g2)
  r1, r0 = (0, r0 - 1) if r - r0 == q - 1 else ((r - r0) // (2 * g2), r0)
  return (r1 + h * (1 if r0 > 0 else -1)) % 16
for s, k, l, om, lam, tau, beta in ((65, 6, 5, 55, 48, 49, 196), (87, 8, 7, 75, 64, 60, 120)):
  h = lam + 640 * l
  for u in (0, 1):
    ctx = b'pqsig' + bytes([u])
    ssl('genpkey', '-algorithm', f'ML-DSA-{s}', '-pkeyopt', 'hexseed:' + random.randbytes(32).hex(), '-out', 'sk')
    der = ssl('pkey', '-in', 'sk', '-pubout', '-outform', 'DER').stdout; pk = der[-32 - 320 * k:]
    opt = ['-rawin', '-inkey', 'sk', '-in', 'm', '-pkeyopt', 'hexcontext-string:' + ctx.hex()]
    while True:
      m = random.randbytes(32); open('m', 'wb').write(m)
      sig = ssl('pkeyutl', '-sign', *opt, '-pkeyopt', 'deterministic:1').stdout
      if edges(sig[:lam], tau): break
    print('sig', s, pk.hex(), ctx.hex(), m.hex(), sig.hex())
    w = sig[-1]
    swap = sig[h] ^ sig[h + 1]   # two positions of one polynomial out of order, when the first polynomial has two
    for e in [[], [(3, 1)], [(lam + 5, 16)], [(h - 1, 128)], [(h, 1)], [(h, swap), (h + 1, swap)], [(h + om - 1, 1)],
              [(h + om, 1)], [(h + om + k - 1, w ^ (om + 1))], [(h + om + k - 1, w ^ (w - 1))]]:
      t = bytearray(sig)
      for o, x in e: t[o] ^= x
      emit(opt, sig, t)
    emit(opt, sig, sig + bytes([w]))
  # Under a key with t1 = 0 the challenge drops out, so any (z, h) can be given the right hash. Here z = d X^n in its first entry.
  pk = pk[:32] + bytes(320 * k); open('pk', 'wb').write(der[:-len(pk)] + pk)
  opt[1:3] = ['-pubin', '-keyform', 'DER', '-inkey', 'pk']
  mu = shake_256(shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + m).digest(64)
  A = [entry(pk[:32], i, 0) for i in range(k)]
  def make(d, n, ones, pos=None, cnt=None):   # ones: hint positions by polynomial; pos, cnt replace their encoding
    w1 = [use(j in ones.get(i, ()), d * (A[i][j - n] if j >= n else -A[i][j - n]) % q) for i in range(k) for j in range(256)]
    z = sum((2 ** 19 - (d if j == n else 0)) << 20 * j for j in range(256 * l)).to_bytes(640 * l, 'little')
    if pos is None: pos = [j for i in range(k) for j in ones.get(i, ())]
    if cnt is None: cnt = [sum(len(ones.get(x, ())) for x in range(i + 1)) for i in range(k)]
    return shake_256(mu + bytes(a + 16 * b for a, b in zip(w1[::2], w1[1::2]))).digest(lam) + z + bytes(pos).ljust(om, b'\0') + bytes(cnt)
  base = make(0, 0, {}); B = 2 ** 19 - beta
  print('sig', s, pk.hex(), ctx.hex(), m.hex(), base.hex())
  for d in (0, B - 1, 1 - B, B, -B): emit(opt, base, make(d, 0, {}))
  for r in (0, g2, g2 + 1, 2 * g2, 2 * g2 + 1, q - 1 - g2, q - g2, q - 1):   # coefficient 255 of the first entry of Az is r
    d, n = next((d, n) for n in range(256) for x in [r * pow(A[0][255 - n], -1, q) % q] for d in (x, x - q) if abs(d) < B)
    for ones in ({}, {0: [255]}): emit(opt, base, make(d, n, ones))
  emit(opt, base, make(0, 0, {k - 1: range(om)}))
  emit(opt, base, make(0, 0, {k - 1: range(om)}, cnt=[0] * (k - 1) + [om + 1]))   # last count above the bound
  emit(opt, base, make(0, 0, {0: [5]}, pos=[5, 5], cnt=[2] * k))                  # repeated position
  emit(opt, base, make(0, 0, {0: [5], 2: [5]}, pos=[5], cnt=[1, 0] + [1] * (k - 2)))   # decreasing count
  emit(opt, base, make(0, 0, {0: [5]}, pos=[5, 7]))                               # padding not zero
