# Builds the signer. image(out, set, runs) links it with a frame and returns the path of the image.
from tables import *
SH = HERE + '/../../../shared'; MANY = HERE + '/../../rerandomisable-lattice-signatures/device'; sys.path[:0] = [SH + '/device-kit', SH + '/shifted-key-device']
from kit import *
import re
Q1, P2 = 8380417, 8383489; brv = lambda i: int(format(i, '08b')[::-1], 2); cen = lambda v, p: v % p - p * (v % p > p // 2)
def matrix(S, p, root):
  """For each block of the result and each slot, the weights of the slots that it reads."""
  z = [pow(root, 2 * brv(i) + 1, p) for i in range(256)]; V = np.array([[pow(x, 256 // S.d * u, p) for u in range(S.d)] for x in z], dtype=object)
  A = np.zeros((8, 10, 256), dtype=object); A[:S.l2, :S.l1] = S.A.astype(object) @ V.T % p
  if S.d == 256: return [cen(A[i, j, n], p) for i in range(4) for n in range(256) for j in range(5)]
  o = []; h = pow(2, -1, p)   # slots n and n ^ 1 hold a + z b and a - z b
  for i in range(4):
    for n in range(256):
      x = z[n]; y = pow(x, -1, p)
      for j in range(5):
        u, v = A[2 * i, 2 * j, n] + x * A[2 * i + 1, 2 * j, n], (A[2 * i, 2 * j + 1, n] + x * A[2 * i + 1, 2 * j + 1, n]) * y; t = [cen((u + v) * h, p), cen((u - v) * h, p)]
        o += t[::-1] if n & 1 else t
  return o
def cells(b):
  top = b.cells - 1 - b.ones; ends = [int(x) for x in np.cumsum(b.m[::-1])[b.ones:-1]]; o = []
  for k in range(31, -1, -1): e = [x - 1 for x in ends if (x - 1).bit_length() == k + 1]; o += [e[0] if e else 2**32 - 1, top - sum(x - 1 < 2**k for x in ends)]
  return o
ints = lambda v: ','.join(map(str, v)); us = lambda v: ','.join('%du' % x for x in v); B = lambda x: '{{%s},%d}' % (us(big(x)[0]), big(x)[1])
_t = {}
def sources(dir, S, kat=0):
  os.makedirs(dir, exist_ok=True); a, b = S.B; assert a.kb == b.kb and a.bits == b.bits == 0 and a.m[15] == b.m[15] == 1
  if S.n not in _t:
    r2 = next(r for r in (pow(g, (P2 - 1) // 512, P2) for g in range(2, 99)) if pow(r, 256, P2) == P2 - 1)
    d = dict(D=S.d, L1=S.l1, L2=S.l2, KC=S.k, LAM=S.lam, Q=S.q, S1=S.s1, S2=S.s2, J=S.J, M=S.M, LAMBDA=S.gam * (S.gam + 1) // 2, VHAT=S.vhat, CBYTES=S.cbytes, KB=a.kb, C1=a.c, C2=b.c, ONES1=a.ones, ONES2=b.ones,
      Z_LO=S.z[0], Z_NS=S.z[1], H_LO=S.h[0], H_NS=S.h[1], CRT=cen(pow(Q1, -1, P2) << 32, P2), R_Q=cen(1 << 32, S.q), RP_Q=cen(Q1 << 32, S.q))
    _t[S.n] = ''.join('#define %s (%d)\n' % x for x in d.items()) + '#define P2_INV %du\n#define Q_INV %du\n' % (-pow(P2, -1, 2**32) % 2**32, -pow(S.q, -1, 2**32) % 2**32) + \
      'static const i32 MATRIX[2][4][%d] = {%s,%s}, COS[] = {%s};\n' % (2560 * 128 // S.d, ints(matrix(S, Q1, 1753)), ints(matrix(S, P2, r2)), ints(S.cos)) + \
      'static const u32 PID[] = {%s}, LEDGER[10], THR[9] = {%s}, CELLS[] = {%s}, WEIGHT[2][16] = {%s}, HIGH[4][Z_NS + 1] = {%s}, HINT[128][H_NS + 1] = {%s};\n' % (
        us(struct.unpack('<%dI' % (S.lam // 4), S.pid)), us(S.thr >> 32 * i & 0xffffffff for i in range(9)), us(cells(a) + cells(b)), us(a.m[:16] + b.m[:16]), us(S.z[2:]), us(S.h[2:])) + \
      '#define ONE_ %s\n#define BETA_ {%s, %s}\n#define KEEP_ %s\n#define RATE_ %s\n' % (B(mp.mpf(1)), B(mp.mpf(a.beta.a)), B(mp.mpf(b.beta.a)), B(mp.mpf(S.K)), B(mp.mpf(S.M)))
  open(dir + '/constants.h', 'w').write(_t[S.n] + '#define KAT %du\n' % kat)
  return [HERE + '/signer.c', HERE + '/kernels.s', MANY + '/second.s', KIT + '/shake.c', KIT + '/ntt_asm.s']
FRAME = SH + '/shifted-key-device/frame.c'
flags_of = lambda d, runs: '-I%s -I%s -I%s -I%s/shifted-key-device -DRUNS=%d ' % (d, HERE, MANY, SH, runs)
def image(out, S, runs=2, flags=''):
  d = out + '.d'; f = flags_of(d, runs) + flags
  link(out, sources(d, S) + [FRAME], f + ' -DREPORT'); return link(out, sources(d, S, em.run(out, request(2, bytes(32)))['cnt'][0]) + [FRAME], f)
def requests(S, n):
  """seed, message, the device's request, ak, the tries of KeyGen, the tag and the secret, from the reference"""
  L = [l.split() for l in sp.check_output([host_program(), str(S.n), 'requests', str(n)], text=True).splitlines()]
  return [(bytes.fromhex(l[0]), bytes.fromhex(l[1]), bytes.fromhex(''.join(l[2:7]) + l[1]), bytes.fromhex(l[7]), int(l[8]), bytes.fromhex(l[9]), np.array(list(l[10]), int) - 2) for l in L]
def check(S, replies): return list(map(int, sp.check_output([host_program(), str(S.n), 'requests', str(len(replies)), 'check'], input='\n'.join(r.hex() for r in replies), text=True).split()))
