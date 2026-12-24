# The parameters of a set, and the tables of the nonce sampler with the bounds that make it an eta_s-sampler.
import os, sys, subprocess as sp, struct, numpy as np, mpmath as mp
from mpmath import iv
HERE = os.path.dirname(os.path.abspath(__file__)); mp.mp.prec = iv.prec = 400
EC = [2**31, 1488522228, 515882323, 119192779, 20649271, 2851416, 316243, 23239]
def ex(e):   # about 2^(31 - e / 2^26)
  f = e << 6 & 0xffffffff; y = EC[7]
  for c in EC[6::-1]: y = c - (y * f >> 32)
  return y >> min(e >> 26, 31)
def host_program():
  o = HERE + '/build/params'; os.makedirs(HERE + '/build', exist_ok=True)
  if not os.path.exists(o) or os.path.getmtime(o) < os.path.getmtime(HERE + '/params.c'): sp.check_call(['cc', '-O2', '-w', '-o', o, HERE + '/params.c', '-lgmp', '-lm'])
  return o
class Block:
  """A draw is +-(2^kb x + v): x has weight m[x] of 2^32, v is uniform, and the draw is kept with probability n(x, v) / 2^(31 - kb)."""
  def __init__(b, s):
    b.s = s; b.kb = kb = 9 + (s > 1000); b.cells = 64 if 32 << kb < 16 * s else 32; rho = lambda z: mp.exp(-mp.mpf(z * z) / (2 * s * s))
    t = sum(rho(x << kb) for x in range(b.cells)); b.m = [max(1, int(mp.ceil(2**32 * rho(x << kb) / t))) for x in range(b.cells)]; b.m[0] += 2**32 - sum(b.m)
    b.c = int(mp.floor(mp.power(2, 42) / mp.log(2) / (2 * s * s))); b.ones = b.m.count(1)   # exponent = c v (v + 2^(kb+1) x) / 2^16, in units of 2^-26
    e = np.cumsum(b.m[::-1])[b.ones:-1]; b.bits = next(k for k in (0, 1, 2) if len({(int(x).bit_length(), int(x) << k >> int(x).bit_length() - 1) for x in e - 1}) == len(e))   # leading bits that leave one end of a cell
    w = [b.m[z >> kb] * b.n(z >> kb, z & (1 << kb) - 1) for z in range(b.cells << kb)]; b.Z = 2 * sum(w) - w[0]; b.rate = b.Z / 2**64
    beta = iv.exp(-iv.mpf(1) / (2 * s * s)); b.total = iv.sqrt(2 * iv.pi) * s * iv.mpf([1, 1 + mp.power(2, -300)])   # the Gaussian sum, by Poisson summation
    r = iv.mpf(1); step = beta; worst = iv.mpf(0)
    for z, x in enumerate(w): worst = max(worst, (r * b.Z / (x * b.total)).b); r *= step; step *= beta * beta
    b.nu = worst; b.tail = (2 * r / (1 - step) / b.total).b; b.beta = beta
  def n(b, x, v): return min((ex(min(b.c * v * (v + (x << b.kb + 1)) >> 16, 2**31 - 1)) >> b.kb) + 2, 1 << 31 - b.kb)
def big(x):   # seven words of mantissa and an exponent, rounded down
  e = int(mp.floor(mp.log(x, 2))) + 1; m = int(mp.floor(x * mp.power(2, 224 - e))); return [m >> 32 * i & 0xffffffff for i in range(7)], e
class Set:
  def __init__(S, n):
    L = sp.check_output([host_program(), str(n)], text=True).splitlines(); ints = lambda l: list(map(int, l.split())); S.n = n
    S.d, S.l1, S.l2, S.k, S.lam, S.q, S.s1, S.s2, _, _, _, S.J, S.M, S.gam = ints(L[0])[:14]; S.pid = bytes.fromhex(L[1].strip()); S.thr, S.vhat, S.cbytes = ints(L[2])
    S.A = np.array(ints(L[3])).reshape(S.l2, S.l1, S.d); S.cos = ints(L[4]); S.z, S.h = ints(L[5]), ints(L[6]); S.m1, S.m2 = S.l1 * S.d, S.l2 * S.d
    S.B = a, b = Block(S.s1), Block(S.s2); S.nu = (a.nu ** S.m1 * b.nu ** S.m2).b; S.tail = (S.m1 * a.tail + S.m2 * b.tail).b
    S.K = ((a.Z / a.total) ** S.m1 * (b.Z / b.total) ** S.m2 / S.nu * (1 - iv.mpf(2) ** -170)).a   # D(y) / (nu proposal(y)) = K rho(y) / (product of weights), with a margin
if __name__ == '__main__':
  for n in (1, 2, 3):
    S = Set(n); print('set %s: a draw is kept at rates %.3f and %.3f; nu <= %.5f; mass outside the support <= 2^%.1f; cells %d and %d of 2^%d and 2^%d; index bits %d %d' % ('I' * n, S.B[0].rate, S.B[1].rate, mp.mpf(S.nu), mp.log(mp.mpf(S.tail), 2), S.B[0].cells, S.B[1].cells, S.B[0].kb, S.B[1].kb, S.B[0].bits, S.B[1].bits))
