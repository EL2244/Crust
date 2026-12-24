# Parts that two models of Graupel share: the moduli Q, q and P^4, the scale K1, Noisy and its table (specs/graupel.md, sections 3, 4 and 10),
# ideal hashes, and products in the ring of the opening key, cut to degree 256.
import hashlib
import numpy as np
from decimal import Decimal, getcontext
getcontext().prec = 80
PR = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
Q = 1
for p in PR: Q *= p
q, P4, K1, n = 8380417, 769**4, 197256, 256
W = [1, 6]
while len(W) < 19: W.append(7*W[-1] - W[-2])
g_ = [(Decimal(-25*k*k)/Decimal(8712)).exp() for k in range(156)]
tot = 1 + 2*sum(g_[1:])
mass = [int(Decimal(2)**128*x/tot) for x in g_]
TAIL = [sum(mass[k+1:]) for k in range(155)]
assert TAIL[0] == 0x7C21A7F063B9B5BC14E134EC1D3F5A7E and TAIL[154] == 11774187
import bisect
RT = TAIL[::-1]
def enc(x):
    if isinstance(x, str): x = x.encode()
    if isinstance(x, int): x = str(x).encode()
    if isinstance(x, (list, tuple)): x = b''.join(enc(y) for y in x)
    return len(x).to_bytes(4, 'little') + x
def G(label, *a, out=64): return hashlib.shake_256(enc(label) + b''.join(enc(x) for x in a)).digest(out)
def PRF(k, label, *a, out=64): return G('prf', k, label, *a, out=out)
def unif(seed, M, cnt):
    b = (M.bit_length() + 71)//8; s = G('u', seed, out=b*cnt)
    return [int.from_bytes(s[b*i:b*i+b], 'little') % M for i in range(cnt)]
cache = {}
def noise(seed, last, cnt):
    if (seed, last) not in cache:
        s = G('n', seed, out=320*cnt); w = W + [last]; out = []
        for i in range(cnt):
            t = 0
            for d in range(20):
                x = int.from_bytes(s[320*i+16*d:320*i+16*d+16], 'little')
                size = 155 - bisect.bisect_right(RT, x >> 1)
                t += w[d]*(-size if x & 1 else size)
            out.append(t)
        cache[(seed, last)] = out
    return cache[(seed, last)]
CRT = [(Q//p)*pow(Q//p, -1, p) for p in PR]
def centre_exact(y, M, k): return (y*M << k)//Q
def Noisy(seed, ys, M, last, k, centre):
    return [((centre(y, M, k) + e + (1 << (k-1))) >> k) % M for y, e in zip(ys, noise(seed, last, len(ys)))]
def root(p):
    for g in range(2, 999):
        r = pow(g, (p-1)//512, p)
        if pow(r, 256, p) == p-1: return r
def mm(A, v, p): return ((A @ (v >> 15) % p << 15) + A @ (v & 32767)) % p
F, I = [], []
for p in PR:
    r = root(p); pw = [pow(r, e, p) for e in range(512)]; ni = pow(n, -1, p)
    F.append(np.array([[pw[(2*t+1)*i % 512] for i in range(n)] for t in range(n)], dtype=np.int64))
    I.append(np.array([[pw[-(2*t+1)*i % 512]*ni % p for t in range(n)] for i in range(n)], dtype=np.int64))
def ntt(a): return [mm(F[l], np.array([x % p for x in a], dtype=np.int64), p) for l, p in enumerate(PR)]
def intt(A):
    c = [mm(I[l], A[l], p) for l, p in enumerate(PR)]
    return [sum(int(c[l][i])*CRT[l] for l in range(6)) % Q for i in range(n)]
def mul(a, b): A, B = ntt(a), ntt(b); return intt([A[l]*B[l] % p for l, p in enumerate(PR)])
def div(a, b):
    A, B = ntt(a), ntt(b)
    return intt([A[l]*np.array([pow(int(x), -1, p) for x in B[l]], dtype=np.int64) % p for l, p in enumerate(PR)])
add = lambda a, b: [(x+y) % Q for x, y in zip(a, b)]
sub = lambda a, b: [(x-y) % Q for x, y in zip(a, b)]
sc = lambda k, a: [k*x % Q for x in a]
def lag(pts, j, at):
    v = 1
    for m in pts:
        if m != j: v = v*(at - m)*pow(j - m, -1, Q) % Q
    return v
cen = lambda x, M: x - M if 2*x > M else x
