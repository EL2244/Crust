"""Shared constants and size formulas."""
import json, math, os, functools
from math import comb, log2, ceil, lgamma
from fractions import Fraction as Fr
import numpy as np
from choice import FIELD, HW, LEVEL, WIDE
HERE = os.path.dirname(os.path.abspath(__file__))
PR = json.load(open(os.path.join(HERE, "primes.json")))
KAPPA = 8
def cos_table():
    from mpmath import mp, cos, pi, nint
    mp.dps = 40
    return [int(nint(2**(KAPPA+1)*cos(pi*u/512))) for u in range(257)]
def cos_at(T, u, N):
    "T entry for 2^kappa * 2 cos(pi u / N), any integer u"
    v = (u*(512//N)) % 1024
    if v > 512: v = 1024-v
    return T[v] if v <= 256 else -T[512-v]
def cls(i, d):
    c = i % d
    return c if c < d//2 else d-1-c
def tpoly(cat, d): return [int(x) for x in PR[cat]["rings"][str(d)]["t"]]
def t_emb2(t):
    "|t(w)|^2 for the d/2 classes, float"
    d = len(t); return np.abs(np.fft.ifft(np.array(t, float)*np.exp(1j*np.pi*np.arange(d)/d))*d)[:d//2]**2
def words(n, b): return -(-n*b//64)
def lgC(n, k):
    if k < 0 or k > n: return -math.inf
    return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/math.log(2)
@functools.lru_cache(None)
def merkle(D, l):
    "expected number of siblings for l distinct uniform leaves"
    tot = 0.0; s = 1
    while s < D:
        tot += D//s*(2**(lgC(D-s, l)-lgC(D, l)) - (2**(lgC(D-2*s, l)-lgC(D, l)) if D-2*s >= l else 0.0)); s *= 2
    return tot
def mu_for(m):
    u = 1
    while m+2*u > 2**u: u += 1
    return u
def sizeA(qb, e, rows, k, l, eta, mu, logD, zs, sib=None):
    "client proof bytes; zs = [(J, zb)]"
    D1 = k+l+1; w = HW+words(eta*D1, qb)+sum(words(J, b) for J, b in zs)+mu*words(2*e, qb)+words(e*D1, qb)+1+words(l*(rows+e), qb)
    return 8*(w+HW*(merkle(1 << logD, l) if sib is None else sib))
def shapeB(k, l):
    D1 = k+l+1; DQ1 = 2*(D1-1)+k; return D1, DQ1, -(-(DQ1-D1)//k)
def sizeB(qb, rho, rows, k, l, eta, logD, zs, sib=None):
    D1, DQ1, ex = shapeB(k, l); w = HW+words(eta*D1, qb)+sum(words(J, b) for J, b in zs)+words(rho*DQ1, qb)+1+words(l*(rows+ex*rho), qb)
    return 8*(w+HW*(merkle(1 << logD, l) if sib is None else sib))
def best_a(lam, Q, D, d, l, g, amin):
    "(a, eta): the least eta over the usable thresholds and the smallest threshold a that reaches it, or None"
    best = None
    for a in ([d] if amin <= d else [])+list(range(max(d+2, amin), max(d+2, amin)+400)):
        if lgC(D, l)-lgC(a, l)+g < lam+1e-6: break
        eta = ceil((lam+1e-6+lgC(D, d+2)-(lgC(a, d+1) if a > d else 0))/Q)
        if best is None or eta < best[1]: best = (a, eta)
    return best
@functools.lru_cache(None)
def optA(lam, n, q, e, logD=14, g=15, ks=tuple(range(20, 130))):
    "(bytes without z, k, rows, mu, l, eta, a) for the three least usable l of each k, sorted"
    Q = log2(q); qb = q.bit_length(); out = []
    for k in ks:
        m = -(-n//k); mu = mu_for(m)
        if k < 2*mu: continue
        got = 0
        for l in range(10, 28):
            r = best_a(lam, Q, 1 << logD, k+l, l, g, k+l)
            if r is None: continue
            out.append((sizeA(qb, e, m, k, l, r[1], mu, logD, []), k, m, mu, l, r[1], r[0])); got += 1
            if got == 3: break
    return sorted(out)
def optB(lam, rows_of, q, ks, logD=16, g=22):
    Q = log2(q); qb = q.bit_length(); rho = ceil(lam/Q); out = []
    for k in ks:
        m = rows_of(k); got = 0
        for l in range(10, 27):
            D1, DQ1, ex = shapeB(k, l); r = best_a(lam, Q, 1 << logD, k+l, l, g, DQ1-1)
            if r is None: continue
            out.append((sizeB(qb, rho, m, k, l, r[1], logD, []), k, m, l, r[1], rho, r[0])); got += 1
            if got == 4: break
    return sorted(out)
def moment_log(J, f, k):
    "log2 of prod_{i<k} (J+2i)(f+2i) / (2(1+2i))"
    i = np.arange(k); return float(np.sum(np.log2((J+2*i)*(f+2*i)/(2*(1+2*i)))))
@functools.lru_cache(None)
def _mom(J, lf, bits):
    f = 2**(lf/64); i = np.arange(6000); c = np.cumsum(np.log2((J+2*i)*(f+2*i)/(2*(1+2*i)))); v = (c+bits)/(2*(i+1)); k = int(np.argmin(v)); return 2**v[k], k+1
def moment_u(J, f, bits=100, smooth=False):
    "u/s and k with Pr[s1(RM) > u] <= 2^-bits, f = F^2/s^2 (rounded up on a fine grid)"
    if smooth:
        x = 16*log2(f); a = math.floor(x); u, v = _mom(J, 4*a, bits), _mom(J, 4*a+4, bits); return u[0]*(v[0]/u[0])**(x-a), v[1]
    return _mom(J, math.ceil(64*log2(f)), bits)
# (t, mu) certificates of the projection lemma at c = 3
CERT = [(Fr(238, 100), Fr(54637, 10**5)), (Fr(246, 100), Fr(54280, 10**5)), (Fr(272, 100), Fr(53300, 10**5)), (Fr(298, 100), Fr(52545, 10**5)), (Fr(314, 100), Fr(52170, 10**5)),
        (Fr(340, 100), Fr(51675, 10**5)), (Fr(390, 100), Fr(51019, 10**5)), (Fr(470, 100), Fr(50461, 10**5))]
def best_cert(J, lam): return max((Fr(math.floor(100*(J*math.log(1/mu)-lam*math.log(2))/t-1e-6), 100), t, mu) for t, mu in CERT)
def work(qb, e, a):
    "rough wasm milliseconds for encoding and hashing"
    R = a[2]+2*e+a[5]; return ((8+8*words(R, qb))//136+2)*8.8+R*(a[1]+a[4]).bit_length()*(.035 if qb > 32 else .02)
@functools.lru_cache(None)
def pickA(lam, n, q, e):
    "least bytes + 30 per millisecond"
    return min(optA(lam, n, q, e)[:60], key=lambda a: a[0]+30*work(q.bit_length(), e, a))
@functools.lru_cache(None)
def lift_var(t):
    "the variance of the squared norm of a lift for d = 256, with the error of lean/Sylvanite/Proof/Math/Live/LiftVar.lean, rounded up"
    T = [(x, j) for j, x in enumerate(t) if x]; nm = lambda x, e: (x, e % 512) if e % 512 < 256 else (-x, e % 512-256)
    def G(dl):
        A, B, s = [nm(*x) for x in T], [nm(x, e+dl) for x, e in T], 0
        for a in A:
            for b in A:
                for c in B:
                    for d in B:
                        e = [a[1], b[1], c[1], d[1]]; n = sorted(e.count(x) for x in e); s += a[0]*b[0]*c[0]*d[0]*(9 if n[0] == 4 else 5 if n == [2, 2, 2, 2] else 0)
        return s
    l1, m = sum(abs(x) for x in t), Fr(64*sum(x*x for x in t), 3)
    return ceil(256*(Fr(2*sum(map(G, range(128)))-G(0)+G(128), 720)+Fr(258*l1**4, 2**25))-m*m+2*m*256*Fr(l1*l1, 2**25))
