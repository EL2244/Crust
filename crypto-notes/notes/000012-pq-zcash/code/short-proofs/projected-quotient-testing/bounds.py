#!/usr/bin/env python3
"""bounds.py: upward-rounded errors of the sample and projection rounds, by the general bound (stepwise=False) and with the stepwise bound for short samples (stepwise=True). Logs of factorials are integers in units of 2^-30 bit, rounded outward; other terms are double precision, and sums are rounded up by 2^-20 bit."""
import numpy as np
from math import log2, log, ceil, floor
S = 2.0**30; up = lambda x: int(ceil(x * S)) + 1; dn = lambda x: int(floor(x * S)) - 1
def lse(v):
    v = np.asarray(v, dtype=float).ravel(); m = v.max(); return m + log2(np.exp2(v - m).sum()) + 2.0**-20
class Sh:
    """n columns, k, Q=2^L, s repetitions, threshold A"""
    def __init__(o, n, k, L, s, A):
        assert n <= 2**(L * s) and A <= n
        o.n, o.k, o.L, o.s, o.A, o.d = n, k, L, s, A, k - 1; o.Ab = A - o.d
        x = np.log2(np.arange(1, A + 3, dtype=float)); y = np.log2(n - np.arange(0, min(A + 2, n), dtype=float))
        c = lambda v: np.concatenate([[0], np.cumsum(v)])
        o.fu, o.fd = c(np.ceil(x * S).astype(np.int64) + 1), c(np.floor(x * S).astype(np.int64) - 1); o.nu = c(np.ceil(y * S).astype(np.int64) + 1)
        o.e = n / 2.0**(L * s) / log(2) + 2.0**-30; o.q1 = -log2(1 - 2.0**-L) + 2.0**-30     # lg e, lg Q/(Q-1)
    def Cn(o, j): return (o.nu[j] - o.fd[j]) / S                      # upper bound of lg C(n,j)
    def Cd(o, a, b): return np.maximum(o.fd[a] - o.fu[b] - o.fu[a - b], 0) / S   # lower bound of lg C(a,b)
    def first(o, rho): return o.Cn(o.d + rho) - o.Cd(o.A - rho, o.d) - o.s * rho * o.L
    def tabs(o, R):                                                   # lg L(i,u), lg w(i,u) for i,u<R
        I, U = np.meshgrid(np.arange(R), np.arange(R), indexing='ij'); ok = I + U < R; U = np.where(ok, U, 0); I = np.where(ok, I, 0)
        top = np.minimum(2 * I + 1, o.Ab - U); best = None
        for t in range(0, 2 + 2 * int(o.n / 2**o.L)):
            j = np.maximum(top - t, I + 1); g = 2 * I + 1 - j
            v = g * o.L + np.where(g > 0, o.q1, 0) + o.Cn(o.d + j) - o.Cd(o.A - U, o.d + j); best = v if best is None else np.minimum(best, v)
        o.R, o.I, o.U, o.ok = R, I, U, ok; o.LL = best; o.W = -o.s * o.L * (I + U) + o.e + U * (log2(o.n) + 2.0**-30) - o.fd[U] / S
    def rows(o, rho, cap):                                            # lg sum_u L*min(cap,w)
        v = np.where(o.ok & (o.I + o.U < rho), o.LL + np.minimum(cap, o.W), -1e18)[:rho]; m = v.max(axis=1); return m + np.log2(np.exp2(v - m[:, None]).sum(axis=1)) + 2.0**-20
class Law:
    """kind: 'long' (one sample of degree c), 'strata', 'iid'; lA = lg|A_t| list or lg|A|; wp exponents; packed; uniform psi"""
    def __init__(o, kind, L, c, l=1, lA=None, wp=1, packed=False, uniform=False, refuse=True):
        o.kind, o.L, o.c, o.l, o.wp, o.packed, o.refuse = kind, L, c, l, wp, packed, refuse; o.lK = L * c; o.c0 = 1 if uniform else wp - 1
        o.lA = lA if lA is not None else o.lK
    def col(o, de, y):      # y = extra term in units of 1/|K|; returns lg col for array de
        de = np.asarray(de, dtype=float)
        if o.kind == 'long': return np.log2(de * 2.0**(o.lK - o.lA) + o.c0 + y) - o.lK + 2.0**-30
        if o.kind == 'iid': return sum(np.log2((de + o.c * t) * 2.0**(o.lK - o.lA) + o.c0 + y) for t in range(o.l)) - o.l * o.lK + 2.0**-20
        lA = np.asarray(o.lA if hasattr(o.lA, '__len__') else [o.lA] * o.l, dtype=float); tot = np.exp2(lA - o.lK).sum()
        return o.l * np.log2((de + (o.c0 + y) * tot) / o.l) - lA.sum() + 2.0**-20
    def step(o, j):         # product of the stepwise bound
        j = np.asarray(j, dtype=float)
        if o.kind == 'iid': return o.col(j if o.packed else j - 2, 1)
        if not o.packed: return o.col(j - 2, 1)
        lA = np.asarray(o.lA if hasattr(o.lA, '__len__') else [o.lA] * o.l, dtype=float)
        return sum(np.log2(j * 2.0**(o.lK - x) + o.c0 + 1) for x in lA) - o.l * o.lK + 2.0**-20
def split(sh, law, rho, stepwise):
    nu = np.arange(0, min(rho - 1, sh.Ab - 2) + 1)
    if not len(nu): return -1e9
    v = 2 * (nu * sh.L + sh.q1) + law.col(nu, 0) + sh.Cn(sh.d + nu + 2) - sh.Cd(sh.A - nu - 2, sh.Ab - nu - 2)
    if stepwise:
        c = law.c; th = 2 * c * c - 2 * c if law.packed else 2 * c - 2; J = np.arange(0, sh.Ab + 1); st = law.step(np.maximum(J, 2)) + sh.Cn(sh.d + J)
        for t in range(0, 3 + 2 * int(sh.n / 2**sh.L)):
            j = np.clip(np.minimum(2 * nu + th + 1, sh.Ab - t), nu + 2, sh.Ab); x = np.maximum(nu, 3 * nu - j + th + 1)
            v = np.minimum(v, log2(law.l + 1) + np.log2(nu + 2) + (law.l + 2) * sh.q1 + x * sh.L + st[j] - sh.Cd(sh.A - nu - 2, sh.Ab - j))
    return lse(v - sh.s * nu * sh.L)
def pairs(sh, law, rho, cap):
    a = sh.rows(rho, cap); lo = -sh.s * law.lK + sh.e - cap          # lg om^c
    if lo > 0: return 1e9
    y = 0 if law.c >= rho else 2.0**(lo + law.lK); cl = law.col(sh.d + np.arange(2 * rho - 1), y)
    keep = np.where(a > a.max() - 4000)[0]; a2 = a[keep]
    return lse(a2[:, None] + a2[None, :] + cl[keep[:, None] + keep[None, :]]) if len(keep) == rho else lse([lse(a2[:, None] + a2[None, :] + cl[keep[:, None] + keep[None, :]]), 2 * a.max() - 4000 + 2 * log2(rho) + cl[-1]])
def prep(sh, lg, r0, cp, extra=3):
    """rho choices and the budget for eps'+eps'' when eps_g <= 2^-lg"""
    last = sh.e - sh.s * sh.L * min(r0 + 1, cp); out = []
    for rho in range(1, sh.Ab + 1):
        f = sh.first(rho)
        if f < -lg:
            b = 1 - 2.0**(f + lg) - 2.0**(last + lg)
            if b > 0: out.append((rho, log2(b) - lg - 2.0**-20))
            if len(out) > extra or f < -lg - 12: break
    if out: sh.tabs(out[-1][0])
    return out
def eps1(sh, law, opts, stepwise):
    best = (1e9,)
    for rho, b in opts:
        sp = split(sh, law, rho, stepwise)
        for f in (0.1, 0.5, 0.9, 0.995):
            e1, e2 = b + log2(f), b + log2(1 - f)
            for cap in ({e1, sh.e} if law.c >= rho or sh.s == 1 else {e1, e1 / 2, e1 / 4, sh.e}):
                p = pairs(sh, law, rho, cap) - 2 * e1; t = [p, sp - e2] + ([] if law.refuse else [1 - law.lK / 2])
                x = (lse(t), rho, p, sp - e2, e1, e2, cap)
                if x < best: best = x
    return best
def least(sh, mk, opts, l1, stepwise, lo, hi):
    while lo < hi:
        m = (lo + hi) // 2
        if eps1(sh, mk(m), opts, stepwise)[0] <= -l1: hi = m
        else: lo = m + 1
    return lo
if __name__ == '__main__':
    n, k, a, w = 23 << 16, 1165, 2582, 174; wp = -(-w // 4)           # a layer of group 4, under each law of the samples
    sh = Sh(n, k, 32, 1, a); o = prep(sh, 125, 3, 4); st = lambda wp, pk: (lambda l: Law('strata', 32, 4, l, 128 - log2(l) - 1e-6, wp, pk))
    print(n, k, a, 'rho', o[0][0], 'general: strata packed', least(sh, st(wp, True), o, 132, False, 50, 500), 'stepwise: strata packed', least(sh, st(wp, True), o, 132, True, 50, 500),
          'iid packed', least(sh, lambda l: Law('iid', 32, 4, l, None, wp, True), o, 132, True, 50, 500), 'strata unpacked', least(sh, st(w, False), o, 132, True, 50, 500),
          'iid unpacked', least(sh, lambda l: Law('iid', 32, 4, l, None, w, False), o, 132, True, 50, 500), flush=True)
    sh = Sh(2**24, 256, 32, 2, 360); o = prep(sh, 132, 4, 8); print('s=2: rho, samples', o[0][0], least(sh, lambda l: Law('strata', 32, 4, l, 128 - log2(l) - 1e-6, 141, True), o, 132, False, 20, 200))
