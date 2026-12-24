"""Figures for proofs/lower-bounds/rounds-quantum.md (price).

Run: python3 rounds-quantum-price.py
Bits of G (with K = L = p = 1) at which the cheapest forger of our family costs as much as key search on AES,
cost over chance on both sides, in five cost models and four depth limits. The options table, test, part and read serve
rounds-quantum-changes.py, and their defaults give Table B.
"""
import sys, json, numpy as np
from math import comb, log2, pi
from scipy.optimize import differential_evolution as DE, minimize
from scipy.stats import poisson

SETS = {44: dict(tau=39, lam=128, perms=10), 65: dict(tau=49, lam=192, perms=10), 87: dict(tau=60, lam=256, perms=12)}
for s in SETS.values(): s['b'] = log2(comb(256, s['tau'])) + s['tau']
# JNRV, arXiv 1910.01700v1, Table 8: (r, gates = CNOT + 1qCliff + T + M, full depth, width)
AES = {128: [(1, 292313+84428+54908+13727, 2816, 1665), (2, 585051+169184+109820+27455, 2815, 3329),
             (1, 294863+84488+54908+13727, 2086, 2817), (2, 589643+168288+109820+27455, 2096, 5633)],
       192: [(1, 329697+94316+61436+15359, 2978, 1985), (2, 659727+188520+122876+30719, 2981, 3969),
             (1, 332665+94092+61436+15359, 1879, 3393), (2, 665899+188544+122876+30719, 1890, 6785)],
       256: [(1, 404139+116286+75580+18895, 3353, 2305), (2, 808071+231124+151164+37791, 3356, 4609), (3, 1212905+347766+226748+56687, 3347, 6913),
             (1, 407667+116062+75580+18895, 1951, 3969), (2, 815645+231712+151164+37791, 1952, 7937), (3, 1223087+346290+226748+56687, 1956, 11905)]}
AES_CL = {128: 143, 192: 207, 256: 272}          # NIST 2022, classical gates
KG, KD, KW = 1321600+387474+243200+60800, 1049, 24001   # Jang et al. 2024/513, Table 11, AND version: one permutation, there and back
KC = 24*6400                                      # classical gates of Keccak-f[1600]
X0 = 1.16556                                      # tan x = 2x

def aes(lam, metric, D, table=AES):
    best = 2.0**AES_CL[lam]; N = 2.0**lam
    for r, g, d, w in table[lam]:
        c = g if metric == 'G' else d*w
        def f(v):
            ns = 2.0**min(v[0], lam); j = min(2.0**v[1], D/d); mu = ns*2.0**(-128*r)
            if mu < 30:
                k = np.arange(0, 120); t = 1+k; pr = poisson.pmf(k, mu)
            else: t = np.array([1+mu]); pr = np.array([1.0])
            s = np.sum(pr*np.sin((2*j+1)*np.arcsin(np.sqrt(np.minimum(1, t/ns))))**2/t)
            return log2(j*c*N/(ns*max(s, 1e-300)))
        for a in np.arange(20, lam+1, 6.0):
            for bj in [min(log2(D/d), a/2-0.8), min(log2(D/d), 64*r-0.8)]:
                if 2*bj > min(a, 128*r)+1: continue
                res = minimize(f, [a, bj], method='Nelder-Mead', options=dict(xatol=1e-3, fatol=1e-4))
                jj = min(res.x[1], log2(D/d))
                if jj <= min(min(res.x[0], lam), 128*r)/2 + 0.2: best = min(best, 2.0**res.fun)   # first lobe of the sine only
    return best

def circuits(n, metric, part=1):
    """cost, depth and width of n permutations, each at the given part of its gates and of its depth"""
    if metric == 'G': return [(n*KG*part, n*KD*part, 0)]
    out = [(n*KD*part, n*(KW-1600)+1600)]
    if n > 1: out.append(((n+1)*KD*part, 2*KW+1600*n))
    return [(d*w, d, w) for d, w in out]

def step(c, d, G, tests):
    """cost and depth of one step of the search for a cell. With a cheaper test of the class, an inner search turns by the
    angle x on that test alone, and the whole call follows once."""
    th = np.arcsin(G**-0.5); out = [(c, d)]
    for c1, d1, _ in tests:
        x = min((3*th*c/c1)**(1/3), X0)
        out.append(((x*c1 + th*c)/np.sin(x), (x*d1 + th*d)/np.sin(x)))
    return min(out)

def entry(a, c, d, D1, hc):
    """cost and time of one found item of density a: a Grover run within depth D1, or classical trials"""
    th = np.arcsin(np.sqrt(np.minimum(a, 1.0)))
    j = np.maximum(np.minimum(np.maximum(D1/d, 0), X0/(2*th) - 0.5), 0)
    q = (j+0.5)*c/np.sin((2*j+1)*th)**2
    cl = hc/a
    return np.minimum(q, cl), np.where(q < cl, (j+0.5)*d, 300.0*hc/KC)

def forger(b, g, n, model, D, seed=0, test=0, part=1, read=1):
    """log2 of the least cost over chance. model = (metric, memory), memory in qram / circuit / area. test: permutations that
    show the class (0: the whole call); part: as in circuits; read: a factor on the price and on the depth of reads"""
    metric, mem = model; B = 2.0**b; G = 2.0**g; hc = n*KC
    hc1 = min(hc, test*KC + hc/G) if test else hc
    best = log2(3.134*(hc*hc1)**0.5) + (b+g)/2; how = ('rho',)           # van Oorschot and Wiener
    STORE = 400.0
    for c, d, w in circuits(n, metric, part):
        c1, d1 = step(c, d, G, circuits(test, metric, part) if test else [])
        def grover(v, mode):
            lm, lr, l1, lj, lS, lP, lk = v
            m, R, S = 2.0**lm, 2.0**lr, 2.0**lS
            D1 = np.minimum(2.0**l1, 0.99*D)
            e, t1 = entry(1/(G*R), c1, d1, D1, hc1)
            A = (m - 1/R)*e
            f = pi/(2*np.arcsin(R**-0.5))
            nb = np.clip(lm + 2*lj + 10, 20, np.maximum(b-lr, 20))
            if mode == 'free': hl = 0*m; dl = 0*m
            elif mode == 'own':
                if metric == 'G': hl = m*(3*nb+42); dl = 2*lm+40
                else:
                    k = np.minimum(2.0**lk, m); dl = 24*m/k + 40 + 2*np.log2(k); hl = (w + k*nb)*dl
            else:
                P = np.minimum(np.minimum(2.0**lP, S), m); lg = np.log2(P)+1; ch = m/P
                if metric == 'G':
                    hl = 45*nb*(lg*(lg+1)/2 + 2*ch*lg) + 21*nb*ch; dl = 40*(lg*(lg+1)/2 + nb) + 40*(lg+nb) + 2*np.log2(ch) + 40
                else:
                    k = np.minimum(2.0**lk, ch); dl = 40*(lg*(lg+1)/2 + nb) + (ch/k)*40*(lg+nb); hl = (w + k*(2*nb+2*lg) + lg*lg/4)*dl
            ho, do = f*c + hl*read, f*d + dl*read
            th = np.arcsin(np.sqrt(np.minimum(m*R/B, 1.0)))
            tt = np.where(A > 0, t1, 0)
            j = np.minimum(np.minimum(2.0**lj, (D - tt)/do), pi/(4*th))
            bad = j < 1
            j = np.maximum(j, 1e-9)
            s = np.sin(np.minimum((2*j+1)*th, pi/2))**2
            ch_ = -np.expm1(S*np.log1p(-np.minimum(s, 1-1e-12)))
            tot = A + S*j*ho
            if mem == 'area': tot = tot + m*STORE*(tt/2 + j*do)
            return np.log2(tot/ch_) + np.where(bad, 100, 0)
        def lists(v):
            lm, lr, l1, l2, lx = v
            m, R = 2.0**lm, 2.0**lr
            D1 = np.minimum(2.0**l1, 0.99*D)
            e1, t1 = entry(1/(G*R), c1, d1, D1, hc1)
            e2, t2 = entry(1/R, c, d, np.minimum(2.0**l2, D - t1), hc)
            x = 2.0**lx; m2 = x*B/(m*R)
            tot = (m - 1/R)*e1 + m2*(e2 + STORE)
            if mem == 'area': tot = tot + m*STORE*(t1/2 + t2)
            return np.log2(tot/-np.expm1(-x)) + np.where(m2 < 1, 100, 0)
        lD = min(log2(D), 160)
        for mode in (['free'] if mem == 'qram' else ['own', 'shared']):
            bnds = [(0, 130), (0, 120 if mode != 'free' else 1e-6), (8, lD), (0, lD), (0, 260), (0, 130), (0, 60)]
            for sd in range(2):
                r = DE(lambda v: grover(v, mode), bnds, vectorized=True, updating='deferred', seed=seed+sd, popsize=25, maxiter=500, tol=1e-7, polish=False, mutation=(0.4, 1.0), recombination=0.8)
                if r.fun < best: best, how = r.fun, (mode, [round(float(z), 1) for z in r.x])
        r = DE(lists, [(0, 140), (0, 160), (8, lD), (8, lD), (-2, 2)], vectorized=True, updating='deferred', seed=seed, popsize=25, maxiter=400, tol=1e-7, polish=False)
        if r.fun < best: best, how = r.fun, ('lists', [round(float(z), 1) for z in r.x])
    return best, how

def need(b, n, model, D, ref, **options):
    c0, h0 = forger(b, 0, n, model, D, **options)
    if c0 >= ref: return 0.0, c0, h0
    lo, hi = 0.0, 330.0
    chi, _ = forger(b, hi, n, model, D, **options)
    if chi < ref: return float('inf'), c0, h0
    how = None
    while hi - lo > 0.1:
        mid = (lo+hi)/2; c, h = forger(b, mid, n, model, D, **options)
        if c >= ref: hi = mid
        else: lo = mid; how = h
    return hi, c0, how

MODELS = [('G', 'qram'), ('G', 'circuit'), ('DW', 'qram'), ('DW', 'circuit'), ('DW', 'area')]
DEPTHS = [40, 64, 96, 200]

def job(a):
    s, model, lD = a; P = SETS[s]; D = 2.0**lD
    ref = log2(aes(P['lam'], model[0], D))
    g, c0, how = need(P['b'], P['perms'], model, D, ref)
    return dict(set=s, model=model, D=lD, kind='aes', ref=round(ref, 1), plain=round(c0, 1), bits=round(g, 1), how=how)

if __name__ == '__main__':
    # control 1: JNRV Table 13 at success near 1 is (pi/4)^2 N g d / D; the same with pi/2 must miss
    for lam, (mant, ex) in {128: (1.07, 117), 192: (1.09, 181), 256: (1.39, 245)}.items():
        r, g, d, w = [t for t in AES[lam] if t[0] == 1][1]
        v = log2((pi/4)**2*g*d) + lam - 40; wrong = log2((pi/2)**2*g*d) + lam - 40
        print('JNRV', lam, round(v, 2), round(log2(mant)+ex, 2), 'ok' if abs(v-log2(mant)-ex) < 0.02 else 'MISS', '| control', 'ok' if abs(wrong-log2(mant)-ex) < 0.02 else 'MISS')
    print('SHA3-256 collision, classical gates', round(log2(2.216*KC)+128, 2), '(NIST 146)')
    for s, P in SETS.items():
        print('classical gates', s, 'b', round(P['b'], 2), 'bits', round(2*(AES_CL[P['lam']] - log2(3.134*P['perms']*KC)) - P['b'], 1))
    from multiprocessing import Pool
    jobs = [(s, m, d) for s in SETS for m in MODELS for d in DEPTHS]
    with Pool() as p:
        for r in p.imap(job, jobs): print(json.dumps(r), flush=True)
