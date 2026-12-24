"""Figures for proofs/lower-bounds/rounds-quantum.md (constants and counts of calls).

Run: python3 rounds-quantum-consts.py
Constants and call counts for the quantum form of the bound on rounds. Parts 1 and 3 test a bound, each with a control that must fail; the other parts print constants.
"""
import numpy as np
from math import comb, log2, log, sqrt, pi, sin, asin, exp, e
from scipy.optimize import minimize_scalar, brentq, minimize
rng = np.random.default_rng(1)
b = {44: log2(comb(256,39))+39, 65: log2(comb(256,49))+49, 87: log2(comb(256,60))+60}
lam = {44:128, 65:192, 87:256}

# 1. ||W(R-O)|| <= sqrt(2 wbar) on vectors orthogonal to the uniform vector
def ops(n, p):
    d = np.zeros(n+1, complex); d[n] = 1; d[:n] -= 1/sqrt(n)
    S = np.eye(n+1) - np.outer(d, d.conj())
    O = np.diag([np.exp(2j*pi*p*y/n) for y in range(n)] + [1])
    return S@O@S, O
worst = 0
for n in [2,3,4,8,16,64,256]:
    for p in range(1, min(n, 9)):
        R, O = ops(n, p)
        z = np.append(np.ones(n)/sqrt(n), 0); Pj = np.eye(n+1) - np.outer(z, z); assert np.allclose(z@R@Pj, 0)
        for t in range(60):
            w = rng.random(n)**rng.integers(1, 40) * (rng.random(n) < rng.random())
            if t == 0: w = np.zeros(n); w[n//(2*p) if n >= 2*p else 0] = 1
            if w.sum() == 0: continue
            W = np.diag(np.sqrt(np.append(w, 0)))
            worst = max(worst, np.linalg.norm(W@(R-O)@Pj, 2)**2/w.mean())
print('1. max ||W(R-O)||^2 / wbar =', round(worst, 4), '| bound 2', 'ok' if worst <= 2+1e-9 else 'FAIL', '| control 1.9', 'ok' if worst <= 1.9 else 'fails')
assert 1.9 < worst <= 2+1e-9

# 2. Grover constants
f = lambda x: x/sin(x)**2
x0 = minimize_scalar(f, bounds=(0.5, 1.5), method='bounded').x
print('2. search: calls over chance', round(f(x0), 4), 'sqrt N at x', round(x0, 4))
h = lambda x: 3*(x/2)**(2/3)/sin(x)**2
x1 = minimize_scalar(h, bounds=(0.5, 1.5), method='bounded').x
print('   table and search', round(h(x1), 4), 'at x', round(x1, 4), 'table share y', round((x1/2)**(2/3), 4))

# 3. random number of iterations: P_J(theta) >= 0.42 on theta0 <= theta <= pi/4 when 4 J theta0 >= 2.7, J >= 100
def PJ(J, th): return 0.5 - np.sin(4*J*th)/(4*J*np.sin(2*th))
def direct(J, th): return np.mean([np.sin((2*j+1)*th)**2 for j in range(J)], axis=0)
assert abs(PJ(37, 0.031) - direct(37, 0.031)) < 1e-12
for z0 in [2.7, 2.4]:
    m = min(PJ(J, np.linspace(z0/(4*J), pi/4, 200001)).min() for J in [100, 101, 333, 5000])
    print('3. z0', z0, 'min P', round(m, 4), 'bound 0.42', 'ok' if m >= 0.42 else 'fails')
    assert (m >= 0.42) == (z0 == 2.7)   # 2.4 is the control

# 4. constants of the two forgers, with all slack
dl = 0.01; d2 = 0.001; beta = 0.2
def c_all(y=(x1/2)**(2/3)):
    x = 1.324
    smin = min(sin(x*sqrt(0.999*(1-d2)))**2, sin(x*sqrt(1.001*(1+d2)))**2)
    return (y*1.001 + x/sqrt(y) + 0.002)/(smin*0.998/(1+d2)*0.999)
print('4. all classes', round(c_all(), 3))
def c_one(beta):
    entry = (1+dl)**2*(2.7/4+0.01)/0.42/sqrt((1-dl)*beta)   # J <= 2.7/(4 theta0) + 1, one classical trial more, J >= 100 ; theta0 >= sqrt(rho0)
    eta = 2**-18 + 2**-9
    return entry, c_all()*entry**(1/3)*(1+beta)*(1+eta)/(1-1e-4)
print('   one class: entry, cost', [round(float(v), 3) for v in c_one(beta)], '| beta 1:', round(c_one(1)[1], 3), '| beta .1:', round(c_one(.1)[1], 3))
print('   equally likely classes', round(c_all()*(f(x0)*1.03)**(1/3), 3))
print('   tails: Chernoff', exp(-dl**2*2**18/(2*(1+dl))), 'Hoeffding', exp(-dl**2*2**18/2))

# 5. class count: E max <= (ln G + ln 50 + 2a')/ln 4.92
print('5. 1/ln4.92', round(1/log(4.92), 4), 'ln50/ln4.92', round(log(50)/log(4.92), 3), 'slope at K/G=.01', round(1.26*sqrt(2*(exp(.04)-1)/.01), 3), 'limit', round(1.26*sqrt(8), 3), 'at 1', round(1.26*sqrt(2*(exp(4)-1)), 2), 'K>G', round(2*log(1+sqrt(2*(exp(4)-1))), 3))
def bound(qf, qg, K, G, B, p=1.0):
    a = (qf+1)*sqrt(2*np.expm1(min(4*K/G, 50))); n = min(K*(qf+1), 1.26*a + 0.63*log(G) + 2.5); N = G*B
    A = qg*sqrt(2*n/B) + (qf+1)*sqrt(2*K*qg/N)
    A2 = qg*sqrt(2*(K-1)/B)*A + (qf+1)*K*qg/(N-1)
    EJ = min(K, min(1, A*A) + A2*A2)
    return min(p, p*(sqrt(EJ/K) + (qg+1)*sqrt(2/B))**2)
def floor(K, L, G, B):
    k = L*sqrt(G/K); q0 = (k*B)**(1/3); best = 1e300
    for y in np.logspace(-1, log2(4*K)/log2(10), 400):
        for s in np.linspace(0.02, 0.98, 49):
            q = y*q0; best = min(best, q/bound(s*q/L, (1-s)*q, K, G, B))
    return best/(q0*K), log2((B/k**2)**(1/3))
for (K, L, lg, s) in [(1,1,120,65), (1,2,125,65), (4,4,90,65), (8,8,60,65), (1,1,32,44), (1,2**20,60,65), (1,1,197,87), (4,4,34,87)]:
    c, m0 = floor(K, L, 2.0**lg, 2.0**b[s]); print('   lower K', K, 'L', L, 'g', lg, 'set', s, 'log m0', round(m0,1), 'need', round(20+5*log2(K),1), 'const', round(c, 3))
c, m0 = floor(2**12, 2**12, 2.0**160, 2.0**b[65]); print('   control (m0 too small) log m0', round(m0,1), 'const', round(c, 4))
print('   q0: fixed', round((27/4/2/3.57)**(1/3), 4), 'adaptive', round((1/2/3.57)**(1/3), 4), 'one table', round((1/4/3.57)**(1/3), 4), ' G=1:', round((9/8)**(1/3), 4), '| over 1.011:', [round(v/1.011, 4) for v in [(27/4/2/3.57)**(1/3), (1/2/3.57)**(1/3), (1/4/3.57)**(1/3)]], 'over 1.007', round((9/8)**(1/3)/1.007, 4), round(.5/1.007, 4))
ys = np.linspace(1e-6, 1, 200001); print('   max A^2/y on (0,1]:', round(((np.sqrt(ys**3+0.00026*ys**2)+0.0021*ys**1.5+1e-6*np.sqrt(ys))**2/ys).max(), 4), 'chain', round((sqrt(1.005+2.3e-6)+0.0029)**2, 4))

# 6. bits in calls, no depth limit. Level: 1.38 * 2^(lam/2)
c0 = f(x0)
for s in b:
    one = lambda c: 3*lam[s] - 2*b[s] - 6*log2(c/c0); al = lambda c: 1.5*lam[s] - b[s] - 3*log2(c/c0)
    print('6. set', s, 'b', round(b[s],2), '| one class 4.6:', round(one(4.6),1), '2.8:', round(one(2.8),1), 'floor .97 .51 .40:', round(one(.97),1), round(one(.51),1), round(one(.40),1),
          '| all classes 2.5:', round(al(2.5),1), 'lower 1.03 .49:', round(al(1.03),1), round(al(.49),1), '| classical', round(2*lam[s]-b[s]-4,1), '| key only 2^', round(log2(c0)+b[s]/2,1), 'level 2^', round(log2(c0)+lam[s]/2,2),
          '| depth-limited 6.27:', round(2*lam[s]-b[s]-2*log2(6.27),1), 'lower 1/1.1:', round(2*lam[s]-b[s]+2*log2(1.1),1), 'key-alone floor', round(b[s]/2-.5,1), 'switch t', round(lam[s]-b[s]/2,1))
print('   87 held to 192:', round(3*192-2*b[87]-6*log2(4.6/c0),1), round(3*192-2*b[87]-6*log2(2.8/c0),1), round(288-b[87]-3*log2(2.5/c0),1))
print('   65, largest g with m >= 2^18 at set 87:', round(b[87] + log2((x1/2)**2) - 54 - 2*log2(c_one(beta)[0]), 1))
print('   one public commitment (K=L=G=1): 2^', {s: round(log2(2.5)+b[s]/3,1) for s in b})

# 7. small tables at ML-DSA-87 (mean calls, equally likely classes): plain table and Liu-Zhandry first levels
def table_cost(m, G, lz):
    if m == 1: return 1.0
    if not lz: return 1 + (m-1)*c0*sqrt(G)
    k = min(m-1, 9)
    F = lambda v: log(exp(v[0]) + sum((exp(v[i+1]) if i+1 < k else 1)*c0*sqrt(G/exp(v[i])) for i in range(k)))
    v0 = [log(G)*(2**(k-i)-1)/(2**(k+1)-1) for i in range(k)]
    r = minimize(F, v0, method='L-BFGS-B', bounds=[(0, None)]*k)
    return exp(r.fun) + (m-1-k)*c0*sqrt(G)
def total(G, B, lz):
    best = 1e300
    for m in list(range(1, 40)) + [int(1.3**i) for i in range(15, 120)]:
        A = table_cost(m, G, lz)
        if A > best: break
        r = minimize_scalar(lambda x: (A + x*sqrt(B/m))/sin(x)**2, bounds=(0.5, 1.57), method='bounded'); best = min(best, r.fun)
    return best
for s in [65, 87]:
    for lz in [False, True]:
        g = brentq(lambda g: log2(total(2.0**g, 2.0**b[s], lz)) - log2(c0) - lam[s]/2, 50, 400, xtol=0.05)
        print('7. set', s, 'Liu-Zhandry' if lz else 'plain', 'bits', round(g, 1))

for g in [200, 230, 250, 251, 270, 290, 330, 370]: print('   set 87 g', g, 'cost 2^', round(log2(total(2.0**g, 2.0**b[87], True)), 2))
print('   one-query level', round(c0/sqrt(2), 4), 'shifts', round(3*log2(sqrt(2)),1), round(6*log2(sqrt(2)),1), 2.0)
for t in [40, 64]: print('   depth', t, 'bits in K/p at G=1:', round(2*192-b[65]-t-2*log2(3.13),1), ' middle product', round(2*(2*192-b[65]-t)-log2(3.13**4*1.42**2),1))
# 8. votes, signers, signs
for N in [25, 100]:
    ff = (N-1)//3; sh = (ff-1)/(2*ff); print('8. N', N, 'share', round(sh,3), '2x', round(-2*log2(sh),1), '3x', round(-3*log2(sh),1), '6x', round(-6*log2(sh),1))
print('   T=17: 6 log T', round(6*log2(17),1), '3 log T', round(3*log2(17),1))
def kappa(bits): return next(k for k in range(1, 200) if log2(comb(256,k))+k > bits)
for bits in [114.9, 119.2, 136.0, 144.3, 154.6, 158.9, 160.9]: print('   signs for', bits, ':', kappa(bits), ' monomial nonces', int(np.ceil(bits/9)))
print('   table at G=2^154.6, cells 2^', round((b[65]-154.6)/2,1), '; at 2^144.3: 2^', round((b[65]-144.3)/2,1))
hc = log2(10*153600)
for t in [40, 64, 96]: print('   plane, depth 2^', t, ':', round(min(207+3*t-2-2*hc-b[65], 2*(207-log2(3.134)-hc)-b[65]),1))
