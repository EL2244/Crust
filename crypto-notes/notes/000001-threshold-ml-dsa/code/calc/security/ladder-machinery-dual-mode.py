"""The dual-mode commitment on ML-DSA-87's MLWE instance: the hiding distance, the bound on the decoding error, and full-size runs.
Run: python3 ladder-machinery-dual-mode.py (about three minutes)
Key K = (K1; k2) with l + 1 rows and m columns. Commit: c1 = K1 r + u1, c2 = k2 r + u2 + (q-1)/2 (1 + X^128) msg,
with r binary, u1 uniform on [0, W1) and u2 on [0, W2).
"""
import sys, math
import numpy as np
from math import lgamma, log, log2, pi, sqrt
q, n = 8380417, 256
x = np.arange(1, (q - 1)//2 + 1, dtype=np.float64)
th = pi * x / q

_cache, _excess = {}, {}
def table(W):                # log2 S(256/s) for s = 1..256, S(k) = sum over Z_q of phi^k; W = 0 names cos^2
    if W not in _cache:
        phi = np.cos(th)**2 if W == 0 else dirichlet2(W)
        with np.errstate(divide="ignore"): lp = np.log(phi)
        _cache[W] = [log2(1 + 2*np.sum(np.exp((n/s)*lp))) for s in range(1, n+1)]
        _excess[W] = [1 + ((n/s)*lp.max() + log(np.sum(np.exp((n/s)*(lp - lp.max())))))/log(2) for s in range(1, n+1)]      # log2 (S - 1)
    return _cache[W]
def dirichlet2(W):           # squared modulus of the characteristic function of uniform [0, W)
    return (np.sin(W*th)/(W*np.sin(th)))**2
def one_slot():              # log2 of sum over I_{r} of prod cos^2, exact: 10 generates Z_q^*, 1753 has order 512
    g = np.array([pow(10, j, q) for j in range((q-1)//512)], dtype=np.int64); lp = np.zeros(len(g)); w = 1
    for _ in range(n):
        lp += np.log(np.cos(pi*((g*w) % q)/q)**2); w = w*1753 % q
    return log2(1 + 512*np.sum(np.exp(lp)))
def lbinom(a, b): return (lgamma(a+1)-lgamma(b+1)-lgamma(a-b+1))/log(2)

def hiding(l, m, W1, W2):
    """log2 of E_K chi^2(commitment, uniform). Slots J, |J| = s: T_phi(J) <= S_phi(256/s)^s (Hoelder over cyclic runs)."""
    c2, f1, f2 = table(0), table(W1), table(W2)
    terms = []
    for s in range(1, n+1):
        k = n/s
        col = s*(c2[s-1] - log2(q))                 # E prod cos^2 of a uniform element of I_J
        if s == 1: col = one_slot() - log2(q)
        rows = s*(l*f1[s-1] + f2[s-1])          # weight of all v in I_J^(l+1), with v = 0
        small = np.logaddexp2(log2(s*l) + _excess[W1][s-1], log2(s) + _excess[W2][s-1]) + 1e-6      # to first order, where 1 + x rounds to 1
        rows = rows + log2(1 - 2.0**(-rows)) if rows > 1e-9 else small
        terms.append(lbinom(n, s) + rows + m*col)
    t = max(terms); return t + log2(sum(2**(y - t) for y in terms)), int(np.argmax(terms)) + 1

def noise_cap(eta, l, k, m, lam):
    """B with Pr[ ||e||_2 > B ] <= 2^-lam for the m noise polynomials e^T z - s^T e1 + e2.
    v = eta(eta+1)/3 is the variance and a subgaussian proxy of U[-eta, eta].
    Given (s, e), the noise is a linear map of independent subgaussian coefficients, with Gram eigenvalues
    V_j = 1 + |(s,e)(zeta_j)|^2, each of multiplicity 2m. So E exp(t||.||^2) <= prod (1 - 2 t v V_j)^(-m).
    Each V_j - 1 is a quadratic form with 2(l+k) eigenvalues 128; sum_j V_j = 128(1 + ||(s,e)||^2)."""
    v = eta*(eta+1)/3; d = l + k; N = d*n; L = (lam + 2)*log(2)
    def tail_gamma(shape, scale, L):   # least y with Chernoff bound below e^-L for a scale * Gamma(shape) tail
        lo, hi = shape, shape*50 + 10*L
        for _ in range(200):
            y = (lo+hi)/2
            if y - shape - shape*log(y/shape) >= L: hi = y
            else: lo = y
        return hi*scale
    # cap on ||(s,e)||^2: exact Chernoff on the squares of U[-eta, eta]
    vals = np.arange(-eta, eta+1)**2
    best = min(((N*log(np.mean(np.exp(t*vals))) + L + log(129))/t) for t in np.linspace(1e-4, 2, 4000))
    # cap S_a on the sum of the a largest V_j - 1: a quadratic form with 2 d a eigenvalues 128; union over sets and over a
    S = [0] + [min(tail_gamma(d*a, 256*v, L + log(129) + lbinom(128, a)*log(2)), 128*best) for a in range(1, 129)]
    hull = [0]                         # least concave majorant of S; its increments weakly majorize the spectrum
    for a in range(1, 129):
        while len(hull) > 1 and (S[hull[-1]]-S[hull[-2]])*(a-hull[-1]) <= (S[a]-S[hull[-1]])*(hull[-1]-hull[-2]): hull.pop()
        hull.append(a)
    V = np.concatenate([np.full(b-a, 1 + (S[b]-S[a])/(b-a)) for a, b in zip(hull, hull[1:])])
    B2 = min((-m*np.sum(np.log(1 - 2*t*v*V)) + L)/t for t in np.linspace(1e-5, 0.999, 4000)/(2*v*V.max()))
    # cap on ||s||_1
    av = np.abs(np.arange(-eta, eta+1))
    s1 = min(((l*n*log(np.mean(np.exp(t*av))) + L)/t) for t in np.linspace(1e-4, 4, 4000))
    return sqrt(B2), s1, sqrt(m*n*v*(1 + v*N))

def extraction(eta, l, k, m, W1, W2, rho, lam):
    """rho coefficients carry one bit. Decode the sum of the rho centred residues; the error of a signed sum of rho
    coefficients is at most ||e * p||_1 / 2 + rho(||s||_1 W1/2 + W2/2), p with rho terms +-X^i.
    ||e p||_1 <= sqrt(256 m) ||e p||_2 and ||e p||_2 <= rho ||e||_2 always; for rho = 2 and p = 1 +- X^128,
    |p(zeta)|^2 = 2 at each root, so ||e p||_2 = sqrt(2) ||e||_2."""
    B, s1, mean = noise_cap(eta, l, k, m, lam)
    g = {1: 1.0, 2: sqrt(2)}[rho]
    err = sqrt(n*m)*B*g/2 + rho*(s1*W1/2 + W2/2 + 1)
    return err, rho*q/4, B/mean, s1

rng = np.random.default_rng(7)
def mul(a, b):                        # negacyclic product over the integers (b short)
    c = np.convolve(a.astype(object), b.astype(object)); r = c[:n].copy(); r[:n-1] -= c[n:]; return r
def cen(x): return (x + q//2) % q - q//2
def run(eta, l, m, W1, W2, worst):
    sh = lambda *d: rng.integers(-eta, eta+1, d)
    A = rng.integers(0, q, (l, l, n)); s, e = sh(l, n), sh(l, n)
    b = [(sum(mul(A[i][j], s[j]) for j in range(l)) + e[i]) % q for i in range(l)]
    K1, k2, E = [], [], []
    for c in range(m):
        z, e1, e2 = sh(l, n), sh(l, n), sh(n)
        K1.append([(sum(mul(A[i][j], z[i]) for i in range(l)) + e1[j]) % q for j in range(l)])
        k2.append((sum(mul(b[i], z[i]) for i in range(l)) + e2) % q)
        E.append(cen(k2[-1] - sum(mul(K1[-1][j], s[j]) for j in range(l))))
    mu = rng.integers(0, 2, 128); j0 = 5
    def row(a, j): return np.array([a[j-i] if i <= j else -a[n+j-i] for i in range(n)], dtype=object)  # (a r)_j = <row, r>
    if worst:
        r = [np.array([1 if v > 0 else 0 for v in row(E[c], j0) + row(E[c], j0+128)]) for c in range(m)]
        u1 = [np.array([0 if v > 0 else W1-1 for v in row(s[j], j0) + row(s[j], j0+128)]) for j in range(l)]
        u2 = np.full(n, W2-1)
    else:
        r = rng.integers(0, 2, (m, n)); u1 = rng.integers(0, W1, (l, n)); u2 = rng.integers(0, W2, n)
    c1 = [(sum(mul(K1[c][j], r[c]) for c in range(m)) + u1[j]) % q for j in range(l)]
    c2 = (sum(mul(k2[c], r[c]) for c in range(m)) + u2 + (q-1)//2*np.concatenate([mu, mu])) % q
    one = np.ones(n, dtype=int)
    mid2 = sum(mul(E[c], one) for c in range(m)) - (W1-1)*sum(mul(s[j], one) for j in range(l)) + (W2-1)  # twice the midpoint
    y = cen(c2 - sum(mul(c1[j], s[j]) for j in range(l)) - mid2//2)
    got = np.array([0 if abs(y[j]) + abs(y[j+128]) < q//2 else 1 for j in range(128)])
    x = cen(y - (q-1)//2*np.concatenate([mu, mu]))
    return "pass" if (got == mu).all() else "MISREAD", int(abs(x[j0]) + abs(x[j0+128])), q//2

for name, eta, l, m in (("ML-DSA-87", 2, 7, 121), ("ML-DSA-87", 2, 7, 122), ("control, ML-DSA-65", 4, 5, 89), ("control, too few columns", 2, 7, 110)):
    h, s = hiding(l, m, 128, 65536); e, cap, _, _ = extraction(eta, l, l, m, 128, 65536, 2, 240)
    print(f"{name}, m = {m}: log2 chi^2 {h:.1f}, distance 2^{h/2-1:.1f}, error bound {e/1e6:.2f}e6 against {cap/1e6:.2f}e6")
for name, a in (("ML-DSA-87, m = 122", (2, 7, 122, 128, 65536)), ("control, ML-DSA-65, m = 89", (4, 5, 89, 128, 65536))):
    for worst in (False, True): print(name, "committer aims at one bit:" if worst else "honest committer:", *run(*a, worst), flush=True)
