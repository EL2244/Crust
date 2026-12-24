"""The counts of Theorem 4 of proofs/dealt-noise.md: local tests beside hidden Gaussian noise of any share.

Run: python3 dealt_noise_bound.py

For a square Q, M >= (E Q - sqrt(D) |T^-1 (Q - E Q)|) / E Q(Z + nu). We mirror the axis, so Q has positive Hermite
coefficients and the shift is -nu. A search in doubles finds Q, and the worst interval is evaluated again in 60 digits.
"""
import numpy as np
from mpmath import factorial, log as mlog, mp, mpf, sqrt as msqrt
from scipy.optimize import minimize
from scipy.special import gammaln

mp.dps = 60
def lin(J):
    C = np.zeros((2*J+1, J+1, J+1))
    for j in range(2*J+1):
        for a in range(J+1):
            for b in range(J+1):
                s, odd = divmod(a+b+j, 2)
                if not odd and s >= max(a, b, j): C[j,a,b] = np.exp(.5*(gammaln(a+1)+gammaln(b+1)+gammaln(j+1))-gammaln(s-a+1)-gammaln(s-b+1)-gammaln(s-j+1))
    return C
_C = {}
def search(nu, v2, lD, J):
    C = _C.setdefault(J, None)
    if C is None: C = _C[J] = lin(J)
    j = np.arange(2*J+1); w = (-1.)**j*np.exp(j*np.log(nu)-.5*gammaln(j+1)); r = np.exp(-j*np.log(v2)); r[0] = 0; sD = np.exp(lD/2)
    def f(a):
        a = np.clip(a, -300, 30); q = np.exp(a-a.max()); Cq = C@q; P = Cq@q; dP = 2*Cq*q[None,:]
        num = w@P; S = np.sqrt(r@(P*P)); den = P[0]-sD*S
        if den <= 1e-12*P[0] or num <= 0: return 10+np.log(sD*S/P[0]), ((r*P)@dP)/(S*S)-dP[0]/P[0]
        return np.log(num)-np.log(den), (w@dP)/num-(dP[0]-sD*((r*P)@dP)/S)/den
    best = (0, None); k = np.arange(J+1)
    for th in (.3, 1, 2, 4, 6, 8):
        for damp in (0, .05, .2):
            x = minimize(f, k*np.log(th/2)-.5*gammaln(k+1)-damp*k*k, jac=True, method='L-BFGS-B', options=dict(maxiter=3000))
            if x.fun < best[0]: best = (x.fun, np.clip(x.x, -300, 30))
    return best
def exact(a, nu, v2, lD2):
    """ln M at q = sum e^(a_k) h_k, from the product formula for Hermite polynomials."""
    J = len(a)-1; q = [mpf(float(np.exp(x-max(a)))) for x in a]; nu, v2 = mpf(nu), mpf(v2); P = []
    for j in range(2*J+1):
        t = mpf(0)
        for x in range(J+1):
            for y in range(J+1):
                s, odd = divmod(x+y+j, 2)
                if not odd and s >= max(x, y, j): t += q[x]*q[y]*msqrt(factorial(x)*factorial(y)*factorial(j))/(factorial(s-x)*factorial(s-y)*factorial(s-j))
        P.append(t)
    num = sum((-nu)**j/msqrt(factorial(j))*P[j] for j in range(2*J+1)); S = msqrt(sum(P[j]**2/v2**j for j in range(1, 2*J+1)))
    return float(mlog((P[0]-mpf(2)**(mpf(lD2)/2)*S)/num))
def lnM(nu, v2, lD2, check=False):
    J = 36 if v2 > .45 else 22; f, a = search(nu, v2, lD2*np.log(2), J)
    return (exact(a, nu, v2, lD2) if check else -f)


b0 = 0.0203
print("control: tables reach ln M / B = 5.01 at (B, rho) = (0.15, 6) and 4.85 at (0.0175, 5) for D = 2^-75; the bound gives",
      [round(lnM(B, 1 / (1 + r), -75, True) / B, 2) for B, r in ((0.15, 6), (0.0175, 5))])
grid = [0.0] + [g for g in 0.25 * 1.06 ** np.arange(170) if g < 4200]
for lD2 in (-62, -56):
    for T in (7, 9, 13, 17):
        w = []
        for a, b in zip(grid[:-1], grid[1:]):
            nu, v2 = b0 * np.sqrt(T + a), 1 / (1 + b)
            j = nu * nu / 2 - nu * 2 ** (lD2 / 2) / np.sqrt(v2)
            w.append((T * (max(lnM(nu, v2, lD2), j) if a < 400 or T * j < 8 else j), a, b))
        x, a, b = min(w)
        print("log2 D = %d, T = %d: any share at least %.3g (rho from %.1f to %.1f; 60 digits %.3g); past the grid over %.2g"
              % (lD2, T, np.exp(x), a, b, np.exp(T * lnM(b0 * np.sqrt(T + a), 1 / (1 + b), lD2, True)),
                 np.exp(0.999 * T * b0 * b0 * (T + grid[-1]) / 2)))
