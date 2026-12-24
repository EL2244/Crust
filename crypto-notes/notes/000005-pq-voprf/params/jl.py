"""Masked modular ternary JL bound.  R <- Bin_1^{kappa x D}, s in Z_q^D with ||s mod+- q|| >= B, y arbitrary (fixed before R), c = q/B.
Pr[ ||R s + y mod+- q||^2 <= x B^2 ] <= exp(t x) mu_c(t)^kappa,
mu_c(t) = max( (th(0)+th(1))/2,  sup_{0<u<1} G(u) ),  th(v) = sum_j exp(-t (v+jc)^2),
G(u) = (1-f) E th(u X_n) + f E th(u X_{n+1}),  n=floor(1/u^2), f=1/u^2-n, X_n = Bin(2n,1/2)-n   (used for u^2 >= 1/N0)
tail bound for u^2 <= 1/N0:  T = (1+t)^(-1/2) * W * (1 + 2 sum_{l>=1} exp(-pi^2 l^2 N0/(1+t))),  W = sum_j exp(-t j^2 c^2/(1+t)).
certify(t, c, target) shows mu_c(t) <= target in interval arithmetic, over a partition of u^2 in [1/N0, 1]."""
from math import comb
from mpmath import iv
N0 = 8
def th_iv(v, t, c):
    """upper envelope of th_{c'}(v), valid for every c' >= c: e^{-t v^2} + sum_{j>=1} [exp(-t max(0, jc-|v|)^2) + exp(-t (jc)^2)]"""
    a = abs(v); s = iv.exp(-t*v**2)
    for j in range(1, 5):
        g = j*c - a
        g = iv.mpf([max(g.a, 0), max(g.b, 0)])
        s += iv.exp(-t*g**2) + iv.exp(-t*(j*c)**2)
    # j>=5, |v| <= (N0)/sqrt(N0-1) <= 2c: each term <= exp(-t ((j-2)c)^2); sum <= 4 exp(-t (3c)^2)
    return s + iv.mpf([0, 1])*4*iv.exp(-t*(3*c)**2)
def certify(t, c, target):
    iv.dps = 30
    t = iv.mpf(t); c = iv.mpf(c)
    ok = ((th_iv(iv.mpf(0), t, c)+th_iv(iv.mpf(1), t, c))/2).b <= target
    W = sum(iv.exp(-t*j*j*c*c/(1+t)) for j in range(-20, 21)) + iv.mpf([0, 1e-60])
    T = W/iv.sqrt(1+t)*(1+2*sum(iv.exp(-iv.pi**2*l*l*N0/(1+t)) for l in range(1, 20)) + iv.mpf([0, 1e-60]))
    ok &= T.b <= target
    def E(u, n): return sum(comb(2*n, i)*th_iv(u*(i-n), t, c) for i in range(2*n+1))/4**n
    cells = 0
    for n in range(1, N0):
        stack = [(0.0, 1.0)]          # f in [lo,hi], u^2 = 1/(n+f)
        while stack:
            lo, hi = stack.pop(); f = iv.mpf([lo, hi]); u = iv.sqrt(1/(n+f))
            a, b = E(u, n), E(u, n+1)
            val = a + f*(b-a)
            cells += 1
            if val.b > target:
                if hi-lo < 2**-16: return False, cells
                mid = (lo+hi)/2; stack += [(lo, mid), (mid, hi)]
    return bool(ok), cells
