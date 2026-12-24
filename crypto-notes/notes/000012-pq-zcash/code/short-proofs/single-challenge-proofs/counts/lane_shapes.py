# Parameters of the lane scheme (Section G): widths, norm bounds, moduli, errors and the size of the upload.
# Writes ../lanes/shapes.txt, which the wallet reads. Widths are s = sqrt(2 pi v) for integer variances v.
import os, sys
from math import ceil, erf, exp, floor, log2, pi, sqrt
import numpy as np
from scipy.stats import gamma
from sympy import isprime

eta = 5.39
eps0 = 2*exp(-pi*eta**2)
budget = 2*pi/(4*eta**2)                 # 1/v0 + |challenge|^2/v1 must stay below this
EQUATIONS, BUS = 7936, 256               # gate equations of a lane; bits passed by each of the two families

def rice(sd, step=1):
    """Expected bits of the best Rice code for a Gaussian of deviation sd, rounded to multiples of step."""
    sd /= step
    if sd > 40: 
        k0 = int(log2(sd)); x = np.arange(-8*64, 8*64 + 1)*sd/64; p = np.exp(-x*x/2/sd**2); p /= p.sum()
        return min((float((p*(2*abs(x)/2**k - 0.5).clip(0)).sum()) + 1.06 + k, k) for k in (k0 - 1, k0, k0 + 1))
    x = np.arange(-int(10*sd) - 3, int(10*sd) + 4)
    p = np.array([erf((t + .5)/sd/sqrt(2)) - erf((t - .5)/sd/sqrt(2)) for t in x])/2
    z = np.where(x > 0, 2*x - 1, -2*x)
    return min((float((p*((z >> k) + 1 + k)).sum()), k) for k in range(8))

def short_lifts(l, kp, rng=np.random.default_rng(1)):
    """99.5% quantile of the maximum over roots of sum |c''(zeta)|^2."""
    out = []
    for _ in range(2000):
        b = rng.integers(0, 2, (kp + 1, l)); b[b.sum(1) > l/2] ^= 1
        out.append((abs(np.fft.fft(np.where(np.cumsum(b, 1) % 2 == 1, 1, -1)*b, axis=1))**2).sum(0).max())
    return np.quantile(out, .995)

def shape(name, l, k, kp, n, m0, bits, n2, bits2, ratio=4, ratio2=4, cells=False):
    e, H, D = l - 1, 8192, 6 if cells else 3
    rows, mean, var = (e//2, 2.25, 1.6875) if cells else (e, 1.5, 2.25)      # moments of |C_aj|^2
    Ng, Ngl = ceil(EQUATIONS/e), 2*ceil(BUS/e)
    VG, VQ, VJ, V2 = ceil((D - 1)*k/kp), ceil(max(D - 1, 2)*k/kp), ceil(k/kp), ceil(2*k/kp)
    V, H2 = VQ + 2*VJ, Ng*VG + Ngl*(VJ + V2)
    # ring half, with Delta'_1 = 1; it fixes the prime
    mu = 4*e*e/(2*pi); tau0 = 3.6*e/sqrt(2*pi)
    c1 = max(mu*gamma.ppf(1 - .005/(e/2), kp + 1), (kp + 1)*l*l/4); c2 = short_lifts(l, kp)
    u0 = ceil(1/(.4*budget)); left = budget - 1/u0
    u1, u2 = ceil(c1/(left*11/12)), ceil(c2/(left/12))
    s1, s2 = (kp + 1)*mu, (kp + 1)*l/2*.94
    N2, Nr = n2 + H2, Ng + Ngl
    G2, Gr = sqrt(l/2*(N2 + sqrt(156*N2) + 78)), sqrt(l/2*(Nr + sqrt(156*Nr) + 78))
    def ring(Q):
        R = [ceil(Q/2**b) for b in bits2]; v = u1 + u0*s1*1.08
        b0 = ceil((ratio2**2*H2*l*4*v + n2*(l*v + e*(R[0]**2*s1*1.08 + R[2]**2)/12))*1.03)
        b1 = ceil((l*v + e*(R[1]**2*s1*1.08 + R[3]**2)/12)*1.7)
        return R, b0, b1, 2*sqrt(b1) + (2*G2 + Gr/ratio2)*sqrt(b0)
    Q = 2.0**44
    for _ in range(200): Q = 8*tau0*ring(Q)[3]*1.001
    Q = int(Q)//(8192*l)*(8192*l) + 1
    while not (isprime(Q) and Q > 8*tau0*ring(Q)[3]): Q += 8192*l
    R2, b20, b21, Om2 = ring(Q)
    # wire half, scaled up to Q by Delta_1
    op2 = mean*(sqrt(rows) + sqrt(k))**2*1.04**2; rm, rx = mean*k, mean*k + 3.5*sqrt(var*k)
    a = sqrt(rm)/(sqrt(rm) + sqrt(op2)); v0 = ceil(1/(a*budget)); v1 = ceil(op2/(budget - 1/v0)); op2 = floor(v1*(budget - 1/v0))
    N = n + m0; G = sqrt(N/2 + sqrt(94*N) + 113) if cells else sqrt(N/2 + sqrt(75*N) + 75)
    factor = 4*sqrt(3)*(1 + 2*k) if cells else 200
    R = [ceil(Q/2**b) for b in bits]; vz = v1 + v0*rx
    def wire(d1):
        b0 = ceil(((ratio*d1)**2*m0*vz + n*(d1*d1*vz + (R[0]**2*rx + R[2]**2)/12))*(1 + 4.5*sqrt(2/min(n, m0))))
        b1 = ceil((13.2 if cells else 12)*sqrt(d1*d1*vz + (R[1]**2*rx + R[3]**2)/12))
        return b0, b1, b1 + 2*G*sqrt(b0)
    d1 = max(d for d in range(1, 1 << 17) if factor*wire(d)[2] <= Q) if factor*wire(1)[2] <= Q else None
    b0, b1, Om = wire(d1)
    eps = 1.001*((max(D + 1, 4)*k + 1)*2.0**-e + V*2.0**-175)
    Nc = k*(n + m0 + H) + (kp + 1)*l*(H2 + n2 + V)
    # upload
    vm = v1 + v0*rm; extra = 0.11 if cells else 0
    kz = rice(sqrt(vm)); hA = rice(sqrt(d1*d1*vm + R[0]**2*rm/12), R[2]); hB = rice(sqrt(d1*d1*vm + R[1]**2*rm/12), R[3])
    w = k*(n*bits[0] + H*bits[1]) + rows*(m0*(kz[0] + extra) + n*hA[0] + H*(hB[0] + 1))
    ka, kb = rice(2*sqrt(u1 + u0*s1)), rice(2*sqrt(u2 + u0*s2))
    h2 = [rice(sqrt(2*(u + u0*s) + 2*r*r*s/12), rm_) for u, s in ((u1, s1), (u2, s2)) for r, rm_ in ((R2[0], R2[2]), (R2[1], R2[3]))]
    r = (kp + 1)*e*(n2*bits2[0] + V*bits2[1]) + H2*l*(ka[0] + kb[0]) + e*(n2*(h2[0][0] + h2[2][0]) + V*(h2[1][0] + h2[3][0]))
    # first level of the prehash: ring entries are split in two
    sq = lambda b: 4.0**b/12
    half = lambda b: sq(b//2) + sq(b - b//2)
    x1 = k*(n*sq(bits[0]) + H*sq(bits[1])) + rows*(n*sq(bits[2]) + H*sq(bits[3])) \
        + e*((kp + 1)*(n2*half(bits2[0]) + V*half(bits2[1])) + 2*(n2*half(bits2[2]) + V*half(bits2[3])))
    M1 = (k + rows)*(n + H) + 2*e*(kp + 3)*(n2 + V); bh = ceil(1.02*x1)
    print("%s: l %d k %d D %d | n %d m0 %d k' %d V %d H' %d n' %d | log Q %.2f, log Q/Delta %.2f, log Q/Delta_1 %.2f, log Q/Delta' %.2f"
          % (name, l, k, D, n, m0, kp, V, H2, n2, log2(Q), log2(Q/ratio/d1), log2(Q/d1), log2(Q/ratio2)))
    print("   Q/Omega %.1f (needs %.1f), Q/(8 tau0 Omega') %.4f, -log eps %.1f, -log eps_key %.1f, zero knowledge 2^-%.1f"
          % (Q/Om, factor, Q/(8*tau0*Om2), -log2(eps), -log2(H/128*exp(-75) + e*V*exp(-78)), -log2(4.01*Nc*eps0)))
    print("   upload %.2f MB (wire half %.2f, ring half %.2f); integers t_a[p] %d; prehash input %d entries, norm 2^%.1f"
          % ((w + r)/8e6, w/8e6, r/8e6, rows*H, M1, log2(bh)/2))
    assert e*H <= 2**22 and kp <= 140 and H/128 <= 148 and V <= 35 and Nc*eps0 < 1e-3 and sqrt(bh) <= Q/8
    return dict(name=name, l=l, k=k, kp=kp, n=n, m0=m0, n2=n2, Q=Q, d=ratio*d1, d1=d1, d2=ratio2, v0=v0, v1=v1, op2=op2, u0=u0, u1=u1, u2=u2,
                bits=bits, bits2=bits2, b0=b0, b1=b1, b20=b20, b21=b21, bh=bh, rice=[kz[1], hA[1], hB[1], ka[1], kb[1]] + [h[1] for h in h2], M1=M1)

def shapes():
    return [shape("74, B.2", 163, 74, 25, 1920, 1664, (24, 15, 20, 11), 17, (35, 27, 26, 18), ratio=2),
            shape("74, B.5", 163, 74, 25, 2048, 1920, (27, 18, 23, 14), 17, (35, 27, 26, 18), cells=True),
            shape("290, B.2", 163, 290, 58, 1920, 1920, (25, 16, 20, 11), 17, (36, 28, 26, 18))]

if __name__ == "__main__":
    print("eta %.2f, epsilon 2^%.1f" % (eta, log2(eps0)))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lanes/shapes.txt"), "w") as f:
        for s in shapes()[:1]:
            f.write(" ".join(str(x) for key in "l kp n m0 n2 Q d d1 d2 v0 v1 op2 u0 u1 u2".split() for x in [s[key]]) + " "
                    + " ".join(map(str, list(s["bits"]) + list(s["bits2"]) + [s[x] for x in "b0 b1 b20 b21 bh".split()] + s["rice"])) + "\n")
