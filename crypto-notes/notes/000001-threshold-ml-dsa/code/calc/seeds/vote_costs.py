#!/usr/bin/env python3
# python3 calc/seeds/vote_costs.py
# Sizes of a self-contained vote for a lattice threshold VRF (ideas/seeds/self-contained-votes.md),
# at 25, 37, 64 and 100 parties and block sizes 430 and 650, with the routes that lose.  About 30 seconds.
"""Norms and challenge sets come from vote_norms.py.  Lattice prices are published formulas used as black boxes: the primal
condition of Alkim, Ducas, Poppelmann and Schwabe (2016) with the Bai-Galbraith scaling of a small secret, and the
Micciancio-Regev root-Hermite rule for MSIS in the 2-norm."""
import sys, os
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
from math import log, log2, sqrt, pi, e, ceil, exp, erfc, cosh, cos, sin, floor
from functools import lru_cache
def ldelta(b): return log2(((pi*b)**(1/b)*b/(2*pi*e))**(1/(2*(b-1))))
def breaks(b, n, lq, lse, lss, mmax):
    ld = ldelta(b); step = max(1, n//200)
    return any(lse + log2(b)/2 <= (2*b-(n+m+1)-1)*ld + (m*lq + n*(lse-lss))/(n+m+1) for m in range(step, min(mmax, 12*n)+1, step))
def blocksize(n, lq, lse, lss, mmax=10**9):
    lo, hi = 60, 5000
    while lo < hi:
        mid = (lo+hi)//2
        if breaks(mid, n, lq, lse, lss, mmax): hi = mid
        else: lo = mid+1
    return lo
@lru_cache(None)
def dim(lq, lse, lss, target, unit, mmax=10**9):
    lo, hi = 1, 40000//unit
    while lo < hi:
        mid = (lo+hi)//2
        if breaks(target-1, mid*unit, lq, lse, lss, mmax): lo = mid+1
        else: hi = mid
    return lo*unit
def sis_ok(rows, cols, lq, lbeta, target):
    ld = ldelta(target); m = min(cols, sqrt(rows*lq/ld)); return lbeta < min(lq, m*ld + rows*lq/m)
def gauss_bits(s): return log2(s*sqrt(2*pi*e)) + 0.05          # entropy coding, as with rANS
def chi(n, bits):                                               # Chernoff bound on the norm of n unit sub-Gaussian coordinates
    lo, hi = 1.0, 100.0
    for _ in range(60):
        y = (lo+hi)/2
        if n/2*(y-1-log(y)) < bits*log(2): lo = y
        else: hi = y
    return sqrt(n*hi)
@lru_cache(None)
def hint_bits(s):                                               # entropy of round(u + x) - round(u), x ~ N(0, s^2), u uniform
    P = lambda x: 0.5*erfc(-x/(s*sqrt(2))); K = int(8*s)+2; H = 0
    for k in range(-K, K+1):
        p = sum(P(k+1-(i+.5)/32) - P(k-(i+.5)/32) for i in range(32))/32
        if p > 1e-12: H -= p*log2(p)
    return H + 0.02
@lru_cache(None)
def sigma3(k, M, eps):                                          # width of the projection mask in units of |noise|_2
    lo, hi = 1.0, 1000.0
    for _ in range(40):
        s = sqrt(lo*hi); best = 0; th = 1.0
        while (x := (th*th+th)*0.4/s**2) < 1: best = min(best, -th*log(M) - k*log(1-x)); th *= 1.03
        if best <= -eps*log(2): hi = s
        else: lo = s
    return hi
# N: conductor m, log2 of lam_f, lam_q, G, L0
NORMS = {25: (32, 12.02, 14.35, 7.34, 9.57), 37: (64, 18.83, 19.86, 17.32, 13.58), 64: (64, 26.52, 27.55, 18.21, 22.34), 100: (128, 39.84, 40.69, 30.18, 33.85)}
# (degree, level): |c|_2^2, |c|_1, operator norm; each set holds at least 2^(lambda + 1) challenges (vote_norms.py)
CH = {(64, 128): (71, 52, 14.5), (64, 192): (284, 110, 29.0), (128, 128): (32, 32, 10.7), (128, 192): (66, 62, 15.4)}
TER = log2(sqrt(2/3)); EPS = 71                                 # 2^64 labels, 2^7 parties
@lru_cache(None)
def commitment(lq, lam, target, d, ell, extra=0, other=None):
    """One-time BDLOP commitment with a Hint-MLWE opening: least bits of (t_A, hints, z_2)."""
    tau, l1, op = CH[(d, lam)]; eta = sqrt(log(2*d*2.0**(EPS+9))/pi)/sqrt(2*pi)
    sz = 2*eta*(op + sqrt(tau)); best = None; lw = log2(sqrt(2)*eta)
    if other: tau, op, sz, lw = other[0], other[1], other[2] or 2*eta*(other[1] + sqrt(other[0])), other[3] if other[3] is not None else lw
    for kap in range(d, 40*d, d):
        nu = dim(lq, lw, lw, target+extra, d, kap+ell)
        for D in range(0, 16):
            for lg in range(5, 24):
                sh2 = sz*sz + tau*4**D/12; B = 1.05*sqrt((nu+ell)*sz*sz + kap*(sh2 + 4**lg/12))
                if sqrt(sh2)/2**lg < 40 and sis_ok(kap, kap+ell+nu, lq, log2(8*op*B), target):
                    parts = (kap*(lq-D), kap*hint_bits(max(0.01, round(sqrt(sh2)/2**lg, 2))), (nu+ell)*gauss_bits(sz))
                    if best is None or sum(parts) < best[0]: best = (sum(parts), parts, dict(kappa=kap, nu=nu, D=D, lgamma=lg, lbeta=round(log2(8*op*B), 1), sigma_z2=round(sz)))
        if best and kap > best[2]['kappa'] + 2*d: break
    return best
def design(N, lam, target, gap, lb, form="switch", lq=None, d=64, alpha=5.4, M3=32, zeta=3.0, extra=0, unit=256, dens=2/3, radius="honest", slack=1, sl=None):
    """gap: -log2 of the chance of two values for a label (None: FHE form).  lb: bits of a gadget digit.
    radius: "honest" bounds votes under honest keys by the honest noise (static corruption, where no vote can be forged under an honest key);
    "all" bounds every accepted vote by E (adaptive corruption, without assuming that no vote can be forged under an honest key).
    slack: key generation proves a corrupt key's u_i and errors only up to this factor times the honest bounds."""
    if lq is None: return min((r for x in range(22, 41) if (r := design(N, lam, target, gap, lb, form, x, d, alpha, M3, zeta, extra, unit, dens, radius, slack, sl))), key=lambda r: r['vote'])
    m, lf, lqn, G, L0 = NORMS[N]; f = (N-1)//3; T = N-f; phi = m//2; tau, l1, op = CH[(d, lam)]
    L1 = G + log2(sqrt(2*phi/pi)); ls0 = log2(sqrt(2*log(2*phi*2.0**200)/pi)/sqrt(2*pi))
    polys = ceil(lam/log2(5)/(d//2)); k = polys*d//2; j = ceil(lam/(2*lq))
    Bn = chi(d, lam+7); s3 = sigma3(k, M3, EPS)*Bn; Z = zeta*s3           # in units of the scaled noise deviation
    gam_e = 4*d*sqrt(tau)*Bn; V = sqrt(2*log(2.0**(EPS+1)*2*k)*0.4)*Bn
    room = 2.0**lq/max(8*l1*Z + 4*gam_e, 20*4*k*V)                         # lifting condition (strict, since q-hat is a prime above 2^lq), and 5 % restarts at the edges
    n_h = 4096; lsr = round(log2(dens)/2, 2)
    for _ in range(6):
        sw = sqrt(n_h*dens/12 + 1/12)
        if room < 1.5*sw: return None
        pen = room/sqrt(room**2 - sw**2)                                   # modulus switching adds its rounding noise
        E = 4*Z*pen + slack*(n_h/room*pen + 30) if slack > 1 else 4*Z*pen + 2*n_h/3/room*pen + 30   # one accepted vote's error of 2 Y_i, in units of the total noise (a corrupt key: |u|_1 up to slack*n)
        if sl: E = 4*Z*pen + sl[0]*2*n_h/3/room*pen + sl[2]*30                     # separate slacks (vote_keygen_costs.py): |u|_1 over 2n/3, and |e|_2 over its honest size
        err = log2(2**lf*E + 2**lqn*30) if radius == "honest" else log2(2**lqn*E)   # error of 2Y
        share = (0.80, 0.15, 0.05) if form != "commit" else (0.0, 0.95, 0.05)
        if gap is not None:
            b = ceil(lam/d); rel = gap + log2(d*2**(b+1)) + err; smin = L1 + log2(sqrt(2)) + ls0; P = None
        else:
            P = 5 if lam == 128 else 9; rel = log2(2*P) + err + 0.1; smin = 44.3 + L0   # 2^64 labels, Renyi order 128, ciphertext noise 2^5 with norm bound 19
            if form == "relaxed":                                          # no range proof: the slack is a product of f challenge differences
                P = 163 if lam == 128 else 643; rel = log2(2*P) + lf + log2(2.2*sqrt(d)*4*alpha*sqrt(tau)*Bn) + f*log2(2.25*tau+1)/2 + log2(2*d/pi)/2 + 0.1
        rel = max(rel, lq + log2(4*tau+1) - log2(room/pen))                # the cofactor Q' must exceed the squared norm of a challenge difference
        rho_d = rel - log2(share[1])/2 + L1 + 0.5                           # log2(Q / sigma_0) of the distributed PRF
        if form == "commit":                                               # the share under a long-term BDLOP commitment
            lsig = smin - log2(share[1])/2; lQ = rel + lsig; n_d = dim(round(lQ, 1), round(lQ-rho_d, 1), round(lQ-rho_d, 1), target, 256)
            n_h = dim(round(lQ, 1), round(TER, 2), round(TER, 2), target, 256) + n_d; a = 0; dd = n_d; vk = n_d*lQ
        else:
            lQ = rel + smin
            for _ in range(6):
                n_d = dim(round(lQ, 1), round(lQ-rho_d, 1), round(lQ-rho_d, 1), target, 256)
                n_f = 0 if gap is not None else dim(round(lQ+10, 1), 1.7, round(TER, 2), target, 256)
                dd = (n_d+n_f)*ceil(lQ/lb); ks = log2(sqrt((4**lb-1)/12)*sqrt(dd)*1.04)
                lsig = max(ks - log2(share[0])/2, smin - log2(share[1])/2); a = lsig + log2(share[0])/2 - ks; lQ = rel + lsig
            n_h = dim(round(lQ+.05, 1), round(a-.05, 1), lsr, target, unit); vk = dd*(ceil(lQ) - floor(a))
    lQ2 = lQ - lsig + log2(room/pen)                                       # the switched modulus Q''
    Tr = sqrt(tau*dens*n_h*(1 + 4.0/sqrt(n_h/d))); sr = alpha*Tr          # the redraw keeps keys with max_k S_k under this bound; vote_redraw.py measures the share that passes (over 99 % at d = 64, about 98 % at d = 128)
    for kp in range(256, 4096, 256):                                       # rows that bind r
        gam_a = 8*kp*sqrt(tau)*13*sqrt(sw**2 + 4**(a-lsig)*room**2)
        su2, seh = (sl[1], sl[3]) if sl else (slack, slack)
        if sis_ok(kp, kp+n_h, lQ2, log2(sqrt((2.1*sr*sqrt(n_h) + 2*op*su2*sqrt(n_h))**2 + kp*((2 + 0.2*seh)*gam_a)**2)), target): break
    forged = lambda x: sis_ok(kp, kp + n_h + d*N, lQ2, log2(x*sqrt((2.1*sr*sqrt(n_h))**2 + 4*tau + kp*(2*gam_a)**2)), target)
    lo, hi = -8.0, 64.0                                                    # a forged vote under an honest key gives a short kernel vector of [B'|W|I], W uniform
    for _ in range(30): mid = (lo+hi)/2; lo, hi = (mid, hi) if forged(2**mid) else (lo, mid)
    forge = (round(lo, 1), forged(1), forged(2**(lo+0.2)))                 # bits to spare, the verdict, and the verdict just past the bound that the search found
    c = commitment(lq, lam, target, d, polys*d + j*d, extra)
    if c is None or not forge[1]: return None
    lG = floor(log2(s3*room/1.75))
    parts = dict(partial=d*ceil(rel - log2(sqrt(12*share[2]))), z_r=n_h*gauss_bits(sr), t_A=c[1][0], hints=c[1][1], z_2=c[1][2],
                 t_y=2*k*(lq-lG+0.01), z_3=2*k*gauss_bits(s3*room), h=j*d*lq, c=2*lam)   # h: each h_l without its constant term, which the check fixes at 0, and tau_l in its place
    if form == "relaxed": parts = dict(partial=parts['partial'], z_r=parts['z_r'], z_e=d*gauss_bits(4*alpha*sqrt(tau)*Bn*64), c=2*lam)
    vote = sum(parts.values())/8
    ajtai = lambda bits: log2(2*sqrt(bits/4*255/12)*1.1)**2/(4*ldelta(target))      # a lattice hash of 4-bit digits under an exact norm proof
    w_bits = c[2]['kappa']*(lq-c[2]['lgamma']) + 2*j*d*lq + d*(lQ2-log2(2*gam_e*room)) + kp*(lQ2-log2(2*gam_a))
    agg = None if form == "relaxed" else round((T*(parts['partial'] + parts['z_3'] + ajtai(parts['t_A']+parts['t_y']) + ajtai(w_bits))/8 + 75000)/1000)
    limbs = ceil((lQ + lb + log2(dd))/61)
    Mfin = exp(9.9/alpha + 1/(2*alpha**2))*exp(1/4)*exp(1/8); M1 = M3/(1-erfc(zeta/sqrt(2)))**(2*k)/0.95
    wit = T*(n_h + c[2]['nu'] + polys*d + j*d + c[2]['kappa'])                  # coefficients of the responses that a certificate's proof opens
    return dict(N=N, vote=round(vote), cert_B=T*round(vote), vk_B=round((vk + kp*lQ2)/8), witness=wit, save_u_as_rand=round(c[2]['nu']*gauss_bits(c[2]['sigma_z2'])/8), forge=forge, cert_kB=round(T*vote/1000), agg_kB=agg, label_Mmul=round(dd*n_h/256*limbs/1e6, 1), vote_kmul=round((dd*limbs + (kp//256+1)*n_h*2 + c[2]['kappa']*(c[2]['nu']+polys*d+j*d)/d)/1e3), vk_kB=round((vk + kp*lQ2)/8000), table_MB=round(N*(vk + kp*lQ2)/8e6, 1), share_kB=round((dd/max(1, ceil(lQ/lb)) if form != "commit" else n_d)*lQ/8000),
        logQ=round(lQ, 1), logQ2=round(lQ2, 1), logq=lq, n_r=n_h, n_prf=n_d, digits=dd, log_noise=round(lsig, 1), a=round(a, 1), exact=(a, lQ, lQ2), rho_d=round(rho_d, 1), slack=round(log2(4*Z*pen), 1), rows=k, checks=j, bind_rows=kp,
        sigma_r=round(sr), attempts=(round(M1), round(Mfin, 1)), beta_r=blocksize(n_h, lQ, a, lsr) if form != "commit" else None, **c[2], parts={x: round(y/8) for x, y in parts.items()})
def rotation_cost(N, lam, target):
    """FHE form: ring, modulus, key and a lower estimate of core-seconds a label, scaled from Deo et al. (2024/665): 6.03 ms for 445 external products at degree 2,048."""
    lQ = design(N, lam, target, None, 8)['logQ']; nl = 445 if lam == 128 else 700; rot = ceil(lam/log2(5 if lam == 128 else 9)); best = None
    for n in (4096, 8192, 16384, 32768):
        for ell in range(2, 12):
            for lg in range(8, 61):
                lF = lQ - 4 + log2(sqrt(nl*2*ell*n)*2**lg/sqrt(12)*3.2)             # noise of a blind rotation must switch down to 2^4
                if ell*lg >= lF - lg and not breaks(target-1, n, lF, 1.7, TER, 10**9):  # the lowest digit is dropped
                    t = rot*nl*6.03e-3/445*(n*log2(n))/(2048*11)*(2*ell+2)/4*ceil(lF/60)
                    if best is None or t < best[0]: best = (round(t), n, round(lF), ell, round(nl*2*ell*n*lF/8e6))
                    break
    return best
def losing_routes(N):
    """Rough prices at block size 430 and 2^-40 of three routes, in bytes: (short shares, exact norm proof, convolved responses), beside the base vote."""
    r = design(N, 128, 430, 40, 8); p = r['parts']; m, lf, lqn, G, L0 = NORMS[N]; f = (N-1)//3; T = N-f; n = r['n_prf']; slope = p['z_r']/(r['logQ']-r['a']) + 8
    ls = G + log2(sqrt(m/pi)) + 2.4; lq = ceil(ls + 19.6); j = ceil(64/lq)                     # a short share: width L1 sigma_0 sqrt((T - f) T), no switch
    short = p['partial'] + (n*gauss_bits(5.4*sqrt(71*n)*1.19*2**ls*sqrt((T-f)*T)/1.4) + commitment(lq, 128, 430, 64, 128+64*j)[0] + 128*(lq+3.5) + j*64*lq)/8 + 32
    lq = 42; c = commitment(lq, 128, 430, 128, 128*5, 0, (142, 20.5, None, None))[0]           # degree 128, challenges fixed by X -> 1/X; masks, two checks, one garbage term
    exact = 2*p['partial'] + p['z_r']*(1 + 0.5/13.6) - 11*slope + (c + 128*(lq+3.5) + 3*128*lq + 128*12)/8 + 32
    sr = 12.6*1.19*sqrt(2*r['n_r']/3/0.7); lq = 32; c = commitment(lq, 128, 430, 64, 256, 0, (64*51**2, 2.2*51*8, 12.6*1.3*sqrt(2*2600/3/0.25), round(TER, 2)))[0]
    conv = p['partial'] + (r['n_r']*gauss_bits(sr) + c + 128*(lq+3.5) + 2*64*lq + 64*8)/8 + 32
    return r['vote'], round(short), round(exact), round(conv)
def times(N, lam, target, mul=2.5e-6, gauss=3e-5, keccak=4e-4, ntt=2.5e-3):
    """Milliseconds for a check and a proof, from counts and unit costs (a product, a Gaussian sample, a Keccak permutation, a transform of 256 words)."""
    r = design(N, lam, target, 40, 8); n, kp = r['n_r'], r['bind_rows']; nc = r['kappa'] + r['nu'] + 2*r['rows'] + 64*r['checks']
    rows = (kp//256+1)*n*2 + r['kappa']*(nc-r['kappa'])/64; tr = (2*n + 2*nc + 2*kp)/256*ntt; hs = (kp*8 + 6000)/136*keccak
    return round(r['vote_kmul']*1e3*mul + tr + hs + r['rows']*32*4*mul, 2), round(r['attempts'][0]*(2*r['rows']*gauss + 12*keccak + r['rows']*128*1e-6) + r['attempts'][1]*((n+nc)*gauss + rows*mul + 2*tr + hs) + r['vote_kmul']*1e3*mul, 1)
def lanes_bits(Nmsg, per):                                       # LaV's equation (8) at its parameters, with the bits of a response coefficient given
    return 8*128*15 + (Nmsg+4)*128*28 + (9+Nmsg+3)*128*per
if __name__ == "__main__":
    # controls: ML-KEM-768's block size; a ternary instance of the homomorphic encryption standard; LNP22's parameters, read back through its 14.4 KB from literals alone, and its MSIS instance; the moment bound
    assert abs(blocksize(768, log2(3329), 0, 0, 768+256) - 624) <= 3
    assert 315 < blocksize(4096, 109, log2(3.19), TER) < 345
    s1, s2, s3_ = 19*59*32, 59*sqrt(25*128), 6*sqrt(337*2048)
    lnp = 9*128*23 + (2+4+2)*128*32 + 3*128 + 9*128*(2.57+ceil(log2(s1))) + 16*128*(2.57+ceil(log2(s2))) + 2.25*9*128 + 256*(2.57+ceil(log2(s3_)))
    assert abs(lnp/8192 - 14.4) < 0.2
    B2 = 2*s2*sqrt(2*25*128) + 2**9*59*sqrt(9*128) + 131052*sqrt(9*128); lb_ = log2(4*59*sqrt((2*s1*sqrt(2*8*128))**2 + B2**2))
    assert sis_ok(9*128, 33*128, 32, lb_, 300) and not sis_ok(8*128, 33*128, 32, lb_, 345)
    assert all((1+2*cosh(x*cos(t))+2*cosh(x*sin(t)))/5 <= exp(0.2*x*x) + 1e-12 for x in [i/20 for i in range(1, 400)] for t in [i*pi/80 for i in range(21)])
    assert not all((1+2*cosh(x))/3 <= exp(0.2*x*x) for x in [i/20 for i in range(1, 400)])
    isp = lambda p: p > 1 and all(p % i for i in range(2, int(sqrt(p))+1))
    order = lambda p, m: next(k for k in range(1, m) if pow(p, k, m) == 1)
    print("least norm of an odd prime ideal, degree 32 to 512:", [min(p**order(p, 2*d) for p in range(3, 20000, 2) if isp(p)) for d in (32, 64, 128, 256, 512)])
    print("at LaV's root Hermite factor 1.0045 (block size 338):", [design(N, 128, 338, 40, 8)['vote'] for N in NORMS], round(2**ldelta(338), 5))
    assert abs(lanes_bits(6, 9.07)/8192 - 8.8) < 0.05; print("exact range by LANES on 64 coefficients of 6 ternary digits: %.1f kB" % (lanes_bits(16, 9.4)/8000))
    print("base, short shares, exact norm, convolved responses (block size 430):", [losing_routes(N) for N in NORMS])
    for name, lam, target in (("block size 430", 128, 430), ("block size 650", 192, 650)):
        for gname, gap, rad in (("2^-40 a label", 40, "honest"), ("2^-64 a label", 64, "honest"), ("FHE form, exact", None, "honest"), ("agreed reference set, 2^-13", 13, "honest"),
                                ("chosen labels, 2^-40 a released label after the factor 2^5", 45, "honest"), ("adaptive corruption, every vote within E, 2^-40 a label", 40, "all")):
            print(name, "|", gname, "| key-switching key, 8-bit digits")
            for N in NORMS:
                r = design(N, lam, target, gap, 8, radius=rad); print("  ", r, flush=True)
                assert r['forge'][1] and not r['forge'][2]
        show = lambda title, fn: print(name, "|", title, [fn(N) for N in NORMS], flush=True)
        vk = lambda r: (r['vote'], r['vk_kB'])
        for x in (4, 16, 32): show("digits of %d bits: vote B, key kB" % x, lambda N: vk(design(N, lam, target, 40, x)))
        show("share under a BDLOP commitment: vote B, key kB", lambda N: vk(design(N, lam, target, 40, 8, "commit")))
        show("FHE form, relaxed proof alone", lambda N: vk(design(N, lam, target, None, 8, "relaxed")))
        show("challenge ring of degree 128", lambda N: design(N, lam, target, 40, 8, d=128)['vote'])
        show("module of degree 64 for r", lambda N: design(N, lam, target, 40, 8, unit=64)['vote'])
        show("more attempts (alpha 3.5, M3 128)", lambda N: design(N, lam, target, 40, 8, alpha=3.5, M3=128)['vote'])
        show("all three: 4-bit digits, degree 64, more attempts", lambda N: vk(design(N, lam, target, 40, 4, alpha=3.5, M3=128, unit=64)))
        for sl in (2**6, 2**12): show("keys proved to a slack of 2^%d: vote B, key kB" % round(log2(sl)), lambda N: vk(design(N, lam, target, 40, 8, slack=sl)))
        show("72 more bits on the one-time commitment", lambda N: design(N, lam, target, 40, 8, extra=247)['vote'])
        show("all losses of the secrecy proof charged in full (12 bits, and 77 on the commitment); soundness losses not charged", lambda N: design(N, lam, target+41, 40, 8, extra=223)['vote'])
        show("a short key with a quarter of its coefficients nonzero", lambda N: design(N, lam, target+8, 40, 8, dens=0.25, unit=64)['vote'] - design(N, lam, target, 40, 8, unit=64)['vote'])
        show("FHE form: core-seconds a label, ring, log2 modulus, digits, key MB", lambda N: rotation_cost(N, lam, target))
        show("estimated ms for a check and for a proof, after the label's product", lambda N: times(N, lam, target))
