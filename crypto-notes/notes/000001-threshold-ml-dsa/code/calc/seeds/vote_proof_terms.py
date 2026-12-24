#!/usr/bin/env python3
# python3 calc/seeds/vote_proof_terms.py   (about two minutes)
"""Terms in the proof of the self-contained vote:
the boundary chance with worst-case digits, the bound on the projection of the noise, the chance that a batch of
commitments fails, the chance that an honest noise fails its test, and what samplers must meet.  Sizes come from vote_costs.py,
and the exact distribution of the shared Gaussian sampler from rime/sampler.py.  The pass rate of a commitment counts the tests of step 3 and leaves out the return from step 5 on the norm of the opening (an estimated 0.3 to 0.4 % for a wrap alone)."""
import sys, os, importlib.util
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != here]  # numbers.py beside this file would hide the standard module
from math import log, log2, sqrt, pi, ceil, floor, exp, erfc, log1p
import numpy as np
from mpmath import mp, mpf
def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
vc = module("vote_costs", os.path.join(here, "vote_costs.py"))
gauss = module("sampler", os.path.join(here, "..", "rime", "sampler.py"))
LEVEL = {128: 430, 192: 650}
NC, NP, NS, NKEY = 2.0**72, 2.0**78, 2.0**75, 2.0**8      # commitments, projections, Sigma steps and key draws in one run
VOTES = 100*2.0**64
M3, ALPHA, ETA_COIN = 32, 5.4, 2.0**-46

def sizes(N, lam, gap=40, radius="honest"):
    """The cost model's values in absolute units: after the switch for the proof, before it for the key and the partial."""
    target = LEVEL[lam]; r = vc.design(N, lam, target, gap, 8, radius=radius); lq = r['logq']; d = 64
    m, lf, lT, G, L0 = vc.NORMS[N]; phi = m//2; tau, l1, op = vc.CH[(d, lam)]
    L1 = G + log2(sqrt(2*phi/pi)); ls0 = log2(sqrt(2*log(2*phi*2.0**200)/pi)/sqrt(2*pi))
    k = ceil(lam/log2(5)/32)*32; j = ceil(lam/(2*lq))
    Bn = vc.chi(d, lam+7); s3 = vc.sigma3(k, M3, vc.EPS)*Bn; Z = 3*s3; gam_e = 4*d*sqrt(tau)*Bn; V = sqrt(2*log(2.0**(vc.EPS+1)*2*k)*0.4)*Bn
    room = 2.0**lq/max(8*l1*Z + 4*gam_e, 20*4*k*V); n = 4096; lsr = round(log2(2/3)/2, 2); b = ceil(lam/d)
    for _ in range(6):
        sw = sqrt(n*(2/3)/12 + 1/12); pen = room/sqrt(room**2 - sw**2); E = 4*Z*pen + 2*n/3/room*pen + 30
        err = log2(2**lf*E + 2**lT*30) if radius == "honest" else log2(2**lT*E)
        rel = max(gap + log2(d*2**(b+1)) + err, lq + log2(4*tau+1) - log2(room/pen)); smin = L1 + log2(sqrt(2)) + ls0
        rho_d = rel - log2(0.15)/2 + L1 + 0.5; lQ = rel + smin
        for _ in range(6):
            nk = vc.dim(round(lQ, 1), round(lQ-rho_d, 1), round(lQ-rho_d, 1), target, 256); D = ceil(lQ/8)
            ks = log2(sqrt((4**8-1)/12)*sqrt(nk*D)*1.04); lsig = max(ks - log2(0.8)/2, smin - log2(0.15)/2); a = lsig + log2(0.8)/2 - ks; lQ = rel + lsig
        n = vc.dim(round(lQ+.05, 1), round(a-.05, 1), lsr, target, 256)
    assert n == r['n_r'] and nk == r['n_prf'] and nk*D == r['digits']
    sig = 2**lsig; eta = sqrt(log(2*d*2.0**(vc.EPS+9))/pi)/sqrt(2*pi); flat = 2/3*n*(1 + 4/sqrt(n/64))
    return dict(N=N, lam=lam, lq=lq, lQ=lQ, b=b, lf=lf, lT=lT, n=n, nk=nk, D=D, k=k, j=j, tau=tau, op=op, sig=sig, R=sig*pen/room,
        s_key=2**a, drop_key=max(0, floor(a)), s_prf=sig*sqrt(0.15), drop=floor(lsig + log2(sqrt(12*0.05))), Be=Bn*room, s3=s3*room,
        Z=floor(Z*room), V=ceil(V*room), grid=2**floor(log2(s3*room/1.75)), flat=flat, s_r=ALPHA*sqrt(tau*flat), eta=eta,
        s_rho=2*eta*sqrt((op + sqrt(tau))/sqrt(tau)), s_y=2*eta*sqrt(op*(op + sqrt(tau))), elems=(r['kappa'] + r['nu'])//64 + k//32 + j, radius=radius)

def boundary(p, worst=True):
    """log2 of the chance of two values: worst-case digits against the bound on a key's error, or the tail that a key fixed before the digits meets."""
    ne = p['nk']*p['D']; Bkey = vc.chi(ne, p['lam']+7)*sqrt(p['s_key']**2 + (4**p['drop_key']/12 if p['drop_key'] else 0))
    Bk = 128*sqrt(ne)*Bkey if worst else sqrt(2*log(128*2.0**(p['lam']+7)))*sqrt(5461.5)*Bkey
    E = p['R']*(4*p['Z'] + 1 + sqrt(p['n']*floor(p['flat']))) + 2*Bk
    r = 2**p['lf']*E + 2**p['lT']*30*p['sig'] if p['radius'] == "honest" else 2**p['lT']*E
    return log2(64*2**(p['b']+1)*r) - p['lQ'], Bk/p['sig'], 4*p['Z']*p['R']/p['sig']

lc = lambda t: -log(1+t) + t*log(t/(1+t))                 # ln max_x (1 - e^-x) e^(-t x)
TH = [0.05*i for i in range(1, 2400)]
def clip_fixed(x, lnM): return min(lc(t) - t*lnM + t*(t+1)*x*x/2 for t in TH)              # ln of the clipped mass for a shift of x deviations
def clip_mean(s, k, lnM): return min(lc(t) - t*lnM - k*log(1 - 0.4*t*(t+1)/s**2) for t in TH if 0.4*t*(t+1) < s*s)   # averaged over Pi; s = sigma_3 / B_e
def far(s, k, x2): return min(-u*x2 - k*log(1 - 0.8*u/s**2) for u in [s*s/0.8*i/2000 for i in range(1, 2000)])      # ln Pr[|Pi e|^2 > x2 sigma_3^2]
def smooth(s): return 2*sum(exp(-2*pi*pi*s*s*i*i) for i in range(1, 6))                   # relative ripple of a Gaussian of s steps over a coset


def rejection(p):
    a = 2*p['lam']; s = p['s3']/p['Be']; k = p['k']; lnMr = 9.9/ALPHA + 1/(2*ALPHA**2); Mr = exp(lnMr)
    dz = exp(clip_fixed(1/ALPHA, lnMr)); d3 = exp(clip_mean(s, k, log(M3)))
    x2 = max(2*(t*log(M3) - log(a) - lc(t))/(t*t+t) for t in TH)                          # a clipped mass above 1/a needs a shift above sqrt(x2) deviations
    d3a = d3 + 2*M3*exp(1.01*a/(M3-1) + far(s, k, x2))
    low = exp(min(-t*log(2.0**16/M3) - k*log(1 - 0.4*t*(t-1)/s**2) for t in TH if t > 1 and 0.4*t*(t-1) < s*s))    # targets below 2^-16
    lowz = exp(min(-t*log(2.0**16/Mr) + t*(t-1)/(2*ALPHA**2) for t in TH if t > 1))
    rip = 2*k*2*smooth(1.75)                                                               # the least width that the grid's rule allows
    step = lambda n, M, beta: n*(a/(a-1))*1.4*(beta + a*ETA_COIN**2)/M
    assert all(1 + M*exp(2/(M-1))/(M-1)**2 <= 1.4 for M in (Mr, M3))
    nats = step(NS, Mr, dz + lowz) + step(NP, M3, d3a*(1 + rip) + low) + (a/(a-1))*(NC*rip + NP*rip/(M3-1))
    box = (1 - erfc(3/sqrt(2)))**(2*k); g = p['grid']; d = np.arange(g)[:, None] + g*np.arange(-40, 40)[None, :]; w = np.exp(-d*d/(2*p['s3']**2))
    fit = (1 - ((w*(np.abs(d) > p['Z'])).sum(1)/w.sum(1)).min())**(2*k)                    # z_3 fits its box at the best coset for it
    unfit = (1 - fit)**2/(1 + exp(32*k/s**2)/M3*(1 + rip))/M3*(1 - rip - ETA_COIN)          # Cauchy-Schwarz at the longest shift, sqrt(32 n_p) B_e
    return dict(dz=log2(dz), d3=log2(d3), d3a=log2(d3a), far=log2(2*M3) + (1.01*a/(M3-1) + far(s, k, x2))/log(2), low=log2(low), rip=log2(rip), nats=nats, fit=fit, unfit=log2(unfit), Mr=Mr, box=box)

W = np.exp(1j*np.pi*np.outer(np.arange(64), 2*np.arange(32)+1)/64)
def noise_tail(p, keys, rng, shrink=1.0):
    """log2 of a Chernoff bound on Pr[|e-hat| > B_e] given the key, with digits and roundings as independent sub-Gaussians: the largest, the mean and the median over drawn keys."""
    R = p['R']; top = 2**p['lQ']/2/256**(p['D']-1); ve = p['s_key']**2 + (4**p['drop_key']/12 if p['drop_key'] else 0)
    vy = (p['s_prf']**2 + 4**p['drop']/12)/R**2; B2 = (shrink*p['Be'] - 4)**2; out = []; m = 4*p['nk']//256
    while len(out) < keys:
        S = (np.abs(rng.integers(-1, 2, (p['n']//64, 64)) @ W)**2).sum(0)
        if S.max() > p['flat']: continue
        lam = 64*ve*(5461.5*rng.gamma(m*(p['D']-1), 1, 32) + (top*top/3 + 1)*rng.gamma(m, 1, 32))/R**2 + vy + S/12
        th = np.linspace(0.3, 0.999, 700)[:, None]/(2*lam.max())
        out.append((-th[:, 0]*B2 - np.log(1 - 2*th*lam).sum(1)).min()/log(2))
    return max(out), log2(np.mean(2.0**(np.array(out) - max(out)))) + max(out), float(np.median(out))

def table(sig, w, cut, a):
    """ln of the divergence of order a of a table of w-bit tail sums, cut at cut deviations, from the discrete Gaussian."""
    mp.prec = 400; t = ceil(cut*sig); rho = [mp.exp(-mpf(x*x)/(2*mpf(sig)**2))*(2 if x else 1) for x in range(int(20*sig)+2)]
    Zall = sum(rho); Zin = sum(rho[:t+1]); above = [0]*(t+2); tail = mpf(0)
    for x in range(t, 0, -1): tail += rho[x]; above[x] = int(tail/Zin*2**w)
    above[0] = 2**w
    return mp.log(sum((mpf(above[x]-above[x+1])/2**w)**a/(rho[x]/Zall)**(a-1) for x in range(t+1)))/(a-1)
def levels(sig):
    n = 0
    while sig > 8:
        k = int(sqrt(sig/2.66)) + 2
        while 2.66*k*sqrt(1+k*k) > sig: k -= 1
        sig /= sqrt(1+k*k); n += 1
    return sig, n
def mask(p, w):
    """For a w-bit word scaled by the total weight: statistical distance per coordinate, and relative error within Z + V, the largest over all centres."""
    mp.prec = 300; g = p['grid']; cut = ceil(11*p['s3']/g) + 1; F = 256; q = int(mp.exp(-1/(2*mpf(p['s3'])**2))*2**F); q2 = q*q >> F
    rho = [1 << F]; step = q
    for x in range((cut + 12)*g): rho.append(rho[-1]*step >> F); step = step*q2 >> F
    tv = rel = 0.0
    for c in range(g):
        ds = [abs(t*g - c) for t in range(-cut, cut+2)]; T = sum(rho[x] for x in ds); out = sum(rho[abs(t*g - c)] for t in list(range(-cut-10, -cut)) + list(range(cut+2, cut+12)))
        Z = T + out; cum = last = 0; dist = out << w
        for x in ds:
            cum += rho[x]; thr = -((-cum << w)//T); gap = abs((thr - last)*Z - (rho[x] << w)); last = thr; dist += gap
            if x <= p['Z'] + p['V']: rel = max(rel, gap/(rho[x] << w))
        tv = max(tv, dist/(Z << (w + 1)))
    return log2(tv), log2(rel)
def flat_rate(n, keys, rng):
    ok = 0
    for _ in range(keys//100):
        S = (np.abs(rng.integers(-1, 2, (100, n//64, 64)).astype(float) @ W)**2).sum(1); ok += int((S.max(1) <= 2/3*n*(1 + 4/sqrt(n/64))).sum())
    return ok/keys

if __name__ == "__main__":
    P = [sizes(N, lam) for lam in (128, 192) for N in vc.NORMS]
    print("boundary chance, log2, with worst-case digits (with the tail for keys fixed before the digits); B_kappa and 4Z Q/Q-hat in deviations of the noise")
    for name, gap, rad in (("2^-40", 40, "honest"), ("2^-64", 64, "honest"), ("chosen labels, 2^-45", 45, "honest"), ("every vote within E, 2^-40", 40, "all")):
        rows = P if (gap, rad) == (40, "honest") else [sizes(N, lam, gap, rad) for lam in (128, 192) for N in vc.NORMS]
        print("  ", name, ["%.2f (%.2f) %d %d" % (boundary(p)[0], boundary(p, False)[0], *boundary(p)[1:]) for p in rows])
        assert all(boundary(p)[0] < -gap + 0.3 for p in rows)
    print("B_h in deviations of the noise of a partial beyond the dropped bits:", min(round((15*p['sig'] - 2**(p['drop']-1))/p['s_prf'], 1) for p in P), "; log2 chance that 200 commitments fail:", [round(200*log2(1 - rejection(p)['box']*(1 - 2*p['V']/2**p['lq'])**(2*p['k']))) for p in (P[0], P[4])])
    print("V over B_e, against sqrt(32) = %.3f:" % sqrt(32), [round(p['V']/p['Be'], 3) for p in P]); assert all(p['V'] >= sqrt(32)*p['Be'] for p in P)
    e = np.ones(32)*(1+0j); assert abs(np.sum(e).real - sqrt(32)*np.linalg.norm(e)) < 1e-9       # the case of equality, an identity on literals that tests no parameter
    rng = np.random.default_rng(1)
    print("log2 chance that an honest noise fails its test, largest, mean and median over 2,000 drawn keys:", ["%.0f %.0f %.0f" % noise_tail(p, 2000, rng) for p in P])
    c = noise_tail(P[0], 50, rng, 0.9); print("control, a bound 10 %% lower at 25 parties: %.0f %.0f %.0f" % c); assert c[2] > -135
    print("share of ternary keys that pass test 1, 20,000 keys at ranks 4,864 and 5,376:", [flat_rate(n, 20000, rng) for n in (4864, 5376)])
    counts = dict(y=NS*max(p['n'] for p in P), rho=2*NC*64*max(p['elems'] for p in P), J=NP, noise=2*VOTES*64, keys=NKEY*max(p['nk']*p['D'] + 1024 for p in P))
    print("log2 draws in a run, and log2 of the allowance per draw at 0.1 per kind:", {x: (round(log2(y), 1), round(log2(0.1/y), 1)) for x, y in counts.items()})
    for lam in (128, 192):
        gauss.ORDER = a = 2*lam; Q = [p for p in P if p['lam'] == lam]; near = lambda s: float(mp.log(gauss.divergence(round(s*s*2**16), 2**16)[0], 2))
        mp.prec = 400
        print("shared sampler, log2 ln R at order %d:" % a, "y", ["%.1f" % near(p['s_r']) for p in Q], "rho, y_rho %.1f %.1f" % (near(Q[0]['s_rho']), near(Q[0]['s_y'])),
              "noise at 25 parties %.1f" % near(Q[0]['s_prf']), "key errors", ["%.1f" % near(p['s_key']) for p in Q[:3]], flush=True)
        for p in (Q[1], Q[3]):
            base, L = levels(p['s_prf']); out = []
            for w in (56, 64, 96, 128):
                best = min((table(base, w, cut/4, a), cut/4) for cut in range(28, 53)); at11 = table(base, w, 11, a)
                out.append("%d bits: at 11 deviations %.1f, at the best cut (%.2f) %.1f, votes 2^%.1f" % (w, mp.log(at11, 2), best[1], mp.log(best[0], 2), log2(0.1/(2*64*2**L*(float(best[0]) + 2.0**-98)))))
            print("  noise at %d parties, base deviation %.2f, %d levels:" % (p['N'], base, L), "; ".join(out), flush=True)
        base, L = levels(Q[3]['s_key']); print("  key errors at 100 parties, base deviation %.2f, %d levels, log2 ln R per coefficient at 11 deviations:" % (base, L), ["%d bits %.1f" % (w, mp.log(2**L*(table(base, w, 11, a) + mpf(2)**-98), 2)) for w in (56, 64, 96)], "and 128 bits at 12 deviations %.1f" % mp.log(2**L*(table(base, 128, 12, a) + mpf(2)**-98), 2))
        print("  noise per coefficient from 96-bit tables cut at 11 deviations:", ["%.1f" % mp.log(2**levels(p['s_prf'])[1]*(table(levels(p['s_prf'])[0], 96, 11, a) + mpf(2)**-98), 2) for p in Q[1:]], "coefficients of y per vote", [round(p['n']*rejection(p)['Mr']*exp(3/8)) for p in (Q[0], Q[3])])
        for p in (Q[:2] if lam == 128 else Q[:1]):
            for w in (56, 64):
                tv, rel = mask(p, w); chi2 = (2*p['k']*2**tv)**2*(2**11 + 2) + (2*p['k']*2**rel)**2/M3*1.01
                print("  mask J on the grid %d from a %d-bit word: distance 2^%.1f, relative error 2^%.1f, ln R over a run %.3g" % (p['grid'], w, tv, rel, exp(1)*NP*a/2*chi2))
        chi2 = (2*p['k']*2.0**-59)**2*(2**11 + 2) + (2*p['k']*2.0**-51)**2/M3*1.01; print("  mask J at the requirement (2^-59, 2^-51): ln R over a run %.3f" % (exp(1)*NP*a/2*chi2)); assert exp(1)*NP*a/2*chi2 < 0.08
