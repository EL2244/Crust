#!/usr/bin/env python3
"""Key statistics and the optimiser. Nothing here is trusted: check.py re-verifies the output."""
import functools, math, sys
import numpy as np
from scipy.optimize import minimize, minimize_scalar
from common import *
S2P = 2*math.pi
@functools.lru_cache(None)
def keystats(cat, N, n, d, m, tau, R=600, seed=11):
    "per trial: integer G vectors of groups 0 and 1, ||k~||^2, and the K2 terms per row"
    rng = np.random.default_rng(seed); t = tpoly(cat, d); s = N//d; tw = np.exp(1j*np.pi*np.arange(N)/N); E = lambda a: np.fft.ifft(a*tw, axis=-1)*N
    back = lambda A: np.rint(np.real(np.fft.fft(A, axis=-1)/N/tw))
    up = np.zeros(N); up[::s] = t; te = E(up); cb = lambda *sh: E(rng.binomial(4, .5, sh+(N,))-2.0); mb = m*tau
    G1 = []; G2 = []; K = []; a = []; b = []
    for _ in range(R):
        S, Ee, Pr, Pu, Pv = cb(n, m), cb(n, m), cb(n, mb), cb(n, mb), cb(m, mb); f = np.zeros((tau, N)); f[:, ::s] = rng.random((tau, d))-.5; k = te*E(f)
        F = lambda A: (abs(A)**2).sum((0, 1))
        G1.append(back(F(Pr)+F(Pu))[:N//2]); G2.append(back(F(Pv))[:N//2]); K.append((abs(k)**2).sum()/N)
        Gm = te*(np.einsum('aiw,ajw->ijw', Ee, Pr)-np.einsum('aiw,ajw->ijw', S, Pu)+Pv)
        for j in range(tau):
            for i in range(m): Gm[i, j*m+i] += k[j]
        a.append(((abs(te*S)**2).sum((0, 2))+(abs(te*Ee)**2).sum((0, 2)))/N); b.append((abs(Gm)**2).sum((1, 2))/N)
    return np.array(G1), np.array(G2), np.array(K), np.array(a), np.array(b)
@functools.lru_cache(None)
def tmat(N):
    T = cos_table(); h = N//2; M = np.array([[cos_at(T, j*(2*i+1), N) for j in range(h)] for i in range(h)], float); M[:, 0] = 2**KAPPA; return M
def passes(g, G, N, d):
    ok = G[:, 0] <= g["f2"]
    if g["spectral"]:
        r = np.array([g["bd"][cls(i, d)] for i in range(N//2)])-G@tmat(N).T; ok &= (r.min(1) >= 0) & (r.max(1) < 2**g["nb"])
    return ok
# Failure rates at which thresholds are set by tail bounds of the form that Lean proves (Proof/Math/Live). Z_LIFT is a number of deviations (lift_bound).
P_SPEC, P_F0, P_F1, P_TP, P_K2, Z_LIFT, P_COIN, P_Z, P_RANGE = .25, .01, .04, .02, .06, 2.4, .005, .08, .02
def inv(f, p, lo, mul=4):
    hi = lo*mul
    for _ in range(40):
        mid = (lo+hi)/2
        if f(mid) <= p: hi = mid
        else: lo = mid
    return hi
def gam(n, b): return 1.0 if b <= n else math.exp(n*math.log(b/n)+n-b)
def cbdsq(n, T): return min(1, math.exp(minimize_scalar(lambda l: n*math.log(3/8+math.exp(l)/2+math.exp(4*l)/8)-l*T, bounds=(0, 1), method="bounded").fun))
def quad(F, V, s, T, c=0): return min(1, math.exp(minimize_scalar(lambda u: u/(2*s)*(F+c/(1-u)-T)+(u/(2*s))**2*V/(1-u), bounds=(0, .999), method="bounded", options=dict(xatol=1e-9)).fun))
@functools.lru_cache(None)
def chinv(n, p): return inv(lambda x: gam(n/2, x*n/2), p, 1.0, 2)
@functools.lru_cache(None)
def tnum(cat, d):
    "|t(w)|^2 per class, ||t||^2, max |t(w)|^2, mean |t(w)|^4"
    t = tpoly(cat, d); tt = t_emb2(t)*(1+1e-6); return tt, sum(x*x for x in t), tt.max(), float((tt**2).mean())
def lift_bound(cat, d, tau):
    "bound on the summed squared norms of tau lifts: the worst case for d = 64, else Z_LIFT deviations above the mean"
    tt, t2, st, t4 = tnum(cat, d)
    return tau*math.ceil(st*d/4) if d == 64 else math.ceil(tau*t2*d/12+Z_LIFT*math.sqrt(tau*d*(2*t4-1.2*t2*t2)/144))
@functools.lru_cache(None)
def cert(cat, N, n, d, m, tau):
    tt, t2, s1sq, _ = tnum(cat, d); ne = 2*n*tau*m; h = N//2; F2 = math.ceil(inv(lambda T: cbdsq(ne*N, T), P_F0, ne*N, 1.4)); best = None
    for capf in np.arange(1.2, 3.2, .05):
        cap = int(capf*2**KAPPA*ne*N); e = 0
        for _ in range(60): M = -(-(cap+e)//2**KAPPA); e = math.isqrt(((h-1)*M*F2+7)//8-1)+1
        f = lambda s2: sum(N//d*gam(ne, (min(cap, s2*2**KAPPA/x-e)-e)/2**KAPPA/N) for x in tt); lo = ne*N*s1sq
        if f(4*lo) <= P_SPEC:
            s2 = inv(f, P_SPEC, lo)
            if best is None or s2 < best[0]: best = (s2, cap, e, M)
    s2, cap, e, M = best; g = lambda F: dict(f2=F, fb=F.bit_length(), spectral=False, nb=0, bd=[], M=0, e=0)
    g1 = dict(f2=F2, fb=F2.bit_length(), spectral=True, nb=(cap+e).bit_length(), bd=[min(cap, int(s2*2**KAPPA/x)-e) for x in tt], M=M, e=e, sig2=s2)
    n2 = m*m*tau*N; F = math.ceil(inv(lambda T: cbdsq(n2, T), P_F1, n2, 1.6)); F3 = lift_bound(cat, d, tau)
    return dict(groups=[g1, g(F), g(F3)], s1=math.sqrt(s2), sv=s1sq*math.sqrt(N/2*F), sk=math.sqrt(s1sq*d/2*F3), s1sq=s1sq, t2=t2)
@functools.lru_cache(None)
def cl_sq(cat, N, n, d, m, tau, L):
    c = cert(cat, N, n, d, m, tau); _, t2, st, t4 = tnum(cat, d); ne = 2*n*tau*m; s1 = c["s1"]**2
    X = inv(lambda T: quad(ne*N*t2, ne*N*t4, st, T), P_TP, ne*N*t2, 1.5); F = 2*n*L*L*N*t2+N*X; V = (L*L*math.sqrt(2*n*N*t4)+math.sqrt(s1*N*X))**2
    return inv(lambda T: m*quad(F, V, L*L*st+s1, T, (math.sqrt(st*c["groups"][1]["f2"])+math.sqrt(c["groups"][2]["f2"]))**2), P_K2, F, 1.6)
def tag_bound(cat, d, tau, fh): return 0 if tau == 1 else lift_bound(cat, d, 1) if d == 64 else fh
def model(cat, lam, N, n, d, m, tau, G, q, du, dv, J1, J2, x=None, frob2=True, budget=.98, le=100, fh=None):
    X = {J: best_cert(J, lam)[0] for J in (J1, J2)}
    c = cert(cat, N, n, d, m, tau)
    x1, x2 = float(X[J1]), float(X[J2])
    D = G*tau*m*N; No = G*m*N; nN = G*n*N; eta2 = math.log(2*D*(1+2.0**le))/math.pi; s1, s2 = c["s1"], c["sv"]+c["sk"]; t2, s1sq = c["t2"], c["s1sq"]
    Fh = tag_bound(cat, d, tau, fh)
    Du, Dv = q/2**du, q/2**dv
    F1, F2, F3 = [g["f2"] for g in c["groups"]]; P1 = min(s1*s1, s1sq*F1) if frob2 else s1*s1
    f2 = (G*N*(min(c["sv"], s1sq*F2**.5)+math.sqrt(m*s1sq*F3))**2 if frob2 else No*s2*s2)/s2**2; u2, k2 = moment_u(J2, f2, le); u2 *= s2
    def ev(x, det=False):
        f = np.exp(np.append(x[:4], 0)); f *= budget/f.sum(); L = math.exp(x[4])
        if det: L = round(L)
        sM2 = s1*s1+(1+L*L)*s1sq+((1+d/2*Fh) if tau == 2 else 0); FM2 = G*N*P1+D*(1+L*L)*t2+(No*(1+Fh) if tau == 2 else 0)
        u1, k1 = moment_u(J1, FM2/sM2, le, True); u1 *= math.sqrt(sM2)
        sb2, sr2, sw2, sy2, syw2 = eta2/f[0], eta2*s1*s1/f[1], eta2*s2*s2/f[2], eta2*u1*u1/f[3], eta2*u2*u2/f[4]
        xi2, w2, T1, T2, sd1, sd2 = thresholds(cat, d, nN, D, No, tau, L, Fh, Du, Dv, J1, J2, sb2/S2P, sr2/S2P, sw2/S2P, sy2/S2P, syw2/S2P); B = math.sqrt(T1/x1); W = math.sqrt(T2/x2)
        a = math.floor(L); C = math.sqrt(cl_sq(cat, N, n, d, m, tau, a)*(1+a-L)+cl_sq(cat, N, n, d, m, tau, a+1)*(L-a))/L; use = (C*B+W)/(q/2); pen = max(0, L*B/(q/2)-.9)+max(0, 3*W/q-.99)
        if det: return dict(f=f, L=L, sb2=sb2, sr2=sr2, sw2=sw2, sy2=sy2, syw2=syw2, xi2=xi2, w2=w2, T1=T1, T2=T2, B=B, W=W, C=C, use=use+10*pen, Wf=W/(q/2), u1=u1, k1=k1, u2=u2, k2=k2, Fh=Fh, sM2=sM2, FM2=FM2, eta2=eta2, x=x, sd=(sd1, sd2))
        return math.log(use)+10*pen
    if x is None:
        x = [1.5, 3, -0.7, 3, 4.5]
        for st in (1, .3): x = minimize(ev, x, method='Nelder-Mead', options=dict(maxiter=450, xatol=2e-3, fatol=1e-6, initial_simplex=np.vstack([x, np.array(x)+st*np.eye(5)]))).x
    o = ev(x, True); o["zb"] = [zbits(sd, J) for sd, J in zip(o["sd"], (J1, J2))]
    qb = q.bit_length(); e = ext_deg(q, lam); o["e"] = e; nw = nN+D+J1+J2; o["nw"] = nw; A = pickA(lam, nw, q, e); o["A"] = A
    if max(o["zb"]) >= qb: o["use"] += 10
    o["req"] = (nN*du+No*dv)//8; o["z"] = 8*(words(J1, o["zb"][0])+words(J2, o["zb"][1])); o["total"] = o["req"]+o["z"]+A[0]; o["cert"] = c
    o["pk"] = 8*HW+(n*m+tau*n*m+tau*m*m)*N*qb//8
    return o
def ext_deg(q, lam): return next(e for e in (2, 3, 5, 7) if (q-1) % e == 0 and e*math.log2(q) >= lam+1)
def thresholds(cat, d, nN, D, No, tau, L, Fh, Du, Dv, J1, J2, vb, vr, vw, vy1, vy2):
    "norm bounds with worst-case rounding, the thresholds, and the deviation of one coordinate of z"
    st = tnum(cat, d)[2]; b = lambda v, n: math.sqrt(v*chinv(n, P_COIN)); br = b(vr, nN)
    xi = nN*(br*br+(br+Du/2+1)**2)+((1+L*L)*st+(tau-1)*(1+d/2*Fh))*D*(b(vb, D)+.5)**2; w = No*(b(vw, No)+math.sqrt(st)*(Dv/2+1))**2; s1, s2 = xi/2+vy1, w/2+vy2
    return xi, w, J1*s1*chinv(J1, P_Z), J2*s2*chinv(J2, P_Z), s1**.5, s2**.5
def cost(o): return o["total"]+30*work(o["q"].bit_length(), o["e"], o["A"])
def zbits(sd, J, tol=P_RANGE):
    b = 2
    while J*2*math.exp(-4**(b-1)/(2*sd*sd)) > tol: b += 1
    return b
def search(cat, lam, sh, q, Js1, Js2, margin=.97, dus=None, dvs=None, **kw):
    "for each (J1, J2), the three least usable du, each with its least dv; sorted by total"
    res = []; qb = q.bit_length()
    for J1 in Js1:
        for J2 in Js2:
            F = lambda du, dv: model(cat, lam, *sh, q, du, dv, J1, J2, **kw)
            if F(qb, qb)["use"] > margin: continue
            lo, hi = 6, qb
            while hi-lo > 1:
                mid = (lo+hi)//2
                if F(mid, qb)["use"] <= margin: hi = mid
                else: lo = mid
            for du in (hi, hi+1, hi+2):
                l2, h2 = 3, qb
                while h2-l2 > 1:
                    mid = (l2+h2)//2
                    if F(du, mid)["use"] <= margin: h2 = mid
                    else: l2 = mid
                o = F(du, h2); o.update(du=du, dv=h2, J1=J1, J2=J2, q=q, sh=sh); res.append(o)
    return sorted(res, key=lambda o: o["total"])
def show(o):
    lg = lambda v: round(math.log2(v)/2, 2)
    return f"lq {math.log2(o['q']):.2f} sh {o['sh']} du,dv {o['du']},{o['dv']} J {o['J1']},{o['J2']} use {o['use']:.3f} cost {cost(o):.0f} Wf {o['Wf']:.2f} L {o['L']} sb {o['sb2']**.5:.1f} lg sr {lg(o['sr2'])} sw {lg(o['sw2'])} sy {lg(o['sy2'])} syw {lg(o['syw2'])} s1 {lg(o['cert']['s1']**2)} s2 {lg((o['cert']['sv']+o['cert']['sk'])**2)} B {lg(o['B']**2)} W {lg(o['W']**2)} B/xi {o['B']/o['xi2']**.5:.2f} zb {o['zb']} | req {o['req']} z {o['z']} pf {o['A'][0]:.0f} {o['A'][1:]} total {o['total']:.0f} pk {o['pk']}"
