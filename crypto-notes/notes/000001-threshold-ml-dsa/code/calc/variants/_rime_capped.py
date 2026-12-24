"""The cost model of Rime for a fixed set under two counts: rates of combining, the loss of the proof, grids, sessions and the search over widths."""
from functools import lru_cache
from itertools import product
from math import ceil, exp, log, log2, pi, sqrt

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import erfcx, ndtr, ndtri, rel_entr
from scipy.stats import gamma

q, G2, S0, LN2 = 8380417, 261888, sqrt(49*2**26/12), log(2)
pz = lambda s: 1 - 2*ndtr(-524092/s)
# ---- the chance that 55 hints suffice: n places, a share f refined from sa to sb, the best of exp(lnj) offsets ----
_G = 512; _d = (np.arange(_G) + .5)/_G*G2; _k = np.fft.rfftfreq(2*_G, 1/(2*_G))
_H = lambda s: ndtr(-_d/np.hypot(s, S0)) + ndtr(-(2*G2 - _d)/np.hypot(s, S0))
_blur = lambda f, s: np.fft.irfft(np.fft.rfft(np.concatenate([f[::-1], f]))*np.exp(-2*pi**2*(_k*s/(2*G2))**2), 2*_G)[_G:]
@lru_cache(None)
def hints(sa, sb, f, lnj, n=1536, extra=0.0):
    pa = _H(sa); pb = _blur(_H(sb), sqrt(sa*sa - sb*sb)) if f else pa; order = np.argsort(pb - pa); w = np.ones(_G)
    for _ in range(5 if f else 1):
        j = int(np.searchsorted(np.cumsum(w[order])/_G, f)); inn = np.zeros(_G, bool); inn[order[:j]] = True
        V = np.where(inn, pb, pa); S = np.where(inn, pb + (pa - pb)[order[min(j, _G - 1)]], pa)
        if lnj <= 0: break
        tilt = lambda t: (lambda u: u/u.mean())(np.exp(-t*(S - S.min())))
        w = tilt(brentq(lambda t: (tilt(t)*np.log(tilt(t))).mean()*n - (lnj - log(4*pi*lnj)/2 + .577), 0, 60, xtol=1e-4))
    mu = n*(w*V).mean() + extra + (.6 if f else -.15 if lnj else 0); var = n*(w*(V - V*V)).mean() + n*((w*V*V).mean() - (w*V).mean()**2)*(.35 if lnj else 1) + extra
    return float(ndtr((55.5 - mu)/sqrt(var)))
# ---- a rule for choosing key widths: a broken line in logarithms through pairs that the estimator prices at 204.6 gates. It prices nothing; security/margins.md prices the printed rows ----
PAIRS = [(1.40, 7.9), (1.45, 7.43), (1.475, 7.2), (1.70, 5.13), (2.65, 2.65)]
a1_of = lambda a2: exp(np.interp(log(a2), [log(x) for x, y in PAIRS], [log(y) for x, y in PAIRS]))
widen = lambda L: 1 + .0315*(L - .6)
# ---- the loss of the step to ideal tests ----
mills = lambda x: sqrt(pi/2)*erfcx(x/sqrt(2))
def parts(nu, lm, a, zeta):
    s = nu/sqrt(1 - zeta); chi = (lm - nu*nu/2)/s; phi = np.exp(-chi*chi/2)/sqrt(2*pi); psi = 1 - chi*mills(chi)
    return phi*s*psi, np.maximum(phi*(mills(chi + a*s) - mills(chi) + a*s*psi), 0)
@lru_cache(None)
def levels(mean, sd, n, chi, om, lqa=54, admit=.987, lu=0):
    """Levels x_z of the squared shift over its mean, counts c_z for a key at the edge of the check, and the bounds p_z of Lemma 3 (n = 0: the true tail). A union over 2^lu rests asks 2^-(130 + lu) of each."""
    top, bend = (om + (257 + lqa + lu)*LN2)/chi, (om + (130 + lu)*LN2 + log(n or 1e9))/chi; x = mean*(1 + sd*np.arange(-.6, 6.3, .4)); a = 4/(4*sd)**2
    x = np.concatenate([x, np.linspace(x[-1], bend + .05, 11)[1:], [bend + .15, bend + .35, top]])      # 31 levels
    p = admit*gamma.sf(a + sqrt(a)*(x[:-1]/mean - 1)/sd, a)
    if not n: return x, p, p
    c = np.ceil(n*p + 2*np.sqrt(n*p) - .05); r = np.minimum(c/n, 1 - 1e-12); lo, hi, far = np.maximum(r, 1e-70), np.ones_like(p), LN2 + om - chi*x[:-1]
    for _ in range(32):
        m = np.sqrt(lo*hi); big = n*(rel_entr(r, m) + rel_entr(1 - r, 1 - m)) + np.maximum(0, np.log(m) - far) > (130 + lu)*LN2; lo, hi = np.where(big, lo, m), np.where(big, m, hi)
    return x, c, hi
def nats(nu, lm, Q, Qa, lv, zeta, orders=((512, 4), (512, 8), (1024, 8), (1024, 32), (2048, 8), (4096, 16)), count=True, most=1):
    """Lambda / (a ln 2) + 204 / a_0 at the best order a, split R and threshold, for Q responses and Qa = Q_a J p_ok; then a, R, Gamma_0 / a and the part of the flags.
    With up to most honest signers in a session, the second term takes its largest value over their number h."""
    x, _, p = lv; M = exp(lm); best = (1e9,); w = np.append(1, p) - np.append(p, 0)      # psi(x_0) + sum p_z (psi(x_(z+1)) - psi(x_z))
    for a, r in orders:
        ep, mg = parts(nu*np.sqrt(x), lm, a, zeta); ep = np.minimum(ep, .5)
        rel = np.minimum(np.exp(np.minimum(2*a*ep, 50))*mg, -a*np.log1p(-ep)); fl = a*a*ep*ep/(2*(M - 1))*np.exp(np.minimum(a*ep*max(1, 1/(M - 1)), 50))
        tau = np.geomspace(rel[2], rel[18], 36) if count else np.zeros(1); more = 0
        for h in range(most, 0, -1):
            F = np.expm1(np.minimum(h*r*fl, 300)); ex = np.expm1(np.minimum(h*r*np.maximum(rel[None] - tau[:, None], 0), 300)); more = np.maximum(more, (ex @ (w*(1 + F))/M**h + w @ F)/h)
        t = Q*tau/a + Qa*more/(r*a); i = int(np.argmin(t))
        best = min(best, (t[i]/LN2 + 204/(a*(1 - 1/r)), a, r, tau[i]/a, Qa*(w @ F)/(r*a*LN2)))
    return best
def passing(z, sk, s2):
    """The chance that a key passes one weighted test of its norm at z deviations and the levels, which leave room s2 for its spread."""
    u = np.linspace(-6, z, 400); return float(np.trapezoid(np.exp(-u*u/2)/sqrt(2*pi)*ndtr(((z - u)*sk + s2)/s2), u))
def all_pass(z, sk, s2, room, count, norm=True):
    """A union bound on the chance that count rests pass, if the levels leave room times s2 for the spread. With no test of norms the levels alone decide.
    The weighted norm is a sum of squares, so it takes a gamma distribution of skew 2.15 sk."""
    k = 4/(2.15*sk)**2; top = z if norm else z + 4; u = np.linspace(-6, top, 3000)
    return 1 - count*float(gamma.sf(k + top*sqrt(k), k) + np.trapezoid(sqrt(k)*gamma.pdf(k + u*sqrt(k), k)*ndtr(-((z - u)*sk + room*s2)/s2), u))
def least_m(nu, Q, qa, L, p, zeta, near, **k):
    """ln M for a loss of L bits; qa(ln M) gives the flags that the count allows."""
    if nu < 1e-4: return 0.0, (0, 0, 0, 0, 0)
    f = lambda kap: log(nats(nu, kap*nu, Q, qa(kap*nu), p, zeta, **k)[0]/L)
    lo, hi = (near - .15, near + .15) if near else (1.0, 12.0)
    if near and not f(lo) > 0 > f(hi): lo, hi = 1.0, 12.0
    if hi == 12 and f(hi) > 0: return 99.0, (0,)*5
    kap = 1.0 if lo == 1 and f(lo) < 0 else brentq(f, lo, hi, xtol=4e-3)
    return kap*nu, nats(nu, kap*nu, Q, qa(kap*nu), p, zeta, **k)
# ---- grids: n steps to a cell of 2 gamma_2 ----
NS = [n for n in range(8, 1025) if 2*G2 % n == 0]
rip = lambda v, n: 2*exp(-2*pi**2*v*(n/(2*G2))**2)
def grids(T, sa, sb, nb, eta, draws, wide=0):
    """Bytes at Commit and at Refine, mean draws of a nonce, and the share of attempts that all keep and that decode. The coarse grid counts all 1,536 places at the width sa, and wide is not read."""
    na = next(n for n in NS if 1536*rip(sa*sa/T, n) <= log(draws) and 1536*rip((sa*sa - eta*sb*sb)/T, n) <= log(16)); b1 = 192*log2(16*na); best = (0, b1, 0, 1, na, 0, 0)
    if not nb: return b1, 0, exp(1536*rip(sa*sa/T, na)), 1, na, 0, 0
    v = sb*sb*(1 - eta)*(sa*sa - sb*sb)/(sa*sa - eta*sb*sb)/T
    for n in NS:
        if n % na or n == na: continue
        keep = exp(-T*nb*rip(v, n))
        for z in (4.0, 4.2, 4.4, 4.6, 4.8, 5.0):
            nd = ceil(2*z*sqrt(sa*sa - sb*sb)*n/(2*G2)); ok = keep*(1 - 2*ndtr(-z))**nb; b2 = nb*log2(nd)/8
            if ok/(b1 + b2) > best[0]: best = (ok/(b1 + b2), b1, b2, ok, na, n, nd)
    return best[1], best[2], exp(1536*rip(sa*sa/T, na)), *best[3:]
# ---- sessions: accept bits first, then one response at most on each of ask slots, asked together or in turn ----
def live(p, k, ask):
    """The law of the number of slots that hold an accepted attempt, where attempt j of k lies in slot j mod ask."""
    pm = np.ones(1)
    for slot in range(ask): a = 1 - (1 - p)**len(range(slot, k, ask)); pm = np.convolve(pm, (1 - a, a))
    return pm
def session(p, c, k, ask, att, resp, fixed, turn):
    """Bytes, rounds after the message, attempts, responses, k, ask and sessions, per signature.
    Rounds hold with spare sessions ready for the repeats, so the steps that open a session add none. Spare sessions that stay unused are not priced."""
    j = np.arange(ask + 1); pm = live(p, k, ask); s = 1/(1 - float(pm @ (1 - c)**j)); sent = float(pm @ ((1 - (1 - c)**j)/c if turn else j))
    return s*(fixed + att*k + k/4 + resp*sent), s*(2 + sent if turn else 3 - pm[0]), s*k, s*sent, k, ask, s
def schedule(p, c, most, att, resp, fixed, lim, turn):
    ks = sorted({max(1, round(x/p)) for x in np.arange(.05, 3.5, .05)})
    return min(x for x in (session(p, c, k, a, att, resp, fixed, turn) for k in ks for a in (1, 2, 4) if a <= min(k, most)) if x[1] <= lim)
SAMPLES = lambda T, lq: 10**(9 if T > 14 or lq > 29 else 8 if T > 10 or lq > 24 else 7)
DEF = dict(staged=True, lnj=log(65536), pool=4.0, draws=8, zeta=2**-8, partial=True, stock=False, level=True, L=None, lim=8.05, resp=3040, m=1.0, div=1, shares=0, n=None,
           filt=.969, omega=True, centred=False, coset=0, more=0, shaped=1.0, count=True, attempts=None, flips=None, bits=None, pairs=None, top=4, only=None, turns=(1,), any=None)
def price(T, lq, **kw):
    """The best row. lq: log2 of the cap on signatures, or, with attempts = True, of the attempts that the proof covers."""
    o = dict(DEF, **kw); m = o["m"]; cand = []; pub = []; Q0 = 2.0**lq*o["div"]*(1.05 if not o["attempts"] else 1e-3)
    if o["flips"]: shapes = [(h, h, 0) for h in range(18000, 27001, 500)]
    elif o["staged"]: shapes = [(sa, sb, nb) for sa in range(30000, 54001, 2000) for sb in range(12000, 24001, 1000) for nb in (132, 168, 204, 240, 276, 312)]
    else: shapes = [(h, h, 0) for h in range(16000, 30001, 500)]
    pairs = [(sqrt(20/3),)*2] if o["stock"] else o["pairs"] or [(a1_of(x), x) for x in (1.40, 1.45, 1.475, 1.55, 1.62, 1.70, 1.8, 1.9, 2.0, 2.15, 2.3, 2.5, 2.65)]
    for sa, sb, nb in ([o["only"][:3]] if o["only"] else shapes):
        for sr in ((60000, 70000) if o["centred"] or o["coset"] else (0,)):
            if o["flips"]: ph = o["flips"](sa)
            elif o["coset"]: ph = hints(sa, sb, nb/(1536 - o["coset"]), o["lnj"], 1536 - o["coset"], round(2*o["coset"]*ndtr(-G2/sqrt(8500**2 + sr*sr + S0*S0)) + .06*o["more"], 2))
            elif sr: ph = hints(1.04*sa, 1.04*sb, nb/1335, min(o["lnj"], log(4096)), 1335, round(402*ndtr(-G2/sqrt(30000**2 + sr*sr + S0*S0)), 2))
            else: ph = hints(sa, sb, nb/1536, o["lnj"])
            if o["more"]: ph += .2*ph*(1 - ph)      # a pick among the best 3 of 4 by predicted hints: 0.60 becomes 0.65, and 0.84 becomes 0.87
            if ph < .4: continue
            for eta in ((.25,) if o["partial"] and not o["stock"] and lq <= 26 and not o["attempts"] else (0,)):
                for bits in (o["bits"] or (0,)):
                    if bits: rd = T*(q/2**bits)**2/12; b1, b2, dr, ok, g = 192*bits, 0, 1, 1, (bits,); va = vb = sa*sa - rd
                    else: b1, b2, dr, ok, *g = grids(T, sa, sb, nb, eta, o["draws"]); va, vb = sa*sa, sb*sb
                    wide = o["coset"] or (201 if sr else 0); b1 -= o["coset"]*(b1/192 - 4)/8; R = ((1536 - nb - wide)/va + nb/vb + (wide/sr**2 if sr else 0))/1536; extra = nb*(1/vb - 1/va)/1536/R
                    pub.append((R*(1 + (1.7*extra/sqrt(nb) if nb else 0)), -ph*ok/(b1 + b2), sa, sb, nb, sr, eta, b1, b2, dr, ok, g, R, extra, vb, ph))
    top = 0
    for _, val, sa, sb, nb, sr, eta, b1, b2, dr, ok, g, R, extra, vb, ph in sorted(pub):      # only forms that no wider form beats
        if -val > top:
            top = -val
            for s1 in (o["only"][3:] if o["only"] else range(112000, 150001, 3000)):
                cen = sr and not o["coset"]; u1 = 256*(4 + 1/.97**2)/s1**2 if cen else 1280/s1**2
                c = ph*(pz(s1)**1024*pz(np.hypot(.97*s1, 34000))**256 if cen else pz(s1)**830*pz(np.hypot(s1, 20000))**450 if sr else pz(s1)**1280) - .005
                if c < .35: continue
                cand.append((sa, sb, nb, sr, eta, b1, b2, dr, ok, g, R, extra, s1, c, u1, vb))
    def shift(x, k, Q, pair, ns=4):
        sa, sb, nb, sr, eta, b1, b2, dr, ok, g, R, extra, s1, c, u1, vb = x; a1, a2 = pair[0]*k, pair[1]*k; r1 = r2 = 0
        f1 = f2 = 1
        if eta:      # the share r of the count that flooding would serve, with the slots of 16 open sessions at the peak 490
            d = o["div"] if o["any"] else 1; Q1 = Q/d      # each of d parties keeps room for its own spread and slots
            r1, r2 = 1280/(u1*T*49*a1*a1*d*(Q1*(1 + 5/sqrt(Q1)) + 160*ns/eta)), 1/(R*T*49*a2*a2*d*(Q1*(1 + 18/sqrt(Q1)) + 160*ns/eta/(R*vb)))
            f1, f2 = ((1 - min(r, .99))**2/(1 - min(r, .99)**2/r) for r in (r1, r2))
        e1, e2 = u1*a1*a1*f1, 1536*R*a2*a2*f2; e = e1 + e2
        if min(r1, r2) > 1.02: return 0, 0, 0, r1, r2, 0
        w1, w2 = e1/e, e2/e; sd = sqrt(.976*(w1*w1/5 + w2*w2/6)/128 + ((w2*extra)**2*2*(1 - nb/1536)/nb if nb else 0))
        return sqrt((49 - o["more"])*T*m*e), sd, sqrt((o["any"]["kurt"] if o["any"] else .77 if o["stock"] else 2)*(w1*w1/1280 + w2*w2/1536)), r1, r2, round(min(100, 60/max(w1, w2)**(0 if o["stock"] else 1)))
    k0 = sqrt(2*LN2*lq) - (1.0 if not o["attempts"] else 2.6); kw0 = widen(1.8) if o["level"] and not o["stock"] else 1; pre = []
    for x in cand:
        nu, sd, sk, r1, r2, chi, pr = min(shift(x, kw0, Q0/x[13], p) + (p,) for p in pairs)
        pre.append((log(1.3*(x[5] + x[6])*exp(T*(k0 - log(x[13])/k0)*nu*(1 + 1.8*sd + .5*sk))/x[8]/x[13] + o["resp"]/x[13]), x, pr))
    pre.sort(key=lambda y: y[0]); best = None; near = 0
    fixed = 224; zs = [-ndtri(.1/o["shares"])] if o["shares"] else (1.3, 1.9) if o["stock"] else (1.0, 1.6); y = o["any"]; room, lu, most = 1, 0, 1
    if y: fixed += 32*(T - 1); zs = [round(u + .01*(u*u - 1), 2) for f in (.15, .04) for u in [-ndtri(f/(y["N"]*y["sets"]))]]; room, lu, most = 1.5, ceil(log2(o["div"]*y["sets"])), min(T, o["div"])
    for _, x, pr0 in pre[:o["top"]]:
        sa, sb, nb, sr, eta, b1, b2, dr, ok, g, R, extra, s1, c, u1, vb = x
        for L, turn, z, ns in product([o["L"]] if o["L"] else (1.0, 1.5, 2.0, 2.5), o["turns"], zs, (2, 4) if eta and lq < 22 else (4,)):
            A, rel, lev = (exp(.08*T**1.5*(1.5 if o["stock"] else 1.25)) if o["attempts"] else 30.0), 1/c, o["level"] and not o["stock"]; last = A
            zeta = max(1183**2*T/vb, 6692**2*T/s1**2) if o["zeta"] == "Rime" else o["zeta"]
            for it in range(9 if o["attempts"] else 3):      # for a count of attempts, until Q_a settles
                Q = (2.0**lq/A if o["attempts"] else 2.0**lq)*o["div"]*rel*(1 if o["attempts"] else 1.02); k = widen(.02) if lev else 1
                nu, sd, sk, r1, r2, chi, pr = min(shift(x, k, Q, p, ns) + (p,) for p in pairs); lm, info, n, Lt, pp, om, lv = 0.0, (0,)*5, 0, .02, 1, 0, ([0],)
                if nu:      # no flooding at this count
                    k = widen(L) if lev else 1; nu, sd, sk, r1, r2, chi, pr = min(shift(x, k, Q, p, ns) + (p,) for p in pairs)
                    n, Lt, pp = o["n"] if o["n"] is not None else min(10**9, SAMPLES(T, lq)*(10 if o["stock"] else 1)), L, all_pass(z, sk, .28*sd, room, y["N"]*y["sets"], not o["stock"]) if y else 1 if o["shares"] else passing(z, sk, .28*sd); left = L + log2(pp) - .0125
                    base = lambda l: exp(T*l*o["shaped"])/(ok*o["filt"]*c); over = 1.3 if it == 0 else last/base(lm0); om = 73.5 if o["stock"] else round(chi*(1.13 + z*sk), 1)
                    if o["omega"]: chi, om = omega(o["stock"], T, x, [a/sqrt(1 - min(r, .99)**2/r) if r else a for a, r in zip(pr, (r1, r2))], (min(r1, .99), min(r2, .99)), z*sk)
                    lv = levels(round(1 + z*sk + room*.28*sd, 3), round(sd, 4), n, chi, om, ceil(log2(Q/rel*A*o["pool"])) if o["omega"] else 54, lu=lu)
                    lm, info = least_m(nu, Q, lambda l: Q/rel*over*base(l)*o["pool"], left, lv, zeta, near, count=o["count"], most=most) if left > .1 else (99, 0)
                    if T*lm > 18: break
                    near = lm/nu
                lm0 = lm; s = schedule(ok*o["filt"]*exp(-T*lm*o["shaped"]), c, ns, b1 + b2, o["resp"], fixed, o["lim"], turn); used, last, rel = A, s[2], s[3]; A = sqrt(A*last) if o["attempts"] else last
            else:
                if best is None or s[0] < best["kB"]*1e3:
                    ups = (min(r1, .99), min(r2, .99)); post = (pr[0]*k, pr[1]*k)
                    best = dict(kB=s[0]/1e3, rounds=s[1], attempts=s[2], mean=exp(T*lm*o["shaped"])/(ok*o["filt"]*c), K=s[4], ask=s[5], rel=s[3], down=s[6]*((b1 + b2 + 2.1)*s[4] + T*224 + 200 + fixed - 224)/1e3, lu=lu, sessions=s[6],
                                lnM=lm*o["shaped"], nu=nu, L=Lt, ppass=pp, n=n, a=info[1], R=info[2], g0=info[3], flags=info[4], sd=sd, s1=s1, sa=sa, sb=sb, nb=nb, sr=sr, eff=R**-.5, c=c, keep=ok, bytes=b1 + b2,
                                grid=tuple(g), draws=dr, held=exp(-1536*rip((sa*sa - eta*sb*sb)/T, g[0])) if nb else 1, post=post, ups=ups, prior=tuple(a/sqrt(1 - u*u/r) if r else a for a, u, r in zip(post, ups, (r1, r2))), chi=chi, om=om, xz=lv[0][-1], Q=Q, Qa=2.0**lq*last/used if o["attempts"] else Q/rel*last, lv=lv, z=z, room=z*sk)
    return best
# ---- the filter on Omega: chi and the bound that 98.7% of 1,000 pairs (I, c) pass, in units of the mean squared shift ----
COS = np.cos(pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256); SIN = np.sin(pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256)
@njit
def one_omega(p, I, w1, wa, wb, chi, th, COS):
    """Omega for the spectrum p of a challenge and the set I, with no room for the norm; 10^9 if a filter or a factor fails."""
    m = I.shape[1]; mu1, mu2, s, k, L = 49*w1, 49*(m*wb + (256 - m)*wa)/256, 0.0, np.zeros(256), np.empty((m, m))
    if p.max() > 490 or ((p - 49)**2).mean() > 4096: return 1e9
    for t in range(128):
        y1, y0 = 1 - 2*chi*(p[t]*w1 - th*mu1), 1 - 2*chi*(p[t]*wa - th*mu2)
        if y1 <= 0 or y0 <= 0: return 1e9
        s += 2*(5*log(y1) + 6*log(y0)); k += p[t]/y0/128*COS[t]
    for row in range(6):
        for i in range(m):
            for j in range(i + 1):
                v = (1.0 if i == j else 0.0) - 2*chi*(wb - wa)*k[abs(I[row, i] - I[row, j])]
                for l in range(j): v -= L[i, l]*L[j, l]
                if i > j: L[i, j] = v/L[j, j]
                elif v <= 0: return 1e9
                else: L[i, i] = sqrt(v); s += log(v)
    return th*chi - s/2
@njit
def all_omega(P, I, w1, wa, wb, chi, th, COS): return np.array([one_omega(P[i], I[i], w1, wa, wb, chi, th, COS) for i in range(len(P))])
@lru_cache(None)
def _pairs(m, count=1000):
    rng = np.random.default_rng(m); c = np.zeros((count, 256)); np.put_along_axis(c, np.argsort(rng.random((count, 256)), axis=1)[:, :49], rng.choice([-1., 1.], (count, 49)), axis=1)
    return (c @ COS.T)**2 + (c @ SIN.T)**2, np.ascontiguousarray(np.argsort(rng.random((count, 6, 256)), axis=2)[:, :, :m])
@lru_cache(None)
def _omega(share, ratio, m, th):
    wa = (1 - share)/(294*(m*ratio + 256 - m)); p, I = _pairs(m); chis = range(60, 131, 10) if th else range(50, 101, 10)
    return [(chi, np.sort(all_omega(p, I, share/62720, wa, wa*ratio, chi, th, COS))[986]) for chi in chis]
def omega(stock, T, x, a, u, room):
    w1, wa, wb, m = (a[0]*(1 - u[0])/x[12])**2, (a[1]*(1 - u[1])/x[0])**2, (a[1]*(1 - u[1])/x[1])**2, x[2]//6; share = 1280*w1/(1280*w1 + 6*(m*wb + (256 - m)*wa))
    return min(((chi, round(om + chi*room*(not stock) + .2, 1)) for chi, om in _omega(round(share*50)/50, round(wb/wa, 3), m, float(not stock))), key=lambda y: (y[1] + 90)/y[0])
