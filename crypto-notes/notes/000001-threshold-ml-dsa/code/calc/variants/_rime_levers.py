"""The model of _rime_capped.py with further levers: a third stage, places fixed by a basis, fixed coefficients of the challenge, a pick among challenges and the allowance of the ledger."""
from functools import lru_cache
from itertools import product
from math import ceil, exp, lgamma, log, log2, pi, sqrt

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri

import _rime_capped as RC
from _rime_capped import G2, LN2, NS, S0, SAMPLES, _G, _H, _blur, a1_of, all_pass, least_m, levels, passing, pz, rip, schedule, widen

WIDER = 1.04      # as in _centred.py: the five other rows beside a centred row count as 4% wider
BIAS3 = .9      # hints that whole rows, ties and rounded positions add in three stages (0.6 in two)
CORE = {}
def core3(*k):
    if k not in CORE: CORE[k] = solve3(*k)
    return CORE[k]
def solve3(sa, sb, sc, f, f2, lnj, n):
    """Mean and variance of the hints in three stages: a share f is refined from sa to sb, and a share f2, read from the refined sum, on to sc."""
    pa, p0, pc = _H(sa), _H(sb), _blur(_H(sc), sqrt(sb*sb - sc*sc)); gain = p0 - pc; o2 = np.argsort(-gain); w = np.ones(_G); inn = pa > np.quantile(pa, 1 - f); s = sqrt(sa*sa - sb*sb)
    for _ in range(6):
        moved = np.maximum(_blur(w*inn, s), 0); j2 = int(np.searchsorted(np.cumsum(moved[o2])/_G, f2)); in2 = np.zeros(_G, bool); in2[o2[:j2]] = True; lam = max(gain[o2[min(j2, _G - 1)]], 0)
        pb, sb_ = _blur(np.where(in2, pc, p0), s), _blur(np.where(in2, pc + lam, p0), s); order = np.argsort(sb_ - pa)
        j = int(np.searchsorted(np.cumsum(w[order])/_G, f)); inn = np.zeros(_G, bool); inn[order[:j]] = True
        V = np.where(inn, pb, pa); S = np.where(inn, sb_ + (pa - sb_)[order[min(j, _G - 1)]], pa)
        tilt = lambda t: (lambda u: u/u.mean())(np.exp(-t*(S - S.min())))
        w = tilt(brentq(lambda t: (tilt(t)*np.log(tilt(t))).mean()*n - (lnj - log(4*pi*lnj)/2 + .577), 0, 80, xtol=1e-4))
    return n*(w*V).mean(), n*(w*(V - V*V)).mean() + .35*n*((w*V*V).mean() - (w*V).mean()**2)
def hints(sa, sb, sc, nb, nc, lnj, n=1536, extra=0.0):
    if not nc: return RC.hints(sa, sb, nb/n, lnj, n, extra) if n < 1536 or extra else RC.hints(sa, sb, nb/n, lnj)
    mu, var = core3(sa, sb, sc, nb/n, nc/n, lnj, n); return float(ndtr((55.5 - mu - BIAS3 - extra)/sqrt(var + extra)))
# ---- a pick among the best k of G by predicted hints: the mean order statistic, in deviations, and the share RHO of the deviation of the count that a prediction reads ----
PICKS, RHO = [(1, 1, 0), (7, 8, .203), (4, 5, .291), (3, 4, .343), (7, 10, .457), (5, 8, .550), (1, 2, .564), (4, 8, .725)], .36
picked = lambda ph, e: float(ndtr((ndtri(ph) + RHO*e)/sqrt(1 - .4*RHO**2))) if e else ph
allowed = lambda lm: max((x for x in PICKS if x[0] == x[1] or exp(lm) >= x[1]/x[0] and x[0]*(exp(lm) - 1) - 1 > .04), key=lambda x: x[2])
flip = lambda lm, p: log2(1 + 1/(exp(lm) - 1 if p[0] == p[1] else min(exp(lm) - 1, p[0]*(exp(lm) - 1) - 1))) if lm else 0
FIX = {0: (0, .05, 1), 1: (0, 0, 10.4), 2: (.05, .05, 111), 3: (.05, .05, 1200)}      # extra hints alone and with a pick, net of the terms that c t0 loses (rime_levers_rates.py); mean hashes for one fit candidate
# ---- grids ----
def step(T, n0, hi, lo, top, eta, count, paid):
    """The finer grid for a refinement of count places from hi to lo, where the simulator lowers both variances by eta top^2: (bytes, share kept and decoded, steps, modulus)."""
    v = (lo*lo - eta*top*top)*(hi*hi - lo*lo)/(hi*hi - eta*top*top)/T; best = (0,)
    for n in NS:
        if n % n0 or n == n0: continue
        keep = exp(-T*count*rip(v, n))
        for z in (4.0, 4.2, 4.4, 4.6, 4.8, 5.0):
            nd = ceil(2*z*sqrt(hi*hi - lo*lo)*n/(2*G2)); ok = keep*(1 - 2*ndtr(-z))**count; b = count*log2(nd)/8
            if ok/(paid + b) > best[0]: best = (ok/(paid + b), b, ok, n, nd)
    return best[1:]
row_grid = lambda T, sr, eta, top: next(x for x in NS if 256*rip((sr*sr - eta*top*top)/T, x) <= .25)
def grids(T, sa, sb, sc, nb, nc, eta, draws, wide, kd, kh, ahead, sr=0, floor=16):
    """Bytes of an attempt, draws of a nonce, the chance to keep at the lowered variances, the share that all keep, and the grids. The basis multiplies draws by kd, and by kh in the simulator."""
    n, top, row = 1536 - wide, sc if nc else sb, wide/2
    if wide == 256:      # a centred row: its positions open on a grid of their own, which takes a small share of the draws
        n0 = row_grid(T, sr, eta, top); row, kd, kh = 32*log2(16*n0), exp(256*rip(sr*sr/T, n0)), exp(256*rip((sr*sr - eta*top*top)/T, n0)); draws /= kd
    fit = [x for x in NS if n*rip(sa*sa/T, x) <= log(draws) and n*rip((sa*sa - eta*top*top)/T, x) <= log(floor/kh)]; best = (0,)
    for na in fit[:3 if nc else 1]:
        b1 = n*log2(16*na)/8 + row; dr, held = kd*exp(n*rip(sa*sa/T, na)), exp(-n*rip((sa*sa - eta*top*top)/T, na))/kh
        if not nc: b2, ok, n2, nd = step(T, na, sa, sb, top, eta, nb, b1); out = (b1 + b2, dr, held, ok, (na, n2, nd))
        else:
            out = (1e9, 0, 0, 0, 0)
            for n2 in [x for x in NS if x % na == 0 and na < x <= 6*na]:
                b2, ok2, _, nd = one(T, n2, sa, sb, top, eta, nb, b1)
                if ahead: b2 *= n/nb
                s3 = step(T, n2, sb, sc, top, eta, nc, b1 + b2)
                if s3 and ok2*s3[1]/(b1 + b2 + s3[0]) > out[3]/out[0]: out = (b1 + b2 + s3[0], dr, held, ok2*s3[1], (na, n2, nd, s3[2], s3[3]))
        if out[3]/out[0] > best[0]: best = (out[3]/out[0],) + out
    return best[1:]
def one(T, n, hi, lo, top, eta, count, paid):
    v = (lo*lo - eta*top*top)*(hi*hi - lo*lo)/(hi*hi - eta*top*top)/T; keep = exp(-T*count*rip(v, n))
    return max(((count*log2(nd)/8, keep*(1 - 2*ndtr(-z))**count, n, nd) for z in (4.0, 4.2, 4.4, 4.6, 4.8, 5.0) for nd in [ceil(2*z*sqrt(hi*hi - lo*lo)*n/(2*G2))]), key=lambda x: x[1]/(paid + x[0]))
# ---- Omega with several widths. Places of the basis come first in their row, with negative pivots ----
@njit
def one_omega(p, I, dl, cnt, neg, w1, wa, w0, mu2, chi, th, COS):
    s, k, L, D = 0.0, np.zeros(256), np.empty((I.shape[1], I.shape[1])), np.empty(I.shape[1]); mu1 = 49*w1
    if p.max() > 490 or ((p - 49)**2).mean() > 4096: return 1e9
    for t in range(128):
        y1, y0 = 1 - 2*chi*(p[t]*w1 - th*mu1), 1 - 2*chi*(p[t]*wa - th*mu2)
        if y1 <= 0 or y0 <= 0: return 1e9
        s += 2*(5*log(y1) + 5*log(y0) + log(1 - 2*chi*(p[t]*w0 - th*mu2))); k += p[t]/y0/128*COS[t]
    for row in range(6):
        for i in range(cnt[row]):
            for j in range(i + 1):
                v = -2*chi*sqrt(abs(dl[row, i]*dl[row, j]))*k[abs(I[row, i] - I[row, j])]
                if i == j: v += -1.0 if i < neg[row] else 1.0
                for l in range(j): v -= L[i, l]*L[j, l]*D[l]
                if i > j: L[i, j] = v/D[j]
                elif i >= neg[row] and v <= 0: return 1e9
                else: D[i] = v; s += log(abs(v))
    return th*chi - s/2
@njit
def all_omega(P, I, dl, cnt, neg, w1, wa, w0, mu2, chi, th, COS): return np.array([one_omega(P[i], I[i], dl, cnt, neg, w1, wa, w0, mu2, chi, th, COS) for i in range(len(P))])
def layout(nb, nc, wide):
    """Places refined once or twice in each row. The row of the basis takes its share of both."""
    free = np.array([256 - wide] + [256]*5); m, m2 = (np.round(x*free/free.sum()).astype(int) for x in (nb, nc)); return free, m, m2
@lru_cache(None)
def _omega(share, rb, rc, rw, nb, nc, wide, th, count=400):
    free, m, m2 = layout(nb, nc, wide); whole = wide == 256; size = max(m.max(), (wide + m[0])*(not whole)); rng = np.random.default_rng(nb + wide); p = RC._pairs(40)[0][:count]
    tot = (free - m).sum() + (m - m2).sum()*rb + m2.sum()*rc + wide*rw; wa = (1 - share)/(49*tot); dl = np.zeros((6, size)); I = np.zeros((count, 6, size), np.int64); neg = np.array([wide*(not whole), 0, 0, 0, 0, 0])
    for r in range(6):
        a = neg[r]; dl[r, :a] = wa*(rw - 1); dl[r, a:a + m2[r]] = wa*(rc - 1); dl[r, a + m2[r]:a + m[r]] = wa*(rb - 1); I[:, r, :a] = np.arange(a)
        I[:, r, a:a + m[r]] = a + np.argsort(rng.random((count, free[r])), axis=1)[:, :m[r]]
    return [(chi, np.sort(all_omega(p, I, dl, neg + m, neg, share/62720, wa, wa*min(rw, 1) if whole else wa, (1 - share)/1536, chi, th, RC.COS))[int(.987*count) - 1]) for chi in (range(70, 131, 10) if th else range(50, 91, 10))]
def omega(stock, x, a, u, room):
    if not x["nc"] and not x["wide"]: return RC.omega(stock, 0, (x["sa"], x["sb"], x["nb"]) + (0,)*9 + (x["s1"],), a, u, room)
    e1, e2 = 1280*(a[0]*(1 - u[0])/x["s1"])**2, 1536*(a[1]*(1 - u[1]))**2; r = lambda k: round((x["sa"]/x[k])**2, 2) if x[k] else 1
    nc, R = (x["nb"], x["RI"]) if x.get("RI") else (x["nc"], x["R0"])      # a check on the worst set admits at I' = I
    chi, om = min(((chi, round(om + chi*room*(not stock) + .2, 1)) for chi, om in _omega(round(e1/(e1 + e2*R)*25)/25, r("sb"), r("sc"), r("sr"), x["nb"], nc, x["wide"], float(not stock))), key=lambda y: (y[1] + 90)/y[0])
    return (round(chi*(e1 + e2*x["R"])/(e1 + e2*R), 1) if x.get("RI") else chi), om      # chi in units of the mean that the levels read
def spread(sa, sb, sc, sr, nb, nc, wide, worst):
    """The mean weight R of a place, the sum of squared shares of the rows, and the variance that the sets add, over the squared mean."""
    free, m, m2 = layout(nb, nc, wide); n = np.array([free - m, m - m2, m2, [wide, 0, 0, 0, 0, 0]], float); d = np.array([1/sa**2, 1/sb**2, 1/sc**2 if nc else 0, 1/sr**2 if wide else 0])[:, None]
    if not nc and not wide: n = np.array([[256 - nb/6]*6, [nb/6]*6, [0]*6, [0]*6])
    row = (n*d).sum(0); tot = row.sum(); R = tot/1536
    if not worst: return R, R, ((row/tot)**2).sum(), 2*(n*(d - row/256)**2).sum()/tot**2
    # The worst set takes the places of largest shift in the first set: a place with the normal value g counts as d_B g^2 + k (g^2 - z^2)^+.
    f = nc/nb; z = -ndtri(f/2); p = 2*z*exp(-z*z/2)/sqrt(2*pi); k = d[2, 0] - d[1, 0]; e2, e4 = f + p, 3*f + (z*z + 3)*p; over = e4 - 2*z*z*e2 + z**4*f - (e2 - z*z*f)**2
    row = row + k*m*p; tot = row.sum(); var = 2*(n[0]*d[0]**2 + m*d[1]**2 + n[3]*d[3]**2) + m*(4*d[1]*k*e2 + k*k*over) - 2*row**2/256
    return tot/1536, R, ((row/tot)**2).sum(), var.sum()/tot**2
def heaviest(sa, sb, sc, sr, nb, nc, wide):
    """The mean weight of a place in the heaviest row."""
    free, m, m2 = layout(nb, nc, wide); return (((free - m)/sa**2 + (m - m2)/sb**2 + (m2/sc**2 if nc else 0) + (256 - free)/sr**2)/256).max()
TWO = [(sa, sb, 0, nb, 0) for sa in range(30000, 54001, 2000) for sb in range(12000, 24001, 1000) for nb in (132, 168, 204, 240, 276, 312)]
THREE = [(sa, sb, sc, nb, nc) for sa in range(36000, 54001, 3000) for sb in range(20000, 32001, 2000) for sc in range(10500, 19501, 1500) for nb in (228, 264, 300, 336, 372, 444) for nc in (60, 78, 96, 120, 144) if sa > 1.4*sb and sb > 1.3*sc]
NEAR = [(sa, sb, round(sb*r/250)*250, nb, nc) for sa in range(36000, 45001, 3000) for sb in range(18000, 24001, 2000) for r in (.75, .82, .9) for nb in (168, 204, 240) for nc in (24, 42, 60) if sa > 1.4*sb]      # a light third stage, which a check on the worst set favours
BASIS = {0: dict(kd=1, kh=1, rest=0, cols=0, off=0), 106: dict(kd=1.4, kh=2.2, rest=8500, cols=450, off=20000), 180: dict(kd=2.9, kh=6, rest=8500, cols=0, off=0, draws=5.5, floor=256, widths=(85000,)),
         256: dict(kd=1, kh=1, rest=57000, cols=256, off=41400)}      # 106: after LLL; 180: block size 36, where the simulator may keep 2^-8; 256: a centred row by a public file, on the measured pass of _centred.py
DEF = dict(lnj=log(65536), pool=4.0, draws=8, zeta=2**-8, stock=False, L=None, lim=8.05, resp=3040, m=1.0, div=1, n=None, filt=.969, attempts=None, top=4, only=None, turns=(1,), any=None,
           losses=(1.0, 1.5, 2.0, 2.5), third=False, C=1.0, wider=1.0, worst=False, heavy=False, ahead=False, wide=0, fix=0, pick=False, allow=(5, 18), widths=(60000, 70000))
def fits(sa, sb, sc, sr, nb, nc, wide, lnj, more=0, key=0):
    """The chance that the hints fit. key: a further deviation on all places."""
    B = BASIS[wide]; k = WIDER if wide == 256 else 1; w = [round(k*np.hypot(x, key)) if x else 0 for x in (sa, sb, sc)]
    spent = 2*wide*ndtr(-G2/sqrt(B["rest"]**2 + sr*sr + key*key + S0*S0*(wide < 256))) if wide else 0
    return hints(*w, nb, nc, lnj, 1536 - wide, round(spent + more, 2))
@lru_cache(None)
def shapes(T, eta, third, wide, fix, pick, worst, ahead, lnj, draws, widths, only):
    """The forms that no wider form beats in the rate of hints over bytes."""
    pub, B = [], BASIS[wide]
    for sa, sb, sc, nb, nc in ([only] if only else THREE + NEAR*worst if third else TWO):
        if wide == 256: nb, nc = 5*round(nb/5), 5*round(nc/5)      # whole numbers of places in five rows
        for sr in ((55000, 60000, 65000) if wide == 256 else B.get("widths", widths) if wide else (0,)):
            ph = fits(sa, sb, sc, sr, nb, nc, wide, lnj, FIX[fix][pick])
            if ph < (.35 if pick else .4): continue
            g = grids(T, sa, sb, sc, nb, nc, eta, B.get("draws", draws), wide, B["kd"], B["kh"] if eta else B["kd"], ahead, sr, B.get("floor", 16))
            if not g: continue
            b, dr, held, ok, gr = g; R, R0, rows, sv = spread(sa, sb, sc, sr, nb, nc, wide, worst); plain = not nc and not wide
            pub.append((R*(1 + (1.7*nb*(1/sb**2 - 1/sa**2)/1536/R/sqrt(nb) if plain else 1.3*sqrt(sv))), -ph*ok/b, dict(sa=sa, sb=sb, sc=sc, sr=sr, nb=nb, nc=nc, wide=wide, eta=eta, b=b, draws=dr, held=held, ok=ok, grid=gr, R=R, R0=R0, RI=worst and spread(sa, sb, sc, sr, nb, nb, wide, False)[0], top=heaviest(sa, sb, sc, sr, nb, nc, wide) if wide else R0, rows=rows, sv=sv, ph=ph, vn=(sc or sb)**2)))
    top, out = 0, []
    for _, val, x in sorted(pub, key=lambda y: y[:2]):
        if -val > top: top = -val; out.append(x)
    return out
def price(T, lq, **kw):
    """The best row. lq: log2 of the cap on signatures, or, with attempts = True, of the attempts that the proof covers."""
    o = dict(DEF, **kw); m = o["m"]; cand = []; Q0 = 2.0**lq*o["div"]*(1.05 if not o["attempts"] else 1e-3); B = BASIS[o["wide"]]; tau = 49 - o["fix"]; y = o["any"]
    pairs = [(sqrt(20/3),)*2] if o["stock"] else [(a1_of(x), x) for x in (1.40, 1.45, 1.475, 1.55, 1.62, 1.70, 1.8, 1.9, 2.0, 2.15, 2.3, 2.5, 2.65)]
    eta = .25 if not o["stock"] and lq <= 26 and not o["attempts"] else 0
    for x in shapes(T, eta, o["third"], o["wide"], o["fix"], o["pick"], o["worst"], o["ahead"], o["lnj"], o["draws"], o["widths"], o["only"] and o["only"][:5]):
        for s1 in (o["only"][5:] if o["only"] else range(112000, 150001, 3000)):
            z = pz(s1)**(1280 - B["cols"])*pz(np.hypot(s1, B["off"]))**B["cols"]
            if picked(x["ph"], .3*o["pick"])*z - .005 >= .35: cand.append(dict(x, s1=s1, pz=z, u1=1280/s1**2))
    rate = lambda x, p: picked(x["ph"], p[2])*x["pz"] - .005
    def shift(x, k, Q, pair, ns=4):
        a1, a2 = pair[0]*k, pair[1]*k; r1 = r2 = 0; f1 = f2 = 1; R, u1 = x["R0"], x["u1"]
        if eta:
            d = o["div"] if y else 1; Q1 = Q/d
            top = x["top"] if o["heavy"] else R*1536/(1536 - x["wide"])      # the ledger needs the heaviest row (heavy); the stored rows also count the wide places, which leaves room to spare
            r1, r2 = 1280/(u1*T*49*a1*a1*d*(Q1*tau/49*(1 + o["allow"][0]/sqrt(Q1)) + 160*ns/eta)), 1/(top*T*49*a2*a2*d*(Q1*tau/49*(1 + o["allow"][1]/sqrt(Q1)) + 160*ns/eta/(top*x["vn"])))
            f1, f2 = ((1 - min(r, .99))**2/(1 - min(r, .99)**2/r) for r in (r1, r2))
        e1, e2 = u1*a1*a1*f1, 1536*x["R"]*a2*a2*f2; e = e1 + e2
        if min(r1, r2) > 1.02: return 0, 0, 0, r1, r2
        w1, w2 = e1/e, e2/e
        return sqrt(tau*T*m*e), sqrt(.976*(w1*w1/5 + w2*w2*x["rows"])/128 + w2*w2*x["sv"]), sqrt((y["kurt"] if y else .77 if o["stock"] else 2)*(w1*w1/1280 + w2*w2*x["rows"]/256)), r1, r2
    k0 = sqrt(2*LN2*(lq + log2(o["C"])/3)) - (1.0 if not o["attempts"] else 2.6); kw0 = widen(1.8) if not o["stock"] else 1; pre = []
    for x in cand:
        c = rate(x, PICKS[0]); nu, sd, sk, r1, r2, pr = min(shift(x, kw0, Q0/c, p) + (p,) for p in pairs); lm = (k0 - log(c)/k0)*nu*(1 + 1.8*sd + .5*sk)
        if o["pick"]: c = rate(x, allowed(lm))
        pre.append((log(1.3*x["b"]*exp(T*lm)/x["ok"]/c + o["resp"]/c), x))
    pre.sort(key=lambda v: v[0]); best = None; near = 0
    fixed = 224; zs = (1.3, 1.9) if o["stock"] else (1.0, 1.6); room, lu, most = 1, 0, 1
    if y: fixed += 32*(T - 1); zs = [round(u + .01*(u*u - 1), 2) for f in (.15, .04) for u in [-ndtri(f/(y["N"]*y["sets"]))]]; room, lu, most = 1.5, ceil(log2(o["div"]*y["sets"])), min(T, o["div"])
    for _, x in pre[:o["top"]]:
        ok = x["ok"]
        for L, turn, z, ns in product([o["L"]] if o["L"] else o["losses"], o["turns"], zs, (2, 4) if eta and lq < 22 else (4,)):
            pk, tried = PICKS[0], []
            while True:
                c, pool = rate(x, pk), o["pool"]*o["C"]*pk[1]/pk[0]; fail = False
                A, rel, lev = (exp(.08*T**1.5*(1.5 if o["stock"] else 1.25)) if o["attempts"] else 30.0), 1/c, not o["stock"]; last = A
                for it in range(9 if o["attempts"] else 3):
                    Q = (2.0**lq/A if o["attempts"] else 2.0**lq)*o["div"]*rel*(1 if o["attempts"] else 1.02); k = widen(.02) if lev else 1
                    nu, sd, sk, r1, r2, pr = min(shift(x, k, Q, p, ns) + (p,) for p in pairs); lm, info, n, Lt, pp, chi, om, lv = 0.0, (0,)*5, 0, .02, 1, 0, 0, ([0],)
                    if nu:
                        k = widen(L) if lev else 1; nu, sd, sk, r1, r2, pr = min(shift(x, k, Q, p, ns) + (p,) for p in pairs)
                        n, Lt = o["n"] if o["n"] is not None else min(10**9, SAMPLES(T, lq)*(10 if o["stock"] else 1)), L
                        pp = all_pass(z, sk, .28*sd, room, y["N"]*y["sets"], not o["stock"]) if y else passing(z, sk, .28*sd); left = L + log2(pp) - .0125
                        base = lambda l: exp(T*l)/(ok*o["filt"]*c); over = 1.3 if it == 0 else last/base(lm0)
                        chi, om = omega(o["stock"], x, [a/sqrt(1 - min(r, .99)**2/r) if r else a for a, r in zip(pr, (r1, r2))], (min(r1, .99), min(r2, .99)), z*sk)
                        lv = levels(round(1 + z*sk + room*.28*sd, 3), round(sd*o["wider"], 4), n, chi, om, ceil(log2(Q/rel*A*pool*pk[0])), lu=lu)
                        lm, info = least_m(nu, Q, lambda l: Q/rel*over*base(l)*pool, left, lv, o["zeta"], near, count=True, most=most) if left > .1 else (99, 0)
                        if T*lm > 18: fail = True; break
                        near = lm/nu
                    lm0 = lm; s = schedule(ok*o["filt"]*exp(-T*lm), c, ns, x["b"], o["resp"], fixed, o["lim"], turn); used, last, rel = A, s[2], s[3]; A = sqrt(A*last) if o["attempts"] else last
                if not fail and allowed(lm)[2] >= pk[2] and (best is None or s[0] < best["kB"]*1e3):
                    ups = (min(r1, .99), min(r2, .99)); post = (pr[0]*k, pr[1]*k)
                    best = dict(x, kB=s[0]/1e3, rounds=s[1], attempts=s[2], mean=exp(T*lm)/(ok*o["filt"]*c), K=s[4], ask=s[5], rel=s[3], down=s[6]*((x["b"] + 2.1 + x["nb"]/8*o["third"])*s[4] + T*224 + 200 + fixed - 224)/1e3, lu=lu, sessions=s[6],
                                lnM=lm, nu=nu, L=Lt, ppass=pp, n=n, a=info[1], Rs=info[2], g0=info[3], sd=sd, eff=x["R0"]**-.5, c=c, post=post, ups=ups, prior=tuple(a/sqrt(1 - u*u/r) if r else a for a, u, r in zip(post, ups, (r1, r2))),
                                chi=chi, om=om, xz=lv[0][-1], Q=Q, Qa=2.0**lq*last/used if o["attempts"] else Q/rel*last, lv=lv, z=z, pick=pk[:2], flip=flip(lm, pk), fix=o["fix"], pool=pool*pk[0])
                tried.append(pk); nxt = allowed(lm) if o["pick"] and not fail else pk
                if nxt in tried: break
                pk = nxt
    return best
def smooth(T, r, z1=.14, z=2**-8):
    """log2 of eps_1 and eps_n as in rime_capped_costs.py, for nested sets. Places of the basis are counted at the width of the others, which only raises the sum."""
    import importlib, sys
    from pathlib import Path
    from scipy.special import log_ndtr, logsumexp
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"rime")); ln_ideal = importlib.import_module("_renyi").ln_ideal
    k, q = sqrt(z1*(.75 if r["ups"][1] else 1)/T), RC.q; _, m, m2 = layout(r["nb"], r["nc"], r["wide"]); m, m2 = int(m.max()), int(m2.max()); lo = r["sc"] or r["sb"]
    dw = lambda w: q/(sqrt(2*pi)*w*k); lc = lambda n, j: lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1); det = 6*m*log(r["sa"]/r["sb"]) + 6*m2*log(r["sb"]/lo)
    t = [lc(256, j) + 5*(ln_ideal(dw(r["s1"]), j) - (256 - j)*log(q)) + min(x + log(-np.expm1(-x)) if x > 0 else -np.inf, det + 6*ln_ideal(dw(r["sa"]), j)) for j in range(256) for x in [6*ln_ideal(dw(lo), j)]]
    e, g = logsumexp(t) + 6*lc(256, m) + 6*lc(m, m2) + 200*LN2, np.arange(1, 500, .25)
    return e/LN2, (np.logaddexp(e + z1*g*g/(2*(1 - z1)), LN2 + log_ndtr(-g*sqrt(z))).min() - log(z)/2)/LN2
