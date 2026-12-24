"""Earned responses in one stage: shapes, the rate of hints, the loss under three ways of the key check, and schedules by rounds. Costs and levels are those of _earned_more_present.py."""
import json
from functools import lru_cache
from math import ceil, comb, exp, hypot, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr
from scipy.stats import binom

import _earned_more_present as MP
import _earned_shorter_attempt as SA
import _rime_earned as RE

LN2, F = log(2), RE.F
WIDE, LESS, FREE, STRICT = {65: 1.04, 87: 1.02}, .75, (1, 99, 9), (1, 4.0, .95)      # FREE: one fixed coefficient and no filter
MORE = {**SA.MORE, FREE: (0, .05)}
PICKS = SA.WIDER + [(k, g, SA.gain(k, g)) for k, g in ((2, 5), (1, 3), (1, 4))]
RM = ("none", "RM(1,4)", "RM(1,5)", "RM(1,6)", "RM(1,7)")
def rate(fm, x, fl, pk, key, ad, lnj, rank=True):
    w = round(WIDE[fm]*hypot(x["sa"], key), -1); extra = round(512*ndtr(-SA.G2/sqrt(57000**2 + x["sr"]**2 + key*key)) + MORE[fl][pk[1] > 1] - LESS, 2)
    return RE.RL.picked(SA.hints(fm, w, w - 1, 0, 256*(F[fm]["k"] - 1), extra, lnj*LN2, 0), SA.ranked(*pk[:2], ad)[1] if rank else SA.gain(*pk[:2]))
def shape(fm, T, s1, sa, sr, codes=("none",)):
    k = F[fm]["k"]; n = 256*(k - 1); w0, n0, c0, r0 = SA.grid(sr*sr/T, 256, .25, codes); wa, na, ca, ra = SA.grid(sa*sa/T, n, log(8) - 256*r0, codes); row = np.array([256/sr**2] + [256/sa**2]*(k - 1))
    return dict(s1=s1, sa=sa, sb=sa, sr=sr, m=0, b=n*wa/8 + 32*w0, ok=1.0, grid=(na, n0), codes=(ca, c0), tot=row.sum(), rows=((row/row.sum())**2).sum(), sv=0.0, draws=exp(256*r0 + n*ra))
def staged(fm, T, s1, sa, sb, sr, m): return dict(SA.lever(at=(sa, sb, m, sr))[0](fm, T)[0], s1=s1)
# ---- the key check by moments: bounds that all rests pass, from the stored quantiles ----
@lru_cache(None)
def stored(): return json.loads((Path(__file__).resolve().parent/"_corner_one_stage_moment.json").read_text())
def decades(fm, w1, chi, om):
    """Minus log10 of the chance that one rest fails at the bound om. Each table is read at om, and the values of the two tables beside w1 are blended."""
    w, e = zip(*sorted((float(k.split("|")[1]), np.interp(om, np.minimum(v, 99), np.arange(4, 41)/4)) for k, v in stored().items() if k.startswith("%d|" % fm) and k.endswith("|%d" % chi)))
    if not w[0] <= w1 <= w[-1]: return np.min(e, 0)
    i = max(1, int(np.searchsorted(w, w1))); return e[i - 1] + (e[i] - e[i - 1])*(w1 - w[i - 1])/(w[i] - w[i - 1])
def bound(fm, w1, chi, q):
    om = np.arange(chi, 1.5*chi, .005); om = om[decades(fm, w1, chi, om) >= -log(q, 10)]
    return round(float(om[0]) + .06, 2) if len(om) else 99      # 0.01 for rounding, 0.05 for the error of the estimate
def fails(fm, w1, chi, om):
    """The chance that one rest fails at the bound om, with no allowance for the error of the tables."""
    return 10**-float(decades(fm, w1, chi, om - .01))
XS, KAP = np.concatenate([np.arange(.3, 1.8, .02), np.geomspace(1.8, 6, 16)]), np.arange(4.6, 12.1, .4)
def curves(nu, a, R, hs, how):
    """As a function of the ratio of ln M to the mean shift: thresholds, and the second term of the bound at each, for one attempt of a holder. how: levels for each h, or a tilt with its bound."""
    @lru_cache(None)
    def at(kap):
        lm = kap*nu; M = exp(lm); c = {h: MP.masked(nu*np.sqrt(how[h][0] if isinstance(how, dict) else XS), lm, a, h) for h in hs}; j = (0, 22) if isinstance(how, dict) else (30, 60)
        tau = np.geomspace(max(c[hs[0]][1][j[0]]/4, 1e-300), max(max(x[1][j[1]] for x in c.values()), 1e-290), 64); more = 0
        for h, (ep, re) in c.items():
            fl = np.expm1(np.minimum(h*R*a*a*ep*ep/(2*(M - 1))*np.exp(np.minimum(a*ep*max(1, 1/(M - 1)), 50)), 300)); psi = fl + (1 + fl)*np.expm1(np.minimum(h*R*np.maximum(re[None] - tau[:, None], 0), 300))/M**h
            if isinstance(how, dict): p = how[h][2]; y = psi @ (np.append(1, p) - np.append(p, 0))
            else: y = np.maximum(psi[:, 0]*exp(how[1]), (psi[:, 1:]*np.exp(how[1] - how[0]*XS[:-1])).max(1))
            more = np.maximum(more, y/(h*R))
        return tau, more
    return at
def least(cv, nu, low, front, D, pool, room):
    """ln M at which the two terms take room nats over a: eager attempts, a share front, pay as at the price M^low, and the others at the price D. The second term can fall steeply, so the step that holds the root is halved six times."""
    def v(k): t, m = cv(round(float(k), 6)); return log((t*(front*exp(-low*k*nu) + (front < 1)/D) + pool*m).min() + 1e-300) - log(room)
    if v(KAP[-1]) > 0: return 9.0
    i = next(i for i, k in enumerate(KAP) if v(k) <= 0)
    if i == 0: return nu*KAP[0]
    a, b = KAP[i - 1], KAP[i]
    for _ in range(6): a, b = ((a + b)/2, b) if v((a + b)/2) > 0 else (a, (a + b)/2)
    return nu*(a + (b - a)*v(a)/(v(a) - v(b)))
up = lambda lm: log(ceil(1e4*exp(lm) - 1e-6)/1e4)      # M rounded up to four places
# ---- a session: pre rounds up to the flags, eager answers on the first attempts, and up to four more responses, ask at a time ----
def plans(p, own, c, front, b, resp, fixed, pre, K=0, E=0):
    K = np.array([K] if K else sorted({max(1, round(x/(p*c))) for x in np.arange(.1, 4.3, .06)})); E = np.floor(front*K + 1e-9) + E; se = 1 - (1 - p*c)**E; pm = np.array([binom.pmf(n, K - E, p) for n in range(4)]); pm = np.vstack([pm, 1 - pm.sum(0)]); out = []
    for ask in (1, 2, 3, 4):
        r, s, w = (np.array([sum((1 - c)**g*f(g, n) for g in range(0, n, ask)) for n in range(5)]) @ pm for f in (lambda g, n: 1, lambda g, n: min(ask, n - g), lambda g, n: 1 - (1 - c)**min(ask, n - g)))
        t = 1/(se + (1 - se)*w); out.append(np.stack([t*(fixed + b*K + K/8 + resp*(E*own + (1 - se)*s)), t*(pre + (1 - se)*r), t*K, t*(1 - se)*s, K, 0*K + ask, t, E, t*E*own], 1))
    return np.concatenate(out)      # bytes, rounds, attempts, lazy responses, K, ask, sessions, eager attempts, eager responses
class Setting:
    """A format, a size of set under a key with g holders, widths, a price with the bits that may be lost, and a way of the check: none, moment, or staged rows with no check."""
    def __init__(s, fm, T, N, g, pair, P, L, order, m0, check, bits=133, wide=320, long=1.0, fail=.04, la=44):
        s.__dict__.update(locals()); f = F[fm]; s.low = T - N + g; s.hs = tuple(range(s.low, min(T, g) + 1)); s.resp, s.fixed, s.Qa = 32*f["l"]*20*long, 224 + 32*(T - 1), 2.0**la*g; s.fl, s.ad = dict(moment=(FREE, 1.0), none=(STRICT, .96), sample=((1, 4.5, 1.0), .987))[check]
        s.pp = 1 - fail*(check != "none"); s.room = (L + log2(s.pp) - .0125 - g*2.0**(la - 68)/LN2 - P/(order[0]*(1 - 1/order[1])))*LN2*order[0]/s.Qa; s.seen = {}
    def ready(s, x):
        k = (x["s1"], x["sa"], x["sb"], x["sr"], x["m"])
        if k not in s.seen:
            f = F[s.fm]; e1, e2 = 256*f["l"]*(s.pair[0]/x["s1"])**2, x["tot"]*s.pair[1]**2; w1, nu = e1/(e1 + e2), sqrt((f["tau"] - 1)*s.T*s.m0*(e1 + e2))
            if s.check == "moment":
                q = s.fail/(s.N*comb(s.N - 1, s.T - 1)); tilts = [(c, o) for c in (14, 16, 18, 20, 22, 24, 28) if (o := bound(s.fm, w1, c, q)) < 1.4*c][-3:]; each = [curves(nu, *s.order, s.hs, t) for t in tilts]
                i = int(np.argmin([least(cv, nu, s.low, 0, 30, 1.3, s.room) for cv in each])); s.seen[k] = (nu, w1, tilts[i], each[i]); return s.seen[k]
            elif s.check == "sample":      # 10^7 samples, on the model of _earned_nearer.py
                sets = comb(s.N - 1, s.T - 1); sd, sk = sqrt(RE.spread(s.fm, s.fl)*(w1*w1/f["l"] + (1 - w1)**2*x["rows"])/128), sqrt(2*(w1*w1/(256*f["l"]) + (1 - w1)**2*x["rows"]/256))
                z = next(z for z in np.arange(1, 9, .02) if RE.all_pass(z, sk, .28*sd, 1.5, s.N*sets) >= s.pp)
                o = [(c, round(v[int(s.ad*len(v)) - 1] + c*z*sk + .2, 1)) for c, v in RE.omegas(s.fm, round(w1, 3), 1.0, round((x["sa"]/x["sr"])**2, 2), 0, s.fl, 1.0, 600, 250)]; tilt = min(o, key=lambda y: (y[1] + 90)/y[0])
                tilt += (round(1 + z*sk + 1.5*.28*sd, 3), round(sd, 4)); how = {h: s.levels(tilt, h) for h in s.hs}
            else:
                o = [(c, round(v[int(s.ad*len(v)) - 1] + .2, 1)) for c, v in RE.omegas(s.fm, round(w1, 3), (x["sa"]/x["sb"])**2, round((x["sa"]/x["sr"])**2, 2), x["m"], s.fl, 0.0, 600, 190 if x["m"] else 250)]
                tilt = min(o, key=lambda y: (y[1] + (s.bits + 35)*LN2)/y[0]); how = {h: RE.markov(*tilt, s.bits + MP.union(s.N, s.T, s.g, h), ceil(log2(s.Qa*(4 if x["m"] else 1)*16))) for h in s.hs}
                if not x["m"]: how = {h: RE.markov(*tilt, s.bits + 2 + MP.union(s.N, s.T, s.g, h), ceil(log2(s.Qa*16))) for h in s.hs}      # the pick multiplies only the tails, by four at most
            s.seen[k] = (nu, w1, tilt, curves(nu, *s.order, s.hs, how))
        return s.seen[k]
    def levels(s, tilt, h): return MP.tails("sample", s.bits, *tilt[2:], 10**7, *tilt[:2], ceil(log2(s.Qa*16)), s.ad, MP.union(s.N, s.T, s.g, h))
    def best(s, x, lnj, pre, lim, fronts=(0,), index=0):
        """The cheapest row on a shape within lim rounds. index: bytes that name an offset."""
        nu, w1, tilt, cv = s.ready(x); f, top, jp = F[s.fm], None, 4 if x["m"] else 1; key = sqrt(f["tau"]*s.wide); lv = SA.lever(lnj=lnj, rank=True, low=s.low); share = f["tau"]/512 if s.fl == FREE else SA.share(s.fm, s.fl)
        for front in fronts:
            pk, tried = PICKS[0], []
            while pk not in tried:
                G = RE.most(share, pk[1]); c = (lv[1](s.fm, dict(x, half=0), s.fl, pk, round(key*s.pair[1], -2), s.ad) if x["m"] else rate(s.fm, x, s.fl, pk, round(key*s.pair[1], -2), s.ad, lnj))*RE.box(s.fm, x["s1"], key*s.pair[0]) - .005
                live = x["ok"]*SA.ranked(*pk[:2], s.ad)[0]*(1 - binom.cdf(pk[1] - 1, G, share))*(1 - exp(-4) if x["m"] else 1); D, r = 30, None
                for it in range(6):
                    lm = least(cv, nu, s.low, front, D, jp*pk[1]/pk[0] if x["m"] or s.check != "none" else 1, s.room)
                    if c < .25 or s.T*lm > 14: r = None; break
                    t = plans(live*exp(-s.T*lm), live*exp(-lm), c, front, x["b"], s.resp, s.fixed, pre); t = t[t[:, 1] <= lim]
                    if not len(t): r = None; break
                    r = t[np.argmin(t[:, 0])]; new = max(1, int(min(r[2]/(1.25*r[3]), 1e9 if x["m"] else r[4]//r[5]))) if r[3] else D      # in one stage a session pays for its own first call
                    if new == D or it > 2 and new > D: break
                    D = new
                ok = lambda y: y[0] == y[1] or exp(s.low*lm) >= y[1]/y[0] and y[0]*(exp(s.low*lm) - 1) - 1 > .04
                if r is not None and ok(pk) and (top is None or r[0] < top["kB"]*1e3):
                    top = dict(x, kB=r[0]/1e3, down=r[6]*((x["b"] + index)*r[4] + s.T*224 + s.fixed - 24)/1e3, ahead=r[6]*(128 + x["b"]*r[4])/1e3, rounds=r[1], attempts=r[2], rel=r[3], K=int(r[4]), ask=int(r[5]), sessions=r[6], E=int(r[7]), eager=r[8], front=front,
                               D=D, lm=lm, nu=nu, w1=w1, tilt=tilt, pick=pk[:2], G=G, c=c, live=live, lnj=lnj, pre=pre, fm=s.fm, T=s.T, check=s.check)
                tried.append(pk); pk = max((y for y in PICKS if ok(y) and (x["m"] == 0 or y in SA.WIDER)), key=lambda y: y[2]) if lm < 5 else pk
        return top
    def climb(s, start, *a, codes=("none",), **k):
        val = lambda y: (s.best(shape(s.fm, s.T, *y, codes), *a, **k) or dict(kB=1e9)); x, r, moved = start, val(start), True
        while moved:
            moved = False
            for i, d in ((0, 3000), (1, 500), (1, 1000), (2, 10000)):
                for sign in (1, -1):
                    y = list(x); y[i] += sign*d
                    if 55000 <= y[2] <= 65000 and (z := val(tuple(y)))["kB"] < r["kB"]: x, r, moved = tuple(y), z, True
        return r
    def again(s, r):
        """A stored row at its M rounded up to four places, on its own K, eager attempts and asks."""
        lm = up(r["lm"]); p, c, K, E = r["live"]*exp(-s.T*lm), r["c"], r["K"], r["E"]; t = plans(p, r["live"]*exp(-lm), c, 0, r["b"], s.resp, s.fixed, r["pre"], K, E)[r["ask"] - 1]
        return dict(r, lm=lm, kB=t[0]/1e3, rounds=t[1], attempts=t[2], rel=t[3], eager=t[8], sessions=t[6], down=r["down"]*t[6]/r["sessions"], ahead=r["ahead"]*t[6]/r["sessions"])
    def lost(s, r, la=None, order=None, draw=-59):
        """By the formulas: bits lost on MLWE and, with the flip, on SelfTargetMSIS; log2 of the terms of the key; the clipped mass at the last level or the cap."""
        from mpmath import mp, mpf
        from _rime_capped_bound import costs, ln_cdf, two
        (a, R), lm, Qa, eps, (chi, om), (kp, gp) = order or s.order, r["lm"], 2.0**(la or s.la)*s.g, MP.narrow(r), r["tilt"][:2], r["pick"]; M, e1 = exp(lm), two(eps[0]); en = (1 + two(eps[1]))/(1 - e1)
        kap, share, c, key, far = (1 + 2**-40)*gp/kp, r["E"]/r["K"], {}, -999, lambda v: LN2 + om - chi*v
        def level(v, count, bits):
            lo, hi = log(max(count/1e7, 1e-120)), min(0, far(v) + bits*LN2)
            for _ in range(26*(s.check == "sample")): mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(10**7, count, mp.exp(mid)) - max(0, mid - far(v)) <= -bits*mp.ln2 else (mid, hi)
            return exp(max(lo, hi) if s.check == "sample" else hi)
        for t in s.hs:
            x, p = XS, None
            if s.check != "moment":
                bits = s.bits + MP.union(s.N, s.T, s.g, t); x, cz, _ = s.levels(r["tilt"], t) if s.check == "sample" else RE.markov(chi, om, bits + 1, 0); x = np.append(x[:-1], max(x[-2], (om + (bits + 128)*LN2 + log(Qa*gp))/chi))
                p = np.array([level(v, n, bits) for v, n in zip(x[:-1], cz)]); key = max(key, log2(len(x)*2.0**-s.bits + 2*Qa*gp*exp(far(x[-1]) + bits*LN2)))
            nus = (r["nu"] + 2e-7)*np.sqrt(x); assert nus[-1]**2 < 2*lm
            ep, fl, one = np.array([[float(y) for y in costs(mpf(v)**2, mpf(lm), a, en, e1, two(-57))] for v in nus]).T if p is not None or not c else c[s.low][3]; first = -a*np.log1p(-ep)
            c[t] = (fl, one if t == 1 else np.where(s.g*first <= 2**-10, np.minimum(first, t*a*a/2*exp(2**-10)*float(en)**2*MP.pair(nus, lm, t)**2), first), p, (ep, fl, one))
        j = (30, 60) if s.check == "moment" else (0, 22); g0, B = np.geomspace(c[s.low][1][j[0]]/4, max(y[1][j[1]] for y in c.values()), 96), {}
        for t, (fl, y, p, _) in c.items():
            f = np.expm1(np.minimum(t*R*fl, 600)); psi = f + (1 + f)*np.expm1(np.minimum(t*R*np.maximum(y[None] - g0[:, None], 0), 600))/M**t
            B[t] = (kap*np.maximum(psi[:, 0]*exp(om), (psi[:, 1:]*np.exp(om - chi*XS[:-1])).max(1)) if p is None else psi[:, 0] + kap*np.diff(psi) @ p)/(t*R)
        both = (g0/r["D"]*(share < 1) + np.max([np.exp(t*R*g0)*B[t] + share*np.expm1(t*R*g0)/(t*R*M**t) for t in s.hs], 0)).min()      # both terms of the bound, with one threshold
        lam, inv = (Qa*(both/a + 2.0**draw) + 2**-13)/LN2 - log2(s.pp), 1/(a*(1 - 1/R)) + 2**-14
        return dict(mlwe=lam + s.P*inv, st=lam + MP.ST[s.fm]*inv + log2(1 + 1/min(M - 1, kp*(M**s.low - 1) - 1 if kp < gp else 9)), clip=max(y[3][0][-1] for y in c.values()), eps=eps, key=key)
def relisted(p, c, keep, b, resp, fixed, lim, blocks):
    """Commitments that are open ahead and shifted by a coin. The blocks stand under one coin and are flagged in turn, and a block that was not flagged stays with the chance keep. Bytes, rounds, K, asked, attempts and responses."""
    best = (1e15,)
    for n in sorted({max(1, round(x/(p*c))) for x in np.arange(.1, 4, .05)}):
        pm = np.array([binom.pmf(j, n, p) for j in range(3)]); pm = np.append(pm, 1 - pm.sum())
        for ask in (1, 2, 3):
            j = np.minimum(np.arange(4), ask); h, asked, sent = pm @ (1 - (1 - c)**j), 1 - pm[0], pm @ j
            reach = (1 - h)**np.arange(blocks); t = 1/(1 - (1 - h)**blocks); rounds = t*(1 + reach.sum()*(1 + asked)); spent = t*(reach.sum() + (1 - keep)*(blocks - reach.sum()))
            if rounds <= lim: best = min(best, (spent*(b*n + fixed) + t*reach.sum()*sent*resp, rounds, n, ask, spent*n, t*reach.sum()*sent))
    return best
