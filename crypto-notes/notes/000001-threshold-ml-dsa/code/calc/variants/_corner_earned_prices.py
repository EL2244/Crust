"""Rounds against bytes for earned responses in two stages: the count of a block with eager answers, and the model of _earned_nearer.py read at each price D of a response."""
from functools import lru_cache
from math import ceil, comb, erf, exp, log, log2, sqrt

import numpy as np
from numba import njit
from scipy.special import ndtri

import _earned_more_present as MP
import _earned_nearer as EN
import _earned_shorter_attempt as SA
import _rime_earned as RE
from _rime_capped import LN2, all_pass

RATIO, CAP, SPREAD = 1.25, 4, .45      # the slack of the credit; lazy responses of one state; the deviation of the chance to fit between attempts, on the probit scale
MOST = 8; ZS, US = ndtri((np.arange(400) + .5)/400)[::-1].copy(), np.random.default_rng(1).random((2000, MOST))
@njit
def centre(c):
    lo, hi = -6.0, 6.0
    for _ in range(40):
        mu = (lo + hi)/2
        if .5*(1 + erf(mu/np.sqrt(2*(1 + SPREAD*SPREAD)))) > c: hi = mu
        else: lo = mu
    return mu
@njit
def front(c, f):
    """If attempts fit with the mean chance c, the mean chance in the share f of best predicted count, and in the others."""
    mu, j, s = centre(c), min(400, max(1, int(round(400*f)))), 0.0
    for i in range(j): s += .5*(1 + erf((mu + SPREAD*ZS[i])/np.sqrt(2.0)))
    a = s/j if j < 400 else c
    return a, (c - a*j/400)/(1 - j/400) if j < 400 else c
@njit
def order(c, box, f, rank):
    """Row 0: the chance to fit of an eager attempt. Row j: the chance that the best a of j lazy attempts all miss, for a up to CAP. box is the part of c that no prediction reads, and f the eager share. With rank 0 nothing is ranked."""
    out = np.ones((MOST + 1, CAP + 1)); out[0, 0] = c
    if not rank or f >= 1:
        for a in range(CAP + 1): out[1:, a] = (1 - c)**a
        return out
    if f > 0: out[0, 0] = box*front(c/box, f)[0]
    mu = centre(c/box); h = np.array([1 - box*.5*(1 + erf((mu + SPREAD*z)/np.sqrt(2.0))) for z in ZS]); lo = int(round(400*f)); out[1:, 1:] = 0
    for u in US:
        for j in range(1, MOST + 1):
            x, p = np.sort(u[:j]), 1.0
            for a in range(1, CAP + 1):
                if a <= j: p *= h[min(399, lo + int(x[a - 1]*(400 - lo)))]
                out[j, a] += p/len(US)
    return out
@njit
def binom(n, p):
    pm = np.zeros(MOST + 1); pm[0] = (1 - p)**n
    for j in range(1, MOST): pm[j] = pm[j - 1]*(n - j + 1)/j*p/(1 - p) if n >= j else 0.0
    pm[MOST] = max(0.0, 1 - pm[:MOST].sum()); return pm
@njit
def count(live, T, c, tab, K, e, lm, K2, lm2, ask, cap, lap, new, att, resp, fixed):
    """A block is a session of K attempts at ln M = lm, e of them eager, and beside it a session of K2 attempts at lm2 with none eager (K2 may be 0). live: the share that is live and admitted. tab: the table of order().
    Lazy attempts that all flagged are asked for, ask in a round and cap in all. lap: the next block is revealed beside the last ask. new: Open and Refine of each block follow the message.
    The other steps before Reveal lie ahead of the message, also for a repeat, in a stock that does not run out. What stays unused in this stock is not counted.
    Means for a signature: bytes sent, rounds after the message, attempts, eager responses, lazy ones on the first and on the second session, blocks, bytes sent from Reveal on."""
    n, u, every = K - e, min(1.0*e, K*live), np.exp(-T*lm); miss, l1, l2 = (1 - every*tab[0, 0])**u if e < K else (1 - live*every*c)**K, every*(K*live - u), K2*live*np.exp(-T*lm2); pm = binom(n, l1/max(n, 1))
    if K2:
        p2, pm2 = binom(K2, l2/K2), np.zeros(MOST + 1)
        for i in range(MOST + 1):
            for j in range(MOST + 1): pm2[min(MOST, i + j)] += pm[i]*p2[j]
        pm = pm2
        if 0 < e < K:      # no rank is counted among lazy attempts of two kinds
            mix = (every*(c*K*live - tab[0, 0]*u) + c*l2)/(l1 + l2); tab = np.ones_like(tab)
            for a in range(CAP + 1): tab[1:, a] = (1 - mix)**a
    fail, turns, lazy, waste, saved = pm[0], 0.0, 0.0, 0.0, 0.0
    for j in range(1, MOST + 1):
        done, top = 0, min(j, cap)
        while done < top:
            a = min(ask, top - done); reach = pm[j]*tab[j, done]; turns += reach; lazy += reach*a; done += a
            if done == top and lap: waste += reach - pm[j]*tab[j, done]; saved += pm[j]*tab[j, done]
        fail += pm[j]*tab[j, top]
    s, two, w = 1/(1 - miss*fail), 1 + (K2 > 0), l1/(l1 + l2 + 1e-300); blocks = s*(1 + miss*waste); late = blocks*two*(fixed - 176) + s*(K + K2)/8 + s*resp*(u*np.exp(-lm) + miss*lazy)
    return blocks*(176*two + (att + 1/8)*(K + K2)) + late, s*(2 + miss*(turns - saved) + 2*new), blocks*(K + K2), s*u*np.exp(-lm), s*miss*lazy*w, s*miss*lazy*(1 - w), blocks, late
SHARES = np.array([0, .01, .02, .03, .045, .06, .08, .1, .125, .15, .18, .21, .25, .3, .35, .4, .45, .5, .55, .6, .65, .7, .75, .8, .85, .9, 1.0])
@lru_cache(64)
def orders(c, box, live, rank): return np.array([order(c, box, min(1.0, s/live), rank) for s in SHARES])
@njit
def earns(K, attempts, lazy, cap):
    """The price of a lazy response: attempts over RATIO times the responses, at most 2.5 K, under a credit; or K / cap with no credit, if this is more."""
    return max(1.0, K/cap, min(np.floor(2.5*K), np.floor(attempts/(RATIO*lazy + 1e-12))))
@njit
def plans(live, lds, lms, floor, T, low, c, tabs, new, att, resp, fixed, lims, eager, laps):
    """For each limit on rounds the plan of fewest bytes. ln M is read at 1 / D + (e / K) M^-low responses for an attempt. eager: 0 none, 1 any share, 2 all, 3 two sessions."""
    out = np.full((len(lims), 17), 1e18)
    for i in range(len(SHARES)):
        s = SHARES[i]
        if (eager == 0 and s > 0) or (eager == 2 and s < 1) or (eager == 3 and i not in (17, 21, 24, 26)): continue
        for part in (np.array([.04, .08, .12, .17, .22, .28, .34, .4, .47, .54, .61, .68, .75, .82, .9]) if eager == 3 else np.ones(1)):
            tab = tabs[0] if eager == 3 and s == 1 else tabs[i]
            for x in np.exp(np.linspace(np.log(.08), np.log(7.0), 120)):
                for how in range(9 if s < 1 or eager == 3 else 1):
                    ask, cap = (1, 1, 1, 1, 2, 2, 2, 3, 4)[how], (4, 3, 2, 1, 4, 3, 2, 3, 4)[how]
                    for lap in range(laps):
                        lm, lm2, K, K2, D, D2, m2 = lms[len(lms)//2], lms[len(lms)//2], 1, 0, 1.0, 1.0, 0.0
                        for it in range(8):
                            K = max(1, int(round(x*part*np.exp(T*lm)/(live*c)))); e = int(round(s*K)); K2 = max(1, int(round(x*(1 - part)*np.exp(T*lm2)/(live*c)))) if eager == 3 else 0
                            v = count(live, T, c, tab, K, e, lm, K2, lm2, ask, cap, lap, new, att, resp, fixed); D = earns(K, v[6]*K, v[4], cap) if e < K else 1e9; m = max(floor, np.interp(-np.log(1/D + e/K*np.exp(-low*lm)), lds, lms))
                            if K2: D2 = earns(K2, v[6]*K2, v[5], cap); m2 = max(floor, np.interp(np.log(D2), lds, lms))
                            else: m2 = lm2
                            if max(abs(m - lm), abs(m2 - lm2)) < 1e-5 or (it > 4 and m <= lm and m2 <= lm2): break
                            lm, lm2 = (m, m2) if it < 5 else (max(lm, m), max(lm2, m2))
                        if m > lm + 1e-5 or m2 > lm2 + 1e-5 or T*lm > 16: continue
                        for y in range(len(lims)):
                            if v[1] <= lims[y] and v[0] < out[y, 0]: out[y, :8] = np.array(v); out[y, 8:] = np.array([K, e, ask, cap, lap, D, lm, K2, D2])
    return out
# ---- a shape, read at each D ----
def table(s, shape, top):
    """s: a setting, as the arguments of price() in _earned_nearer.py. For each level of the check and each pick: the share of listed attempts, the rate of the format, ln M at D = 1, 4, 16, ... up to top."""
    fm, T, N, g, (pr, L), P, n, wide, bits = (s[k] for k in ("fm", "T", "N", "g", "key", "P", "n", "wide", "bits")); f, fl, ad, check = RE.F[fm], s["filt"], s["admit"], "sample" if n else "none"
    k, l, low, sets, la, m0 = f["k"], f["l"], T - N + g, s.get("sets") or comb(N - 1, T - 1), 44, s["m0"]; th = s.get("th", float(n > 0)); s1, sa, sb, sr, m = shape
    shapes, hint_rate, allowed, named, jp, _ = SA.lever(at=(sa, sb, m, sr), low=low, **s["opts"]); got = shapes(fm, T)
    if not got: return []
    x = dict(got[0], s1=s1); lu = ceil(log2(g*sets)); zs = [round(u + .01*(u*u - 1), 2) for q in (.15, .04) for u in [-ndtri(q/(N*sets))]] if n else (0,)
    hs = tuple(range(low, min(T, g) + 1)) if s["split"] else tuple(sorted({low, min(low + 1, T, g), min(T, g)}))
    e1, e2 = 256*l*(pr[0]/s1)**2, x["tot"]*pr[1]**2; w1 = e1/(e1 + e2); w2 = 1 - w1; nu = sqrt((f["tau"] - fl[0])*T*m0*(e1 + e2))
    sd, sk = sqrt(RE.spread(fm, fl)*(w1*w1/l + w2*w2*x["rows"])/128 + w2*w2*x["sv"]), sqrt(2*(w1*w1/(256*l) + w2*w2*x["rows"]/256)); out = []
    cost, tails = s["cost"](nu, w1, x), s["tails"](w1, x)
    if cost is None: return []
    rate = lambda pk: hint_rate(fm, x, fl, pk, round(sqrt(f["tau"]*wide)*pr[1], -2), ad)*RE.box(fm, s1, sqrt(f["tau"]*wide)*pr[0]) - .005
    if rate(RE.PICKS[0]) < .25: return []
    for z in zs:
        pp = all_pass(z, sk, .28*sd, 1.5, N*sets, True) if n else 1; left = L + log2(pp) - .0125 - g*2.0**(la - 68)/LN2
        if left < .1: continue
        o = [(c, round(v[int(ad*len(v)) - 1] + th*c*z*sk + .2, 1)) for c, v in RE.omegas(fm, w1, (sa/sb)**2, (sa/sr)**2, m, fl, th, 600, s["chi"])]
        if not o: continue
        chi, om = min(o, key=lambda y: (y[1] + (90 if n else (bits + lu + 12)*LN2))/y[0]); Qa, todo, done = 2.0**la*g, [RE.PICKS[0]], []
        while todo:
            pk = todo.pop(); done.append(pk); lp = ceil(log2(Qa*jp*pk[1])); at = (check, bits, round(1 + z*sk + 1.5*.28*sd, 3), round(sd, 4), n, chi, om, lp, ad, lu)
            lv = {h: tails(*at[:-1], EN.union(N, T, g, h) if s["split"] else lu) for h in hs}; lms, near = [], 0
            f_ = lambda D, near, fe=0, lv=lv, pk=pk, left=left: EN.least_m(nu, lambda lm: Qa*(1/D + fe*exp(-low*lm)), Qa*jp*pk[1]/pk[0], left, lv, P, cost, near, s["orders"])
            for j in range(int(log2(top))//2 + 1):
                lm, _ = f_(4.0**j, near); lms.append(lm); near = lm/nu if lm < 50 else 0
            if lms[-1] > 50: continue
            need = max(log(pk[1]/pk[0]), log(1 + 1.04/pk[0]))/low + 1e-4 if pk[0] < pk[1] else 0
            out.append(dict(x, fm=fm, T=T, N=N, la=la, nu=nu, sd=sd, L=L, P=P, pp=pp, pick=pk[:2], chi=chi, om=om, z=z, c=rate(pk), box=RE.box(fm, s1, sqrt(f["tau"]*wide)*pr[0]), pair=pr, w1=w1, filt=fl, admit=ad, live=x["ok"]*named(fm, fl, ad, pk), G=RE.most(RE.fit_pool(fm, *fl)[1], pk[1]),
                            check=check, n=n, lu=lu, bits=bits, m0=m0, at=at, stock=False, g=g, low=low, th=th, split=s["split"], lms=lms, need=need, exact=f_, resp=s["resp"], fixed=224 + 32*(T - 1)))
            if len(done) == 1: todo = list({allowed(v*y) for v in lms if v < 50 for y in (1.0, 1.04)} - set(done))
    return out
def twin(s, r, top):
    """The entry of table() for a printed row: all values stay but those of a session and M."""
    T, N, g, low, pk, nu = r["T"], r["N"], r["g"], r["low"], r["pick"], r["nu"]; Qa, left = 2.0**44*g, r["L"] + log2(r["pp"]) - .0125 - g*2.0**-24/LN2; lv = {h: s["tails"](0, 0)(*r["at"][:-1], EN.union(N, T, g, h)) for h in range(low, min(T, g) + 1)}
    f_ = lambda D, near, fe=0: EN.least_m(nu, lambda lm: Qa*(1/D + fe*exp(-low*lm)), Qa*4*pk[1]/pk[0], left, lv, r["P"], s["cost"](0, 0, 0), near, s["orders"])
    return dict({k: y for k, y in r.items() if k not in ("ask", "rel", "lm", "K", "D")}, lms=[f_(4.0**j, 0)[0] for j in range(int(log2(top))//2 + 1)], exact=f_, need=max(log(pk[1]/pk[0]), log(1 + 1.04/pk[0]))/low + 1e-4,
                box=RE.box(r["fm"], r["s1"], sqrt(RE.F[r["fm"]]["tau"]*s["wide"])*r["pair"][0]), resp=s["resp"], fixed=224 + 32*(T - 1))
FORMS = {"plain": (0, 0), "flags": (0, 1), "eager": (1, 1), "first": (1, 0), "joined": (2, 0), "pair": (3, 1)}      # no eager answer, with no rank and with a rank; eager by rank; the first attempts; all; two sessions
def best(rows, lims, form, new, laps=1):
    """For each limit the best row and plan over the entries of table()."""
    out = [None]*len(lims)
    for r in rows:
        lms = np.minimum(np.array(r["lms"]), 17/r["T"]); p = plans(r["live"], np.arange(len(lms))*2*LN2, lms, r["need"], r["T"], r["low"], r["c"], orders(r["c"], r["box"], r["live"], FORMS[form][1]), new, r["b"], r["resp"], r["fixed"], np.array(lims, float), FORMS[form][0], laps)
        for i, v in enumerate(p):
            if v[0] < 1e17 and (out[i] is None or v[0] < out[i][0][0]): out[i] = (v, r)
    return out
def again(r, **more):
    """The count of a stored row. De and D2 are the attempts for a response that the bound reads on the first and on the second session."""
    r = dict(r, **more); K, e, K2 = r["K"], r["e"], r["K2"]; tab = order(r["c"], r["box"], 0. if K2 and e == K else min(1.0, e/K/r["live"]), FORMS[r["form"]][1])
    s = count(r["live"], r["T"], r["c"], tab, K, e, r["lm"], K2, r["lm2"], r["ask"], r["cap"], r["lap"], r["new"], r["b"], r["resp"], r["fixed"])
    return dict(r, kB=s[0]/1e3, rounds=s[1], attempts=s[2], eager=s[3], lazy=s[4] + s[5], lazy2=s[5], sessions=s[6], late=s[7]/1e3, down=s[6]*((r["b"] + 2.1)*(K + K2) + (r["T"]*224 + r["fixed"] - 24)*(1 + (K2 > 0)))/1e3, De=1/((e < K)/r["D"] + e/K*exp(-r["low"]*r["lm"])))
def settle(v, r, form, new):
    """The row with ln M solved at its own D and share of eager attempts, rounded up to four places of M."""
    K, e, ask, cap, lap = (int(y) for y in v[8:13]); D, K2 = v[13], int(v[15]); up = lambda x: log(ceil(1e4*exp(max(x, r["need"])))/1e4); lm, info = r["exact"](D, v[14]/r["nu"], e/K)
    D2 = max(K2/cap, int(v[16])) if K2 else 0; lm2 = up(r["exact"](D2, 0)[0]) if K2 else 0
    return again({k: y for k, y in r.items() if k not in ("exact", "lms", "tot", "sv")}, K=K, e=e, ask=ask, cap=cap, lap=lap, D=D, lm=up(lm), K2=K2, D2=D2, lm2=lm2, a=info[1], R=info[2], g0=info[3], new=new, form=form)
STEPS = ((0, 3000), (1, 1000), (2, 1000), (4, 7), (3, 10000))
def search(s, start, aims, climbs, top, also=()):
    """aims: (form, new, limits). A climb over shapes for each key of climbs; all shapes that were read serve all limits."""
    seen, got = {}, {}
    def read(x):
        if x not in seen:
            seen[x] = {}; rows = table(s, x, top)
            for form, new, lims in aims:
                for lim, y in zip(lims, best(rows, lims, form, new)):
                    seen[x][form, new, lim] = y[0][0] if y else 1e18
                    if y and y[0][0] < got.get((form, new, lim), ((1e18,),))[0][0]: got[form, new, lim] = y
        return seen[x]
    for x in (start, *also): read(x)
    for key in climbs:
        x, moved = min(seen, key=lambda y: seen[y][key]), True
        while moved:
            moved = False
            for i, d in STEPS:
                for sign in (1, -1):
                    y = list(x); y[i] += sign*d; y = tuple(y)
                    if 55000 <= y[3] <= 65000 and y[4] >= 13 and read(y)[key] < read(x)[key]*.998: x, moved = y, True
    return {k: settle(*y, *k[:2]) for k, y in got.items()}, len(seen)
