"""The search of _rime_earned.py with hooks: sets of T signers under a key with g holders, a cost of a release for each number h of honest signers, levels for each h, and a factor on the bytes of an attempt."""
from _rime_earned import *
from _rime_earned import RC, RL
def alone(nus, lm, a, h):
    """The clipped mass and the cost of one released response, at each shift, as if it were seen alone."""
    ep, mg = parts(nus, lm, a, 2**-8); ep = np.minimum(ep, .5)
    return ep, np.minimum(np.exp(np.minimum(2*a*ep, 50))*mg, -a*np.log1p(-ep))
def nats(nu, lm, Q, Qa, lv, P, orders, rel=None):
    """As nats() there, with lv a table of levels by h and rel the cost of a release."""
    M, best, low = exp(lm), (1e9,), min(lv)
    for a, r in orders:
        c = {h: (rel or alone)(nu*np.sqrt(x[0]), lm, a, h) for h, x in lv.items()}; tau = np.geomspace(max(c[low][1][0]/4, 1e-300), max(x[1][22] for x in c.values()), 64); more = 0
        for h, (x, _, p) in lv.items():
            ep, re = c[h]; w = np.append(1, p) - np.append(p, 0); fl = a*a*ep*ep/(2*(M - 1))*np.exp(np.minimum(a*ep*max(1, 1/(M - 1)), 50))
            Fl = np.expm1(np.minimum(h*r*fl, 300)); more = np.maximum(more, (np.expm1(np.minimum(h*r*np.maximum(re[None] - tau[:, None], 0), 300)) @ (w*(1 + Fl))/M**h + w @ Fl)/h)
        t = Q*tau/a + Qa*more/(r*a); i = int(np.argmin(t)); best = min(best, (t[i]/LN2 + P/(a*(1 - 1/r)), a, r, tau[i]))
    return best
def least_m(nu, Q, Qa, L, lv, P, rel, near, orders=None):
    orders = orders or [(a, r) for a, r in ORD if L/30 < P/(a*(1 - 1/r)) < L]; f = lambda kap: log(nats(nu, kap*nu, Q(kap*nu), Qa, lv, P, orders, rel)[0]/L)
    lo, hi = (near - .12, near + .12) if near else (2.0, 16.0)
    if near and not f(lo) > 0 > f(hi): lo, hi = 2.0, 16.0
    if f(hi) > 0: return 99, 0
    kap = brentq(f, lo, hi, xtol=2e-3); return kap*nu, nats(nu, kap*nu, Q(kap*nu), Qa, lv, P, orders, rel)
def union(N, T, g, h):
    """log2 of the pairs of a holder and a set with h holders, over their weight: 7/8 at the least h and 2^-(h - h_0 + 3) above it up to h_0 = 3, else equal weights."""
    low = max(1, T - N + g); return round(log2(g*comb(g - 1, h - 1)*comb(N - g, T - h)) + (log2(min(T, g) - low + 1) if low > 3 else log2(8/7) if h == low else h - low + 3) + .05, 1)
allow = lambda lm, h, picks: max((x for x in picks if x[0] == x[1] or exp(h*lm) >= x[1]/x[0] and x[0]*(exp(h*lm) - 1) - 1 > .04), key=lambda x: x[2])
PLAIN = (shapes, lambda fm, x, fl, pk, key, ad: hint_rate(fm, x["sa"], x["sb"], x["sr"], x["m"], fl, pk, key), allowed, lambda fm, fl, ad, pk: ad*.982, 4.0, schedule)      # shapes, rate of hints, picks, share of attempts that are tested, J p_ok, sessions
def price(fm, T, N, la, keys, P, check="sample", n=10**9, m0=1.0, sets=0, wide=0.0, stock=False, ratio=1.25, per=0, bits=130, filters=FILTERS[:1], admit=(.987,), top=4, lim=8.05, only=None, fine=0, g=0, th=None, cost=None, split=False, tails=tails, byte=1.0, picks=None, orders=None, lever=None):
    """The best row for 2^la attempts of each party. keys: pairs of widths with the bits that may be lost. check: sample, none or true (the true tail, no theorem).
    A response costs D attempts, the mean count over ratio. With per > 0 there is no credit, and a session gives at most per responses. wide: the variance of the whole key over that of a hard part.
    The search reads Omega on rounded weights. With only, a shape, and fine, a value of chi, it reads 600 pairs on the shape's own weights."""
    f = F[fm]; k, l, low = f["k"], f["l"], 1 + (g - (N - T + 1) if g else 0); g = g or N - T + 1; sets = sets or comb(N - 1, T - 1); resp, fixed, th = 32*l*(20 if g > 1 else 19), 224 + 32*(T - 1)*(g > 1), float(check != "none" and not stock) if th is None else th; cand, best, near = [], None, 0
    shapes, hint_rate, allowed, named, jp, schedule = lever or PLAIN
    zs, room, lu, hs = ((1.3, 1.9) if stock else (1.0, 1.6)), 1, 0, (1,)
    if g > 1: zs, room, lu, hs = [round(u + .01*(u*u - 1), 2) for q in (.15, .04) for u in [-ndtri(q/(N*sets))]], 1.5, ceil(log2(g*sets)), tuple(sorted({low, min(low + 1, T, g), min(T, g)}))
    if check == "none": zs = (0,)
    if split: hs = tuple(range(low, min(T, g) + 1))
    if picks: allowed = lambda lm: allow(lm, low, picks)
    def shift(x, pr, fl):
        e1, e2 = 256*l*(pr[0]/x["s1"])**2, x["tot"]*pr[1]**2; w1 = e1/(e1 + e2); w2 = 1 - w1
        return sqrt((f["tau"] - fl[0])*T*m0*(e1 + e2)), sqrt(spread(fm, fl)*(w1*w1/l + w2*w2*x["rows"])/128 + w2*w2*x["sv"]), sqrt((f["kurt"] if stock else 2)*(w1*w1/(256*l) + w2*w2*x["rows"]/256)), w1
    rate = lambda x, pr, fl, pk, ad=1: hint_rate(fm, x, fl, pk, round(sqrt(f["tau"]*wide)*pr[1], -2), ad)*box(fm, x["s1"], sqrt(f["tau"]*wide)*pr[0]) - .005
    def tail(x, w1, fl, ad, lift):
        o = [(c, round(v[int(ad*len(v)) - 1] + th*c*lift + .2, 1)) for c, v in (omegas(fm, w1, (x["sa"]/x["sb"])**2, (x["sa"]/x["sr"])**2, x["m"], fl, th, 600, fine) if fine else omegas(fm, round(w1*25)/25, round(2*(x["sa"]/x["sb"])**2)/2, round(20*min(1, (x["sa"]/x["sr"])**2))/20, x["m"], fl, th))]
        return min(o, key=lambda y: (y[1] + (90 if check != "none" else (bits + lu + 12)*LN2))/y[0])
    for x0, s1, (pr, L) in product(shapes(fm, T), range(97000, 148001, 3000), keys):
        x = dict(x0, s1=s1, b=x0["b"]*byte); nu, sd, sk, w1 = shift(x, pr, filters[0])
        if only and only != (s1, x["sa"], x["sb"], x["sr"], x["m"]): continue
        lm = (6.6 if L < 5 else 5.8)*nu*(1 + 1.8*sd + .5*sk + (.3 + 1.2*sqrt(x["sv"])*x["sa"]/x["sb"] if check == "none" else .1*(g > 1))); c = rate(x, pr, filters[0], allowed(lm))
        if c > .3: cand.append((log(1.3*x["b"]*exp(T*lm)/x["ok"]/c + resp/c), pr, L, x))
    cand.sort(key=lambda v: v[0]); seen = {}
    for v in cand: seen.setdefault(v[3]["m"] if check == "none" else 0, []).append(v)
    for _, pr, L, x in sorted([v for y in seen.values() for v in y[:top if len(seen) == 1 else 2]], key=lambda v: v[0])[:top + 2*(check == "none")]:
        for z, fl, ad in product(zs, filters, admit):
            nu, sd, sk, w1 = shift(x, pr, fl); pp = 1 if check == "none" else all_pass(z, sk, .28*sd, room, N*sets, not stock) if g > 1 else passing(z, sk, .28*sd); left = L + log2(pp) - .0125 - g*2.0**(la - 68)/LN2
            if left < .1: continue
            chi, om = tail(x, w1, fl, ad, z*sk); pk, tried = PICKS[0], []
            while pk not in tried:
                c, Qa, live = rate(x, pr, fl, pk, ad), 2.0**la*g, x["ok"]*named(fm, fl, ad, pk); pool = jp*pk[1]/pk[0]; lp = ceil(log2(Qa*jp*pk[1])); over, rel, top_ = 1.3, 1/c, 12
                at = (check, bits, round(1 + z*sk + room*.28*sd, 3), round(sd, 4), n*(check == "sample"), chi, om, lp, ad, lu); lv = {h: tails(*at[:-1], union(N, T, g, h) if split else lu) for h in hs}
                for it in range(4):
                    base = lambda lm: exp(T*lm)/(live*c); lm, info = least_m(nu, lambda lm: Qa*(top_ if per else ratio*rel)/(over*base(lm)), Qa*pool, left, lv, P, cost, near, orders)
                    if T*lm > 16: break
                    near = lm/nu; s = schedule(live*exp(-T*lm), c, per or 4, x["b"], resp, fixed, lim, 1); over, rel, top_ = s[2]/base(lm), s[3], s[5]*s[6]
                else:
                    D = s[4]/s[5] if per else max(1, int(s[2]/(ratio*s[3])))
                    for it in range(3):      # with D fixed, Q is Q_a / D
                        lm, info = least_m(nu, lambda lm: Qa/D, Qa*pool, left, lv, P, cost, near, orders); s = schedule(live*exp(-T*lm), c, per or 4, x["b"], resp, fixed, lim, 1)
                        if (s[4]/s[5] if per else s[2]/(ratio*s[3])) >= D: break
                        D = s[4]/s[5] if per else max(1, int(s[2]/(ratio*s[3])))
                    if allowed(lm)[2] >= pk[2] and (best is None or s[0] < best["kB"]*1e3):
                        best = dict(x, fm=fm, T=T, N=N, la=la, kB=s[0]/1e3, down=s[6]*((x["b"] + 2.1)*s[4] + T*224 + fixed - 24)/1e3, rounds=s[1], attempts=s[2], K=s[4], ask=s[5], rel=s[3], sessions=s[6], D=D, lm=lm, nu=nu, sd=sd, L=L, P=P, pp=pp, a=info[1], R=info[2], g0=info[3],
                                    pick=pk[:2], chi=chi, om=om, z=z, c=c, pair=pr, w1=w1, filt=fl, admit=ad, live=live, G=most(fit_pool(fm, *fl)[1], pk[1]), check=check, n=n*(check == "sample"), lu=lu, bits=bits, m0=m0, at=at, stock=stock, g=g, low=low, th=th, split=split)
                tried.append(pk); pk = allowed(lm) if lm < 50 else pk
    return best
