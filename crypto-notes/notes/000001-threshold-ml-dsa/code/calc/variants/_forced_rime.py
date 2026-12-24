"""The search of _earned_nearer.py on cells: nonces on the integers, images rounded to cells under public shifts, one response a session, with heads and reviews in the bytes."""
from functools import lru_cache
from itertools import product
from math import ceil, comb, exp, hypot, log, log2, sqrt

import numpy as np
from scipy.special import ndtr, ndtri
from scipy.stats import binom

import _earned_nearer as NR
import _earned_shorter_attempt as SA
import _forced_relation as FL
import _rime_earned as RE
import _rime_levers as RL
from _rime_capped import G2, LN2

CELL, ZETA = 2*G2, .14
SIG, LONG, TERM = 690, 4627, 16      # a one-time signature with its part of the tree, a signature of ML-DSA-87, sessions of a term
# ---- what the relation gives ----
@lru_cache(None)
def _reply(refusals, disputes, m, K, T): return 1e3*FL.size(refusals, disputes, m, K, T)[1] + disputes*SIG if refusals + disputes else 0.0
def proof(refusals, disputes, m=41, K=78, T=17):
    """Bytes of one reply to a review, between whole counts of refusals on a line."""
    lo = int(refusals); K = 2**ceil(log2(max(K, 2)))
    return (1 + lo - refusals)*_reply(lo, disputes, m, K, T) + (refusals - lo)*_reply(lo + 1, disputes, m, K, T)
def relation(r): return FL.figures(_row(r["T"], *[r[x] for x in ("s1", "sr", "sa", "sb", "m", "m0")], round(1024*exp(r["lm"]))/1024 - 1e-9, nu_one(r), pairs(r)))
@lru_cache(None)
def _row(T, s1, sw, sa, sb, m, m0, M, nu1, pairs): return FL.Row(T, s1, sw, sa, sb, m, m0, M, nu1, 4.5, pairs=pairs)
# ---- shapes ----
dith = lambda T, n: sqrt(T/12)*CELL/n      # the deviation of T rounding errors on cells of 2 gamma2 / n
def digits(T, sa, sb, na, nb, count, aim=1e-3):
    """The modulus of digits at which the subgaussian bound on a wrap is the aim, beside T - 1 cheaters inside their distance, and the honest chance of no wrap."""
    v = sa*sa - sb*sb + dith(T, na)**2; z = sqrt(2*log(2*count/aim)); nd = ceil(2*(z*sqrt(v + 3*dith(T, nb)**2) + (T - 1)*.012*sqrt((sa*sa - sb*sb)/T))*nb/CELL) + 1
    return nd, (1 - 2*ndtr(-nd*CELL/nb/2/sqrt(v + 2*dith(T, nb)**2)))**count
def extra(x, key, more): return round(512*ndtr(-G2/sqrt(57000**2 + x["hr"]**2 + key*key)) + more, 2)
def fit(fm, x, key=0, more=0, lnj=16):
    w = RE.F[fm]["wider"]; return SA.hints(fm, round(w*hypot(x["ha"], key), -1), round(w*hypot(x["hb"], key), -1), x["m"]/256, 256*(RE.F[fm]["k"] - 1), extra(x, key, more), lnj*log(2), 0)
@lru_cache(None)
def shape(fm, T, sa, sb, m, sr, lnj=16, key=6000):
    """The grids with the most passes for a byte. sa, sb and sr hide the key, and the hints read them with the rounding errors added."""
    k = RE.F[fm]["k"]; n, top = 256*(k - 1), (0,)
    for na, r2, n0 in product((32, 33, 44, 48, 62, 64, 66, 88, 93, 96), (2, 4, 6), (16, 22, 24, 31, 32, 44, 48)):
        if CELL % (na*r2): continue
        x = dict(ha=hypot(sa, dith(T, na)), hb=hypot(sb, dith(T, na*r2)), hr=hypot(sr, dith(T, n0)), m=m); nd, ok = digits(T, sa, sb, na, na*r2, m*(k - 1))
        b = n*log2(16*na)/8 + 32*log2(16*n0) + m*(k - 1)*log2(nd)/8; v = fit(fm, x, key, 0, lnj)*ok/b
        if v > top[0]: top = (v, dict(x, b=b, ok=ok, grid=(na, r2, nd, n0)))
    row = np.array([256/sr**2] + [(256 - m)/sa**2 + m/sb**2]*(k - 1)); tot = row.sum(); sv = 2*(k - 1)*((256 - m)*(1/sa**2 - row[1]/256)**2 + m*(1/sb**2 - row[1]/256)**2)/tot**2
    return dict(top[1], sa=sa, sb=sb, sr=sr, tot=tot, rows=((row/tot)**2).sum(), sv=sv, draws=1)
long_cell = lambda x: (1 + x["grid"][0]/(16*CELL))**1792      # low indices are uniform within this factor
# ---- sessions: one response, in the order of the attempts ----
def session(p, c, K, T, live):
    """For the chance p that an attempt is live and all flag it, and the chance c that a release signs: sessions, releases, failed sessions, the share of misses among them, and the due refusals of an empty session and of a miss."""
    any_ = 1 - (1 - p)**K; s = 1/(any_*c); q = (live - p)/(1 - p); before = ((1 - p)/p - K*(1 - p)**K/any_)*q
    return s, s*any_, s - 1, any_*(1 - c)/(1 - any_*c), K*q, before
def reviews(p, c, K, T, live, batch=1, alpha=1.0, m=41, cover=None):
    """Bytes of reviews for a signature, at the mean count of refusals for each count of disputes. cover: the mean size of a proof where a greedy cover names the refusers."""
    s, rel, failed, miss, empty, before = session(p, c, K, T, live); out = 0
    for d in range(batch + 1):
        due = alpha*((batch - d)*empty + d*before); out += binom.pmf(d, batch, miss)*(cover(due, d) if cover else proof(due/T, d, m, K, T))
    return failed/batch*out
def plain(p, c, K, T, live, att, resp):
    """Bytes sent and received for a signature with no review: the base's fields and roots, then heads, orders, notice, join and term."""
    s, rel = session(p, c, K, T, live)[:2]; tags = 32*(T - 1)
    up = (s*(att*K + K/8 + 224 + tags + 3*64) + rel*resp, s*(7*SIG + (LONG + 24)/TERM) + rel*SIG + SIG)
    down = (s*((att + 2.1)*K + 224*T + tags + 3*32 + 2*64), s*(8*SIG + (LONG + 120)/TERM) + rel*(SIG + 2) + 64 + (s - 1)*(32 + 2*K/T))
    return up, down
def sessions(T, batch, alpha, m):
    def schedule(p, c, most, att, resp, fixed, lim, turn):
        out = []
        for K in sorted({max(1, round(x/p)) for x in np.arange(.1, 2.0, .025)}):
            s, rel = session(p, c, K, T, .94)[:2]
            if 2*s + rel <= lim: out.append((sum(plain(p, c, K, T, .94, att, resp)[0]) + (reviews(p, c, K, T, .94, batch, alpha, m) if batch else 0), 2*s + rel, s*K, rel, K, 1, s))
        return min(out)
    return schedule
def lever(at, T, fm=87, lnj=16, picks=None, rank=False, low=1, batch=8, alpha=1.0):
    x = shape(fm, T, *at, lnj); base = SA.lever(lnj=lnj, rank=rank, picks=picks or RE.PICKS[:1], low=low)
    rate = lambda fm, x, fl, pk, key, ad: RL.picked(fit(fm, x, key, RE.MORE[fl][pk[1] > 1], lnj), SA.ranked(*pk[:2], ad)[1] if rank else pk[2])
    return (lambda fm, T: [x]), rate, base[2], base[3], 4*long_cell(x), sessions(T, batch, alpha, x["m"])
def climb(price, start, T, opts, chi=190, **kw):
    """The best row near a start (first, coarse, fine and wide widths, places), by steps in one or two values, on rounded weights, and then on the shape's own weights."""
    seen = {}
    def at(x, fine=0):
        if (x, fine) not in seen: s1, sa, sb, sr, m = x; seen[x, fine] = price(lever=lever((sa, sb, m, sr), T, **opts), only=x, fine=fine, per=1, ratio=0, **kw) or {"kB": 1e9}
        return seen[x, fine]["kB"]
    x, moved = start, True
    while moved:
        moved = False
        for i, j, d, e in ((0, 0, 3000, 0), (1, 1, 1000, 0), (2, 2, 1000, 0), (4, 4, 7, 0), (3, 3, 5000, 0), (1, 4, 2000, 7), (2, 4, 1000, 7), (1, 2, 2000, 1000)):
            for sign in (1, -1):
                y = list(x); y[i] += sign*d; y[j] += sign*e*(i != j); y = tuple(y)
                if 45000 <= y[3] <= 70000 and at(y) < at(x) - .05: x, moved = y, True
    top = sorted((y for y, f in seen if not f), key=at)[:4]
    return min((seen[y, c] for y in top for c in [seen[y, 0]["chi"]] if at(y, c)), key=lambda r: r["kB"])
# ---- a row by the formulas of the theorems ----
def exact(r, la=44, jp=None, D=None, draw=-59, eps=(-1500, -20), shift=2e-5, orders=None):
    """As exact() of _rime_earned.py at Q = Q_a / K, with J p_ok times the factor of the long cell."""
    from mpmath import mp, mpf
    from _rime_capped_bound import costs, two
    jp, D = jp or 4*long_cell(r), D or r["K"]; g, (kp, gp), bits = r["N"] - r["T"] + 1, r["pick"], r["bits"] + r["lu"]; Qa = two(la)*g; chi, om, (x, _, _) = r["chi"], r["om"], RE.tails(*r["at"]); x = list(x[:-1])
    x.append(max(x[-1], (om + (bits + 128)*LN2 + log(Qa*jp*gp))/chi)); far = lambda v: mp.ln2 + om - chi*mpf(v); p = [mp.exp(min(0, far(v) + bits*mp.ln2)) for v in x[:-1]]; last = mp.exp(far(x[-1]))
    x = [(sqrt(v) + shift/r["nu"])**2 for v in x]      # the rest is rounded
    hs = range(1, min(r["T"], g) + 1); _, a, R, g0 = RE.nats(r["nu"], r["lm"], float(Qa/D), float(Qa)*jp*gp/kp, (np.array(x), 0, np.array(p, float)), r["P"], orders or RE.ORD, hs)
    lm, e1 = mpf(r["lm"]), two(eps[0]); M, en = mp.exp(lm), (1 + two(eps[1]))/(1 - e1); c = [costs(mpf(r["nu"])**2*v, lm, a, en, e1, two(-57)) for v in x]; worst = 0
    for h in hs:
        psi = [(1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(y - g0, 0)) - 1 for _, f, y in c]; worst = max(worst, (psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p))))/(h*R))
    ls = float(Qa*two(draw)); lam = float((Qa/D*g0 + (1 + two(-72))*Qa*jp*gp/kp*worst)/(a*mp.ln2)) + (ls + 2**-13)/LN2; inv = 1/(a*(1 - 1/R)) + 2**-14
    key = float(mp.log(len(x)*two(-r["bits"]) + 2*jp*Qa*gp*two(bits)*last, 2)); flip = RL.flip(r["lm"], r["pick"])
    return dict(mlwe=lam + r["P"]*inv, st=lam + RE.ST[r["fm"]]*inv + flip, a=a, R=R, g0=log2(g0/a), nuz=r["nu"]*sqrt(x[-1]), clip=float(c[-1][0]), key=key)
# ---- progress ----
def summed(key, T, f, pair):
    """The variance of the sum of the rests of f members of a set of T, over the squared width of the key, in the worse part."""
    w, out = key.weights(T), 0
    for rho in pair:
        tot = 0
        for (z, j), count, _ in key.terms(T)[1]:
            a = float(key.steps(z, rho))/1024/rho**2*float(w[z, j])**2
            tot += a*(f*count if j == 1 else sum(u*u*comb(f, u)*comb(T - f, j - u) for u in range(1, j + 1))*comb(key.n - T, z - j))
        out = max(out, tot)
    return out
pairs = lambda r: ceil(log2(r["N"]*comb(r["N"] - 1, r["T"] - 1)))
def nu_one(r, bits=100, la=44):
    """The bound on the shift in reviews: attempts, offsets, all pairs of a party and a set, and the mean over keys multiply to 2^-bits, with room for the rounded rest."""
    return ceil(1e4*(r["nu"]*sqrt((r["om"] + (1 + bits + la + log2(4*long_cell(r)) + pairs(r))*LN2)/r["chi"]) + 2e-5))/1e4
def wrap(r, f, g):
    """The bound on a wrap of the summed digits beside f cheaters: normal noise, uniform places in coarse cells and two-valued steps on fine cells, less the cheaters' distance."""
    T, (L, L1, L2, _) = r["T"], r["grid"]; da, db, v = CELL//L, CELL//(L*L1), (r["sa"]**2 - r["sb"]**2)/T; room = db*((L2 - 1)//2) - T - (f*g["d1"] + sqrt(f)*g["d2"])*sqrt(v)
    return 14*r["m"]*exp(-room*room/(2*T*(v + (da + 1)**2/12 + db*db/4)))
def progress(r, f, mc, g, x=None, live=None, tilt=0.0):
    """The progress figures beside f cheaters in a set. mc: the variance of their summed rests. g: the figures of the relation. tilt: a further loss on the chance that a cheater cannot refuse."""
    T, K, M = r["T"], r["K"], exp(r["lm"]); h = T - f; x = x or 1 - r["c"]; n1 = g["nu"]; pl = live or r["live"]/r["ok"]; p = pl*M**-T; low, high = g["minus"] + tilt, g["plus"]
    lo, hi = (pl - 1e-4 - f*g["kappa"] - h*2**-15)*M**-T*exp(-f*low - h*nu_one(r)**2/2), (pl + 1e-4)*M**-T*exp(f*high); dv, dd = (f*(n1 + 2e-5) + sqrt(mc/r["m0"])*nu_one(r))/sqrt(T*(1 - ZETA)), (f*g["d1"] + sqrt(f)*g["d2"])/sqrt(h*(1 - ZETA))
    x1 = float(ndtr(ndtri(x) + dv + dd)) + wrap(r, f, g); x0 = (1 - lo)**K; bar = x0 + (1 - x0)*hi/lo*x1 + K*(1e-9 + f*(6e-5 + 1.01*g["eps"]))*hi + 22*f*2**-21.4 + 1e-6; calm = 1 - (1 - (1 - p)**K)*(1 - x)
    return dict(lo=lo/p, hi=hi/p, dv=dv, dd=dd, x1=x1, x0=x0, bar=bar, calm=calm, over=(1 - calm)/(1 - bar), miss=(1 - x0)*hi/lo*x1/bar, w=wrap(r, f, g), low=low, high=high)
