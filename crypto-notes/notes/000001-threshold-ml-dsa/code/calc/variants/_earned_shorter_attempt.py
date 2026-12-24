"""Levers on the bytes of an attempt and on the count of attempts, as hooks of _earned_nearer.py: coded grids, a pick that ranks by admission, more offsets, fixed coefficients and top bits sent late."""
from functools import lru_cache
from itertools import product
from math import comb, exp, hypot, log, log2, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr

import _rime_earned as RE
import _rime_levers as RL
from _rime_capped import G2, NS, _G, _blur, _d, rip, schedule

# ---- grids whose parities lie in a binary code: for each code of the parities, its length, the bits that it saves and the weights of its dual ----
def hamming(n): return lambda a, b: ((a + b)**n + (a - b)**n + (2*n - 2)*(a*a - b*b)**(n//2))/(2*n)
listed = lambda n, w: lambda a, b: sum(c*a**(n - i)*b**i for i, c in w.items())
CODES = {"none": (1, 0, lambda a, b: a), **{"RM(1,%d)" % m: (2**m, 2**m - m - 1, hamming(2**m)) for m in range(3, 8)},
         "RM(2,5)": (32, 16, listed(32, {0: 1, 8: 620, 12: 13888, 16: 36518, 20: 13888, 24: 620, 32: 1})), "Golay": (24, 12, listed(24, {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}))}
def ripple(v, steps, code):
    """The logarithm of the bound on the normaliser over its mean, for one place."""
    x, (n, _, w) = 2*pi**2*v*(steps/(2*G2))**2, CODES[code]
    return log(w(sum(exp(-x*j*j) for j in range(-6, 7)), sum(exp(-x*(j + .5)**2) for j in range(-6, 6))))/n
def grid(v, places, room, codes, odd=False):
    """The cheapest grid within the room: bits for a place, steps, code, ripple."""
    return min((log2(16*s) - CODES[c][1]/CODES[c][0], s, c, r) for c in codes for s in NS if (c == "none" or odd or s % 2 == 0) and s < 200 for r in [ripple(v, s, c)] if places*r <= room)
ideal = lambda v, c, room: log2(16*brentq(lambda s: ripple(v, s, c) - room, 8, 200)) - CODES[c][1]/CODES[c][0]
# ---- hints, where scores and gains may read half of the index ----
@lru_cache(None)
def hints(fm, sa, sb, f, n, extra, lnj, half):
    s0 = sqrt(RE.F[fm]["tau"]*2**26/12); H = lambda s: ndtr(-_d/np.hypot(s, s0)) + ndtr(-(2*G2 - _d)/np.hypot(s, s0))
    pa, pb = _blur(H(sa), half), _blur(H(sb), sqrt(sa*sa - sb*sb + half*half)); order = np.argsort(pb - pa); w = np.ones(_G)
    for _ in range(5):
        j = int(np.searchsorted(np.cumsum(w[order])/_G, f)); inn = np.zeros(_G, bool); inn[order[:j]] = True
        V = np.where(inn, pb, pa); S = np.where(inn, pb + (pa - pb)[order[min(j, _G - 1)]], pa); tilt = lambda t: (lambda u: u/u.mean())(np.exp(-t*(S - S.min())))
        w = tilt(brentq(lambda t: (tilt(t)*np.log(tilt(t))).mean()*n - (lnj - log(4*pi*lnj)/2 + .577), 0, 60, xtol=1e-4))
    mu = n*(w*V).mean() + extra + .6; var = n*(w*(V - V*V)).mean() + n*((w*V*V).mean() - (w*V).mean()**2)*.35 + extra
    return float(ndtr((RE.F[fm]["om"] + .5 - mu)/sqrt(var)))
# ---- picks ----
@lru_cache(None)
def gain(k, g):
    """Minus the mean of the least k among g normal values."""
    top = lambda i: quad(lambda x: x*g*comb(g - 1, i)*ndtr(x)**(g - 1 - i)*ndtr(-x)**i*exp(-x*x/2)/sqrt(2*pi), -9, 9)[0]
    return sum(top(i) for i in range(g - k))/k if k < g else 0.0
def ranked(k, g, ad):
    """With pairs that are not admitted ranked last: the chance that the pick is admitted, and the mean gain on hints given this."""
    w = [(comb(g, j)*(1 - ad)**j*ad**(g - j)*min(1, (g - j)/k), gain(min(k, g - j), g - j)) for j in range(g)]; p = sum(a for a, _ in w); return p, sum(a*e for a, e in w)/p
share = lambda fm, fl: RE.fit_pool(fm, *fl)[1]*((RE.F[fm]["tau"] - 1)/510 if fl[0] > 1 else 1)      # fit values among all, for one or two fixed coefficients
MORE = {**RE.MORE, (2, 4.5, 1.0): (.2, .3), (2, 5.0, 1.05): (.1, .2), (2, 6.0, 1.1): (.05, .1)}
def lever(codes=("none",), draws=8, lnj=16, jp=4.0, rank=False, picks=RE.PICKS, late=False, low=1, sessions=schedule, at=None, full=False, odd=False):
    """late: top bits follow in a round ahead of the message, for attempts that all kept. low: the least number of honest signers, which the bound on a pick reads. at: one shape. full: the proof counts jp, and offsets are found as at 4. odd: coded grids may take an odd number of steps, where scores read whole indices."""
    @lru_cache(None)
    def shapes(fm, T):
        k = RE.F[fm]["k"]; n = 256*(k - 1); pub = []
        for sa, sb, m, sr in [at] if at else product(range(28000, 54001, 2000), range(12000, 25001, 1000), (20, 27, 34, 41, 48, 55), (55000, 65000)):
            if sa < 1.3*sb or (ph := RE.fits(fm, sa, sb, sr, m)) < .35: continue
            w0, n0, c0, r0 = grid(sr*sr/T, 256, .25, codes, odd); kd = exp(256*r0); wa, na, ca, ra = grid(sa*sa/T, n, log(draws/kd), codes, odd); b1 = n*wa/8 + 32*w0; b2, ok, n2, nd = RL.step(T, na, sa, sb, sb, 0, m*(k - 1), b1)
            keep = exp(-T*m*(k - 1)*rip(sb*sb*(sa*sa - sb*sb)/(sa*sa)/T, n2)); b = b1 + b2 - late*128*k*(1 - keep*(1 - exp(-jp)))
            row = np.array([256/sr**2] + [(256 - m)/sa**2 + m/sb**2]*(k - 1)); tot = row.sum(); sv = 2*(k - 1)*((256 - m)*(1/sa**2 - row[1]/256)**2 + m*(1/sb**2 - row[1]/256)**2)/tot**2
            pub.append((tot*(1 + 1.3*sqrt(sv)), -ph*ok/b, dict(sa=sa, sb=sb, sr=sr, m=m, b=b, ok=ok, grid=(na, n2//na, nd, n0), codes=(ca, c0), half=G2//na*(ca != "none" and na % 2 == 0), tot=tot, rows=((row/tot)**2).sum(), sv=sv, draws=kd*exp(n*ra))))
        out = {}
        for _, v, x in sorted(pub, key=lambda y: y[:2]):
            if -v > out.get(x["m"], [(0,)])[-1][0]: out.setdefault(x["m"], []).append((-v, x))
        return [x for y in out.values() for _, x in y]
    def rate(fm, x, fl, pk, key, ad):
        w = RE.F[fm]["wider"]; extra = round(512*ndtr(-G2/sqrt(57000**2 + x["sr"]**2 + key*key)) + MORE[fl][pk[1] > 1], 2)
        return RL.picked(hints(fm, round(w*hypot(x["sa"], key)), round(w*hypot(x["sb"], key)), x["m"]/256, 256*(RE.F[fm]["k"] - 1), extra, lnj*log(2), x["half"]), ranked(*pk[:2], ad)[1] if rank else pk[2])
    allowed = lambda lm: max((x for x in picks if x[0] == x[1] or exp(low*lm) >= x[1]/x[0] and x[0]*(exp(low*lm) - 1) - 1 > .04), key=lambda x: x[2])
    def named(fm, fl, ad, pk):
        from scipy.stats import binom
        short = binom.cdf(pk[1] - 1, RE.most(share(fm, fl), pk[1]), share(fm, fl)) if fl[0] > 1 or pk[1] > 10 else 0
        return (ranked(*pk[:2], ad)[0] if rank else ad)*(1 - exp(-(4 if full else jp)))*(1 - short)
    return shapes, rate, allowed, named, jp, sessions
WIDER = RE.PICKS + [(k, g, gain(k, g)) for k, g in ((5, 6), (6, 7), (9, 11), (10, 13), (9, 10), (13, 16), (2, 3), (5, 8), (1, 2))]
def climb(price, start, opts, **kw):
    """The best row near a start (first, coarse, fine and wide widths, places), by steps in one value, or in the coarse or the fine width together with the places, with Omega on each shape's own weights."""
    seen = {}
    def at(x):
        if x not in seen: s1, sa, sb, sr, m = x; seen[x] = price(lever=lever(at=(sa, sb, m, sr), **opts), only=x, fine=190, **kw) or {"kB": 1e9}
        return seen[x]["kB"]
    x, moved = start, True
    while moved:
        moved = False
        for i, j, d, e in ((0, 0, 3000, 0), (1, 1, 1000, 0), (2, 2, 1000, 0), (4, 4, 7, 0), (3, 3, 10000, 0), (1, 4, 2000, 7), (2, 4, 1000, 7)):
            for sign in (1, -1):
                y = list(x); y[i] += sign*d; y[j] += sign*e; y = tuple(y)
                if 55000 <= y[3] <= 65000 and at(y) < at(x): x, moved = y, True
    return seen[x]
