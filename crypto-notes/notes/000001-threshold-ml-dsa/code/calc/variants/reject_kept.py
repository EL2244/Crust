"""Numbers of proofs/lower-bounds/reject-kept.md: pieces that signers open when pieces are kept and moved.

Run:  python3 reject_kept.py              prints the figures and checks each against the text
      python3 reject_kept.py --controls   takes a shift that is a tenth shorter, or moves a bar to the wrong side; each check must then fail
The model, hard pairs, widths and refusals of the verifier are those of reject_talk.py. Any 17 of 25 put the root of 2.21 on the shift (a sketch), and the bound takes 2.2.
Ideal in the runs: a flat spectrum, real multiples of the shift and, for runs with moves, orthogonal shifts of different challenges. The rule that repairs keeps is in _reject_kept_repair.py.
"""
import sys
from functools import lru_cache
from math import ceil, comb, erfc, exp, expm1, floor, log, log1p, pi, sqrt

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import log_ndtr, ndtr

CONTROLS = "--controls" in sys.argv
T, N1, N2, TAU, B, BYTES = 17, 1280, 1536, 49, 524091, 750
failed, count = [], 0
def check(name, holds, shown):
    global count
    count += 1; print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds: failed.append(name)

curve = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
pts = [(exp(log(p[0])*(1 - u/50) + log(q[0])*u/50), exp(log(p[1])*(1 - u/50) + log(q[1])*u/50)) for p, q in zip(curve, curve[1:]) for u in range(51)]
def shift(first, second):
    """The squared lengths of the shortest hard shift in both parts, and the discount Gamma."""
    one, two = min(((TAU*N1*r1**2/first**2, TAU*N2*r2**2/second**2) for r2, r1 in pts), key=sum); w = one/(one + two), two/(one + two)
    k = .81 if CONTROLS else 1
    return k*one, k*two, (1 - 2*TAU*w[0]/5/256)**w[0]*(1 - 2*TAU*w[1]/6/256)**w[1]
def signs(first, second=None):
    """The chance that the verifier takes z, and with a second width that 55 hints suffice, with no steering."""
    out = (1 - erfc(B/first/sqrt(2)))**N1
    if second:
        p = sqrt(2/pi)*sqrt(second**2 + TAU*2**26/12)/(2*261888); out *= sum(comb(N2, i)*p**i*(1 - p)**(N2 - i) for i in range(56))
    return out

# ---- Proposition 2: the chance that one step loses its piece ----
TS, S = np.concatenate([[0], np.geomspace(1e-4, 4, 60)]), np.linspace(-3, 0, 1201)
U = np.concatenate([np.geomspace(.002, .5, 40), 1 - np.geomspace(.5, .001, 40)[1:], [1]])      # the rate of a yes over its largest value
def least_m(lam, t):
    """m(t): the least node of a grid, refined between its neighbours."""
    f = lambda s: np.exp(-s*s/2)*np.cosh(lam*s + t); j = int(f(S).argmin())
    return min(f(S[j]), minimize_scalar(f, bounds=(S[max(j - 1, 0)], S[min(j + 1, len(S) - 1)]), method="bounded", options=dict(xatol=1e-10)).fun)*(1 - 1e-12)
@lru_cache(None)
def table(k):
    lam = exp(-k*k/2 - log(2*pi)/2 - log_ndtr(-k)); return lam, np.array([least_m(lam, t) if t <= 3*lam - 5.2 else 1e-30 for t in TS])      # Proposition 2 takes t up to 3 lambda - 5.2
@lru_cache(None)
def cuts(bits):
    out = []
    for k in np.arange(2.5, 12.4, .15):
        x = exp((-bits*log(2) - log_ndtr(-k))/2)
        if x < .5: lam, m = table(round(float(k), 2)); out.append((lam, (1 + x)**2, m))
    return out
@lru_cache(None)
def ends(bits):
    """lambda, the right side, and the weights of the two ends over m(t), for all cuts."""
    lam, r, m = (np.array(x) for x in zip(*cuts(bits))); return lam[:, None], r[:, None], np.stack([np.exp(TS)/(2*m), np.exp(-TS)/(2*m)], 1)
def kept(a, nu, bits):
    lam, r, w = ends(bits); both = np.stack([np.maximum(r - a*np.exp(lam*nu - nu*nu/2), 0), r - a*np.exp(-lam*nu - nu*nu/2)], 2)
    return 1 - (np.sqrt(a + np.minimum(1, (both @ w).min((0, 2)))) + 2.0**(-bits/2))**2
def loses(nu, bits, least, eta=2.0**-17):
    """Rates a of a yes, and the least chance of a loss at each, if a step errs by at most 2^-bits times the sum of both. Either this sum passes 2^-o, or the error is under 2^-(bits + o)."""
    top = min(r*exp(-lam*nu + nu*nu/2) for lam, r, _ in cuts(bits)); a = np.concatenate([np.geomspace(min(least, top/4), top/2, 40), top*U[40:]])
    return a, np.maximum(np.max([np.minimum(kept(a, nu, bits + o), 2.0**-o - a) for o in range(0, 2 + round(-log(least, 2)))], 0) - 2*eta, 0)
def chain(steps, grid, budget, places=T - 1, start=0, move=0):
    """The least R after all places, where a place turns R into (R + loss) / a. steps[i] serves i units of the variance. start and move price a challenge and a move in pieces."""
    R = np.full(budget + 1, np.inf); R[0] = start; back = []
    for _ in range(places):
        new, arg = np.full(budget + 1, np.inf), np.zeros((budget + 1, 2), int)
        for i in grid:
            a, d = steps[i]; v = (R[:budget + 1 - i, None] + d + move*(1 - a - d))/a; j = v.argmin(1); v = v[np.arange(len(j)), j]; better = v < new[i:]
            new[i:][better] = v[better]; arg[i:][better] = np.stack([np.full(len(j), i), j], 1)[better]
        R = new; back.append(arg)
    at = int(R.argmin()); best, path = R[at], []
    for arg in back[::-1]: i, j = arg[at]; path.append((i, steps[i][0][j], steps[i][1][j])); at -= i
    return best, path[::-1]
@lru_cache(None)
def free(bits, least, eta):
    """The longest shift at which a step at the least rate loses nothing, from above."""
    lo, hi = 0, 1.2
    for _ in range(30): mid = (lo + hi)/2; lo, hi = (mid, hi) if loses(mid*(1 - eta), bits, least, eta)[1][0] == 0 else (lo, mid)
    return hi
@lru_cache(None)
def least_losses(b, bits, least, eta, units=680):
    """Corollary 3: the least R after 16 places, over all orders, rates and splits of the variance. A place that loses nothing takes its real share, and the others take whole units.
    A rate between two nodes takes the right rate under R, and the loss over the rate of the left node, since this ratio rises with the rate."""
    R = np.full(units + 1, 1e30); R[0] = 0; rows = []; none = units*(b/free(bits, least, eta))**2
    for i in range(2, units//5):
        a, d = loses(min(1.2, b*sqrt(units/i))*(1 - eta), bits, least, eta); up = (1 + eta)*(np.sqrt(a) + 2.0**(-bits/2))**2 + eta; rows.append((i, 1/up[1:], d[:-1]/up[:-1]))
    for k in range(1, T):
        new = np.full(units + 1, 1e30); new[floor(k*none):] = 0
        for i, s, c in rows: new[i:] = np.minimum(new[i:], (R[:units + 1 - i, None]*s + c).min(1))
        R = new
    return R.min()
def bound(first, second, bits, factor, least=2**-8, eta=2.0**-17):
    one, two, gamma = shift(first, second); return least_losses(sqrt(gamma*factor*(one + two)/1.001), bits, least, eta)

# ---- runs on a flat spectrum ----
CAP = {64: 2000, 34: 100}      # the most steps in the life of a piece
Z = np.linspace(-5, 5, 21); W = np.exp(-Z*Z/2)/np.exp(-Z*Z/2).sum()
def lengths(one, two):
    sd = sqrt(2*one*one/N1 + 2*two*two/N2); return np.sqrt(one + two + sd*Z)
def level(nus, bits):
    """The largest level g of the plain cut at this error."""
    def err(g):
        l = -log(g); q = lambda x: ndtr(-x)
        return W @ (g*q((l - nus**2/2)/nus) - 2*sqrt(g)*np.exp(-nus**2/8)*q(l/nus) + q((l + nus**2/2)/nus))/g
    lo, hi = 1e-9, .999
    for _ in range(40): mid = sqrt(lo*hi); lo, hi = (mid, hi) if err(mid) <= 2.0**-bits else (lo, mid)
    return lo
def error(nus, a, g, f):
    """The errors of a yes and of a move back by f times the shift, each over its rate, if both chances are scaled down where they pass 1."""
    x = np.arange(-13, 13, .004)[None]; n = nus[:, None]; y, k = a*np.exp(n*x - n*n/2), g*np.exp(-f*n*x - f*f*n*n/2)
    gap = np.exp(-x*x/2)/sqrt(2*pi)*.004*np.maximum(0, 1 - (y + k)**-.5)**2
    return W @ (y*gap).sum(1)/a, (W @ (k*gap).sum(1)/g if g else 0)
def top_rate(form, nus, bits):
    """1 / M. The steps behind a released piece err by 2^-bits in all."""
    g = level(nus, bits); return level(nus, bits + (form != "turn")*(log(1/(1 - g), 2) + .05) + .6*(form in ("back", "part")))
def rule(form, nus, bits, least):
    nu, M = float(W @ nus), 1/top_rate(form, nus, bits); low = M*exp(-nu*nu); a = np.concatenate([np.geomspace(min(least, .25/M), .5/M, 40), U[40:]/M])
    if form == "turn": return a[-1:], np.ones(1)
    if form == "forward": return a[-1:], 1 - a[-1:]
    if form == "back": return a, 1 - a - np.minimum((1 - a*M)*low, (1 - a/low)/M)
    return a, 1 - a - np.sqrt((1 - a*M)*(1 - a/low))
def capped(form, a, d, cap): return a, d if form == "turn" else d/(1 - (1 - d)**cap)      # a piece is dropped after cap steps
def run(form, first, second, bits, factor, host=.5, least=1/16, units=170, start=0, move=0):
    """Pieces that 16 signers lose for one pass, the challenges, and the path. The first signer holds host times an equal share."""
    one, two, _ = shift(first, second); nus = lengths(factor*one, factor*two); own = round(host*units/T)
    R, path = chain({i: capped(form, *rule(form, nus*sqrt(units/i), bits, least), CAP[bits]) for i in range(units//85, units//6)}, range(units//85, units//6), units - own, start=start, move=move)
    return R, (1/level(nus*sqrt(units/own), bits) if own else np.inf)/np.prod([a for _, a, _ in path]), [(nus*sqrt(units/i), a, d) for i, a, d in path]

# ---- cells ----
KINDS = ("reference", 32000, 38500)
def widths(kind, value):
    """The least value over the widths that this setting leaves free; value reads the widths and the chance that the verifier signs."""
    if kind == "reference": return value(124000, 24500, 1), 124000, 24500
    both = kind == "both"; at = lambda w, s: (value(w, s, signs(w, s if both else None)), w, s)
    _, w, s = min(at(w, s) for w in range(120000, 181000, 10000) for s in (range(17000, 27000, 2000) if both else (kind,)))
    for dw, ds in ((5000, 1000), (2500, 500), (1250, 250)): _, w, s = min(at(w + i*dw, s + j*ds) for i in (-1, 0, 1) for j in ((-1, 0, 1) if both else (0,)))
    return at(w, s)
def whole(w, s, bits, factor):
    """Pieces that 16 signers open on whole attempts, beside an outside signer with half a share."""
    nus = lengths(*[factor*x for x in shift(w, s)[:2]]); return (T - 1)*level(nus*sqrt((T - 1)/(1 - .5/T)), bits)**-(T - 1)
def cell(form, kind, factor, bits, **k):
    """Opened pieces for a signature, in the mean over all 17 signers, and the widths that give it."""
    if form == "bound": f = lambda w, s, p: (bound(w, s, bits, min(factor, 2.2), **k)/p + T - 1)/T
    elif form == "whole": f = lambda w, s, p: whole(w, s, bits, factor)/p/T
    else: f = lambda w, s, p: (run(form, w, s, bits, factor, **k)[0] + (T - 1)*(form != "turn"))/p/T
    return widths(kind, f)
def pieces(form, kind, factor, bits, **k): return cell(form, kind, factor, bits, **k)[0]*BYTES/1e3      # in kB
def clipped(nu, a, g, f):
    """What the clip takes off the chances of a yes and of a keep, on a fresh piece, at a shift of one length."""
    x = np.arange(-13, 13, .004); y, k = a*np.exp(nu*x - nu*nu/2), g*np.exp(-f*nu*x - f*f*nu*nu/2); c = np.exp(-x*x/2)/sqrt(2*pi)*.004*np.maximum(0, 1 - 1/(y + k))
    return (y*c).sum(), (k*c).sum()
def lack(nu, a, g, f):
    """The larger share of the two rates that is clipped."""
    y, k = clipped(nu, a, g, f); return max(y/a, k/g if g > 1e-9 else 0)
@lru_cache(None)
def steps(form, kind, factor, bits):
    """The run of a cell: its widths, its challenges for a signature, and for each signer, the outside one first, the root of the mean squared shift, the rates of yes and keep, the multiple f,
    and the error of the steps behind a released piece over 2^-bits. The rate of a keep is that of the rule, which does not count the pieces that are dropped at the cap."""
    _, w, s = cell(form, kind, factor, bits); one, two = (factor*x for x in shift(w, s)[:2]); nus = lengths(one, two); root = lambda n: n[10]      # the middle node is the mean
    if form == "whole": n = nus*sqrt((T - 1)/(1 - .5/T)); own, path = nus*sqrt(2*T), [(n, level(n, bits), 1)]*(T - 1); many = 1/level(own, bits)/path[0][1]**(T - 1)
    else: own, (_, many, path) = nus*sqrt(170/5), run(form, w, s, bits, factor)
    out = [(root(own), level(own, bits), 0, 1, error(own, level(own, bits), 0, 1)[0]*2.0**bits)]
    for n, a, d in path:
        if form in ("turn", "whole"): out.append((root(n), a, 0, 1, error(n, a, 0, 1)[0]*2.0**bits)); continue
        rates, lost = rule(form, n, bits, 1/16); g, nu = max(1 - a - lost[rates == a][0], 0), float(W @ n); M = 1/top_rate(form, n, bits); low = M*exp(-nu*nu)
        fs = (1,) if form == "back" or g < 1e-9 or a*M >= 1 else log((1 - a/low)/(1 - a*M))/(2*log(M))*np.linspace(.7, 1.1, 17)
        e, f = min((sum(x*y for x, y in zip(error(n, a, g, f), (a, g))), f) for f in fs); out.append((root(n), a, g, f, e*(a + d)/(a*d*2.0**-bits)))
    return w, s, many/(1 if kind == "reference" else signs(w)), out
def worst(form, kind, bits):
    """Over the counted places of a run with moves at 17 of 17: the largest error, the multiples f, and D - 1 at 1.14 means after the most steps."""
    at = steps(form, kind, 1, bits)[3][1:]; return max(x[4] for x in at), [f for _, _, g, f, _ in at if g > .02], CAP[bits]*max(lack(sqrt(1.14)*nu, a, g, f) for nu, a, g, f, _ in at)
def changed(nu, a, g, f):
    """The largest change of the chance of a yes, a keep or a loss, over this chance, for squared shifts up to 1.3 means. Shifts of different challenges are taken as orthogonal, so each step meets a fresh piece."""
    return max(max(y/a, k/g if g > 1e-9 else 0, (y + k)/(1 - a - g)) for y, k in (clipped(sqrt(x)*nu, a, g, f) for x in (.7, 1, 1.14, 1.3)))
span = lambda c, n: expm1(n*(log1p(c) - log1p(-c)))      # how far n steps, each with chances within c of the rates, can move two densities apart
def off(x, p, first=124000, second=24500):
    """log2 of Chernoff's bound on the chance that the squared shift passes x means, for the spectrum p of a challenge over its mean."""
    one, two, _ = shift(first, second); w = np.array([one/5]*5 + [two/6]*6)/(one + two)/128; v = np.outer(w, p).ravel()
    return minimize_scalar(lambda t: -t*x - np.log1p(-t*v).sum(), bounds=(0, .999/v.max()), method="bounded").fun/log(2)

if __name__ == "__main__":
    TABLE = {(1, 64): ((420, 1070, 1950, 3400, 27000), (77, 170, 310, 640, 4400), (32, 67, 125, 270, 1750)), (2.21, 64): ((60000, 0, 0, 570000, 5.8e6), (4200, 0, 0, 36000, 320000), (1150, 0, 0, 9600, 80000)),
             (1, 34): ((7.3, 24, 40, 84, 480), (1.7, 8.3, 14, 33, 160), (.88, 4.8, 7.7, 20, 86))}
    print("Table 1: kB by the bound, with moves by parts, with forward moves, in turn, on whole attempts")
    for (factor, bits), rows in TABLE.items():
        for kind, printed in zip(KINDS, rows):
            got = [pieces(f, kind, factor, bits) if y else 0 for f, y in zip(("bound", "part", "forward", "turn", "whole"), printed)]
            check("17 of %d, error 2^-%d, widths %s: %s" % (17 if factor == 1 else 25, bits, kind, printed), printed[0] <= got[0] < 1.06*printed[0] and all(abs(x/y - 1) < .04 for x, y in zip(got[1:], printed[1:]) if y), ", ".join("%.4g" % x for x in got))
    R = run("turn", 124000, 24500, 64, 1, host=0)[0]*BYTES/T/1e6; check("control: tests in turn beside a first signer with no share return the 3 MB of reject-talk.md", abs(R - 2.9) < .1, "%.2f MB" % R)
    x = level(lengths(*[T*v for v in shift(124000, 24500)[:2]]), 64)**-T; check("control: the plain cut returns the 90,000 attempts of reject-talk.md", abs(x/89571 - 1) < .01, "%.0f" % x)
    x = pieces("back", "reference", 1, 64); check("moves back by the whole shift: about 1400 kB", abs(x/1400 - 1) < .04, "%.0f" % x)
    x = [run(f, 124000, 24500, 64, 1)[1] for f in ("part", "forward")]; check("challenges with moves by parts and forward: about 1.4 million and 115000", abs(x[0]/1.4e6 - 1) < .1 and abs(x[1]/115000 - 1) < .05, "%.3g, %.3g" % tuple(x))
    x = pieces("part", "reference", 1, 64, start=48/BYTES, move=7/BYTES); check("with 48 bytes for a challenge and 7 for a move, moves by parts take about 1500 kB", abs(x/1500 - 1) < .04, "%.0f" % x)
    x = [pieces("bound", "reference", 1, 64, least=a, eta=e) for a, e in ((2**-4, 2**-17), (2**-13, 2**-17), (2**-30, 2**-38))]; check("the first cell for rates from 2^-4 and 2^-13, and from 2^-30 at eta = 2^-38: 440, 0.71, 310 kB", all(p <= v < p*u for v, p, u in zip(x, (440, .71, 310), (1.08, 1.02, 1.08))), "%.0f, %.3f, %.0f" % tuple(x))
    x = pieces("bound", "both", 1, 64); check("both widths free with no steering: 4.9 MB", 4900 <= x < 5100, "%.0f" % x)
    nu = sqrt(T*sum(shift(124000, 24500)[:2])); a, d = loses(nu, 64, 2**-8); at = lambda r: float(np.interp(r, a, d/a))
    check("one step at an equal share: losses per yes 0.20, 0.32 and 0.91 at the rates 1/16, 0.3 and the largest", all(p <= v < p + .02 for v, p in zip((at(1/16), at(.3), d[-1]/a[-1]), (.20, .32, .91))), "%.3f, %.3f, %.3f at %.3f" % (at(1/16), at(.3), d[-1]/a[-1], a[-1]))
    import _reject_kept_repair as RP
    x = RP.check(sys.modules[__name__]); check("keeps that a later yes repairs: error within 2^-64, D - 1 under 2^-17, and about 370 kB, under the first cell", x[0] <= 1 and x[1] < 2**-17 and abs(x[2]/370 - 1) < .04, "error %.2f of the budget, D - 1 2^%.1f, %.0f kB, %.3g challenges" % (x[0], log(x[1], 2), x[2], x[3]))
    x = RP.check(sys.modules[__name__], 0)[0]; check("with no reserve for the keep the same nodes err by about 97 times the budget", abs(x/97 - 1) < .04, "%.0f" % x)
    bar = 2.0**-9 if CONTROLS else 1      # a shorter shift does not make the checks below fail, so a control moves their bars
    x = [worst(f, k, b) for k in KINDS for f in ("part", "back", "forward") for b in (64, 34) if f != "back" or k == "reference"]
    check("runs with moves, on all rows: the steps behind a released piece err by at most the error in all, and D - 1 stays under 2^-17 at 1.14 means", max(e for e, _, _ in x) <= bar and max(v for _, _, v in x) < bar*2**-17, ", ".join("%.2f" % e for e, _, _ in x) + "; D - 1 up to 2^%.2f; multiples %s" % (log(max(v for _, _, v in x), 2), " ".join("%.2f" % f for f in x[0][1])))
    print("The second half of (F), at 2^-64: log2 of the largest change of an outcome up to 1.3 means, and of the challenges for a signature; by parts, forward, in turn, on whole attempts")
    flat, rows = np.ones(128), []
    for (factor, bits), printed in TABLE.items():
        for kind in KINDS if bits == 64 else ():
            row = [steps(f, kind, factor, 64) for f, y in zip(("part", "forward", "turn", "whole"), printed[0][1:]) if y] + ([steps("back", kind, 1, 64)] if (factor, kind) == (1, "reference") else [])
            row = [(max(changed(*z[:4]) for z in at), many, off(1.14, flat, w, s), off(1.3, flat, w, s)) for w, s, many, at in row]; rows += row
            print("     17 of %d, widths %s: %s" % (17 if factor == 1 else 25, kind, "; ".join("%.2f, %.1f" % (log(c, 2), log(m, 2)) for c, m, _, _ in row[:4]) + ("; back %.2f, %.1f" % (log(row[4][0], 2), log(row[4][1], 2)) if row[4:] else "")))
    c, many, near, far = (max(z[i] for z in rows) for i in range(4)); n, a, *_ = steps("turn", 38500, 1, 64)[3][1]; n, l = sqrt(1.3)*n, -log(a)
    exact = a*ndtr(n/2 - l/n) - ndtr(-n/2 - l/n); loose = max(changed(*z[:4]) for z in steps("part", "reference", 1, 34)[3]), steps("part", "reference", 1, 34)[2]
    check("a step changes the chance of its outcome by under 2^-44 of itself, and not by under 2^-45; the sums on a grid meet the closed form of a plain cut", 2**-45 < c < bar*2**-44 and abs(clipped(n, a, 0, 1)[0]/exact - 1) < 1e-3, "2^%.2f; %.4f" % (log(c, 2), clipped(n, a, 0, 1)[0]/exact))
    late = lambda n: exp(-n*(1 - 2.0**-44)**T/many) + T*2.0**far      # all challenges fail with key parts under 1.3 means, or a key part lies beyond
    check("a run passes 2^32 challenges with chance under 2^-64, and gamma is under 2^-17.8 at 1.14 and 2^-72 at 1.3 means at the widths of each run; control, 2^30 challenges are too few", late(2**32) < bar*2**-64 < late(2**30) and near < -17.8 and far < -72,
          "%.3g challenges in the mean at most, 2^%.1f; 2^%.2f, 2^%.1f; 2^%.1f" % (many, log(late(2**32), 2), near, far, log(late(2**30), 2)))
    x, each, wide = 1 + span(c, 2**32), max(span(y, 50*m) for y, m, _, _ in rows), span(*loose)
    check("so 2^32 steps move the density by under 2^-11, a key part lies off G with chance under 2^-17, and on G the density is within 1.001; control, at 2^-34 this count passes 0.001 on the mean run by parts", x - 1 < 2**-11 and x*2**near/(1 - 2**far) + 2**-22 < bar*2**-17 and x/(1 - 2**near) < 1.001 < 1 + wide,
          "2^%.2f (2^%.2f on 50 times the mean length of each run), 2^%.3f, %.5f; %.4f" % (log(x - 1, 2), log(each, 2), log(x*2**near/(1 - 2**far) + 2**-22, 2), x/(1 - 2**near), wide))
    me = sys.modules[__name__]; x = RP.past(me); near, far = off(1.14, flat), off(1.3, flat); late = T*(exp(-50*(1 - x[0])**T) + exp(-52.5) + 2**far)
    meets = lambda p: (1 + p[3])*2**near/(1 - 2**far) + 2**-22 < 2**-17 and (1 + p[3])/(1 - 2**near) < 1.001 and p[4] < 2**-17
    check("keeps that a later yes repairs meet (F): up to 1.3 means the cap exists and an outcome changes by under 2^-40; a signer passes 50 times its mean steps with chance under 2^-64, and these steps keep the density within 1.001; control, 2^32 steps at the largest change do not",
          x[0] < bar*2**-40 and x[1] < 1.18 and late < 2**-64 and meets(x) and span(x[0], 2**32) > .001, "2^%.2f, cap 1 + 2^%.2f; 2^%.2f steps outside and 2^%.2f at the first counted place, 2^%.1f; 2^%.2f, D - 1 2^%.2f; 2^%.1f"
          % (log(x[0], 2), log(x[1] - 1, 2), log(x[2][0], 2), log(x[2][1], 2), log(late, 2), log(x[3], 2), log(x[4], 2), log(span(x[0], 2**32), 2)))
    x = {e: (RP.check(me, slack=2.0**-e)[0], RP.past(me, 2.0**-e)) for e in (46, 44, 42, 40)}
    check("a cap that errs by up to 2^-42 keeps the error within 2^-64 and meets (F); control, at 2^-40 the error passes the budget", all(x[e][0] <= bar and meets(x[e][1]) for e in (46, 44, 42)) and x[40][0] > 1,
          "; ".join("2^-%d: error %.2f of the budget, density 2^%.1f" % (e, y, log(z[3], 2)) for e, (y, z) in x.items()))
    v = np.geomspace(1e-3, 2.4, 400); gap = 0
    for lam, _, _ in cuts(34) + cuts(74):
        for t in TS[::6]:
            f = lambda n: np.exp(-n*n/2)*np.cosh(lam*n + t)
            for n0 in (.02, .06, .15, .4, .8, 1.2): gap = min(gap, (f(v) - f(n0) + (1 + 3*CONTROLS)*(f(n0*1.0001) - f(n0*.9999))/(.0002*n0)*n0**3/2*(v**-2 - n0**-2)).min()/f(n0))
    check("the tangent in 1/nu^2 lies under the function, at points up to 1.2 and for shifts up to 2.4 deviations", gap > -1e-6, "%.1e" % gap)
    rng = np.random.default_rng(1); P = []
    for _ in range(20):      # 400,000 challenges, of which the 60 highest peaks in each 20,000 are kept
        c = np.zeros((20000, 256)); np.put_along_axis(c, np.argsort(rng.random((20000, 256)), axis=1)[:, :TAU], rng.choice([-1., 1.], (20000, TAU)), axis=1)
        p = abs(np.fft.fft(c*np.exp(-1j*pi*np.arange(256)/256)))[:, :128]**2; p /= p.mean(1)[:, None]; P += list(p[np.argsort(-p.max(1))[:60]])
    n = lengths(*[T*v for v in shift(124000, 24500)[:2]]); g = level(n, 64); far = np.array([off(2.0, q) for q in P]); low = max(off(2.0, q) for q in p[np.argsort(-p.max(1))[60:260]])
    cut = lambda wide: log(lack(sqrt(wide)*float(W @ n), g, 0, 1), 2); x = off(1.3, np.ones(128)), off(1.14, np.ones(128)), log((2.0**far).sum() + 4e5*2.0**low, 2), np.median([off(1.3, q) for q in p[:200]]), cut(1.3), cut(2.0)
    check("gamma: under 2^-72 at 1.3 and 2^-17 at 1.14 means on a flat spectrum, under 2^-72 in sum at 2.0 means on 400,000 challenges; a cut lacks under 2^-40 at 1.3 and 2^-32 at 2.0", x[0] < -72/bar and x[1] < -17 and x[2] < -72 and x[4] < -40 and x[5] < -32, "2^%.1f, 2^%.1f, 2^%.1f (median 2^%.1f at 1.3); 2^%.1f, 2^%.1f" % x)
    x = ((1 + 2**-10)/(1 - 2**-10)**2)**T; check("D - 1 and omega at 2^-10 lower the count by 5%", abs(x - 1.05) < .005*bar, "%.3f" % x)
    M = 1.9; R = 0.0
    for i in range(1, 6): a_ = np.linspace(1e-3, 1/M, 400001); R = ((R + 1 - a_ - np.sqrt((1 - a_*M)*(1 - a_/M)))/a_).min()
    check("to first order R_i + 1 is cosh(i ln M)", abs((R + 1)/np.cosh(5*log(M)) - 1) < 1e-3*bar**2, "%.5f, %.5f" % (R + 1, np.cosh(5*log(M))))
    u = rng.standard_normal((TAU, 2816))*nu/sqrt(TAU*2816); s = u.sum(0); hat = s/np.linalg.norm(s); out = []
    for f in (.5, .07):
        for x0 in (-8, 8):
            y = rng.standard_normal(2816); y += (x0 - y @ hat)*hat
            sel = rng.random((200000, TAU)) < f; out.append(np.exp(sel @ (u @ y) - ((sel @ (u @ u.T))*sel).sum(1)/2).mean()/exp(f*np.linalg.norm(s)*x0 - f*f*(s @ s)/2))
    check("random sets of the terms act as a part of the shift at 8 deviations, within 0.3% for halves and for one term in 14", all(abs(r - 1) < .003*bar for r in out), ", ".join("%.4f" % r for r in out))
    print("\n%d of %d checks hold" % (count - len(failed), count))
    sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
