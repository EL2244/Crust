"""Figures for the bounds on rounds of local tests at 17 of 25: bits in the second round, schedules, relisting, sets that are named late and merged steps.

Run: python3 corner_prove_local_bounds.py   (a quarter to half an hour on one core, most of it in part 3)
Rows are those of the first menu of earned_nearer_menus.py. The bound on M reads the envelope of _earned_road_end.py for one signer.
"""
import json
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement, product
from math import comb, e, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, brentq, linprog, milp

import _earned_road_end as RD

checks, Q, HERE = [], 8380417, Path(__file__).resolve().parent
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
ROWS = {int(k.split("|")[2]): v for k, v in json.loads((HERE/"_earned_menus_rows.json").read_text()).items() if k.startswith("6|17|") and k.endswith("none|0.45|two")}
SIZES = (17, 18, 19, 21, 25)
# ---- 1. bits in the second round ----
def entropy(T, s1, sa, sb, sr, m, k=8, l=7, x=45.0, sc=1, m2=0):
    """H: off a chance e^-x, a piece has a mass under 2^-H on its coset. The squared length over d places lies over d - 2 sqrt(d x)."""
    h, d = lambda s: log2(s/sqrt(T)*sqrt(2*pi)), 256*(k + l)
    return 256*(l*h(s1) + h(sr)) + (k - 1)*((256 - m)*h(sa) + (m - m2)*h(sb) + m2*h(sc)) - 256*k*log2(Q) + (d - 2*np.sqrt(d*x))/2*log2(e) - 1e-3
net = lambda H, n: H - 320 - log2(n)      # theta = 320 for 2^256 candidates
def served(s, p): return log(1 - s)/log(1 - p)
down = lambda xs: " ".join("%d" % x if x < np.inf else "-" for x in xs)      # lower bounds are rounded down
print("1. size: M; H in bytes; chance pi that all others accept | kB that one signer sends beyond its images, for a first block that signs in round 2 with chance 0.5, 0.85, 0.93 | the same with the verifier's share in pi | our bytes for these responses")
for T in SIZES:
    r = ROWS[T]; M = exp(r["lm"]); H = entropy(T, r["s1"], r["sa"], r["sb"], r["sr"], r["m"]); p = (1.001/M)**(T - 1); f = lambda s, p: (served(s, p)*net(H, 4096) - 64)/8e3
    print("  %d: %.4f; %d; %.4f | %s | %s | %.0f" % (T, M, H/8, p, down(f(s, p) for s in (.5, .85, .93)), down(f(s, p*r["c"]) for s in (.5, .85, .93)), served(.93, p*r["c"])*4.48))
    if T == 17:
        print("      at M = 1.237: %s; beside a signer on the coordinator's host: %s" % (down(f(s, (1.001/1.237)**16) for s in (.5, .93)), down([f(.93, (1.001/M)**15)])))
        z = 1792*log2(r["s1"]/sqrt(T)*sqrt(2*pi*e))/8; mean = (H + sqrt(3840*45)*log2(e))/8; print("      bytes of 4,480: masks %.0f, fixed by the image %.0f, tails and heavy values %.0f" % (4480 - z, z - mean, mean - net(H, 4096)/8))
H65 = entropy(17, 32985*sqrt(17), 10672*sqrt(17), 5578*sqrt(17), 15765*sqrt(17), 34, 6, 5); p65 = (1.001/1.484)**16
print("  ML-DSA-65, row 3 of the base (17 of 17): H %d B, pi %.5f, %d kB at 0.93" % (H65/8, p65, served(.93, p65)*net(H65, 8192)/8e3))
rng = np.random.default_rng(1); n, k, p = 40, 12, .1; hit = (rng.random((200000, n)) < p)[:, :k].any(1).mean()
check("the formula: a signer that serves 12 of 40 attempts at pi = 0.1 signs with %.3f, the bound at 12 H bits is %.3f" % (hit, 1 - .9**k), abs(hit - 1 + .9**k) < .005)
hit = (rng.random((200000, n)) < p).any(1).mean(); check("control seen to fail: a signer that reads the others' bits first signs with %.3f on H bits, over the bound %.3f" % (hit, p), hit > 5*p)
x = (rng.standard_normal((20000, 3840))**2).sum(1); check("squared lengths stay over d - 2 sqrt(d x) at x = 4.6 in a share %.4f" % (x > 3840 - 2*sqrt(3840*4.6)).mean(), (x > 3840 - 2*sqrt(3840*4.6)).mean() > .99)
# ---- 2. schedules ----
AIMS = (2.15, 2.5, 3.2, 3.5, 4.0, 5.0, 8.0)
def hull(points, aims=AIMS):
    """The lower convex hull of points (rounds, cost), read at the aims and never rising."""
    pts = sorted(points); low = []
    for p in pts:
        if low and p[1] >= low[-1][1]: continue
        while len(low) > 1 and (low[-1][1] - low[-2][1])*(p[0] - low[-1][0]) >= (p[1] - low[-1][1])*(low[-1][0] - low[-2][0]): low.pop()
        low.append(p)
    x, y = np.array(low).T; return [float(np.interp(a, x, y)) if a >= x[0] else np.inf for a in aims]
print("2. attempts times p by mean rounds", AIMS, "| flags first: %s | joined: %s" % tuple(" ".join("%.2f" % x for x in hull([(2/(1 - exp(-x)) + j, x/(1 - exp(-x))) for x in np.geomspace(.01, 9, 400)])) for j in (1, 0)))
def free(p, beta, eager, lazy, mu, top=7):
    """The least cost plus mu times rounds over all schedules that reveal up to top attempts in each round, eager or not, by value iteration on the attempts that wait."""
    S = list(product(range(top + 1), repeat=2)); V = {s: 0.0 for s in S}
    for _ in range(400):
        V = {(ne, nl): mu + min(beta*(a + c) + (1 - he)*(hl*(mu + lazy) + (1 - hl)*V[a, c]) for a, c in S) + eager*ne for (ne, nl) in S for he, hl in [(1 - (1 - p)**ne, 1 - (1 - p)**nl)]}
    return V[0, 0]
def fixed(p, beta, eager, lazy, mu, top=14): return min(c + mu*r for r, c in [((2 + h - he)/h, (beta*n + eager*ne + lazy*(h - he))/h) for n in range(1, top + 1) for ne in range(n + 1) for h, he in [(1 - (1 - p)**n, 1 - (1 - p)**ne)]])
pairs = [(free(.3, 1, 1.4, 1.8, mu), fixed(.3, 1, 1.4, 1.8, mu)) for mu in (.3, 1, 3, 8)]
check("free schedules do not beat blocks: %s" % " ".join("%.3f/%.3f" % x for x in pairs), all(a >= b - 1e-6 for a, b in pairs))
x = free(.3, 1, 1.4, 1.8, 3), fixed(.3, 1, 1.4, 9.0, 3); check("control seen to fail: they beat blocks whose late call costs five times as much (%.3f, %.3f)" % x, x[0] < x[1] - .1)
# ---- 3. the class of the usual proofs at a fixed M ----
J22, SHARES, SS = log(2.0**22), 2.0**-np.arange(0, 8.1, .5), np.arange(0, 1.001, .02)
tab, bits = np.log([[RD.mean_exp(s, 1/(2*t)) for s in SS] for t in RD.TOPS]), lambda s: np.log2(Q*sqrt(17)/(s*sqrt(2*pi*e)))
def shapes(pair, P, L, **k):
    """For each shape: bytes of an attempt, H', the verifier's share, and a bound on 1 / M for each share of accepted attempts that is released."""
    f = np.array(RD.front(lnj=J22, **k)); b2 = pair[0]**2*f[:, 5] + pair[1]**2*f[:, 6]; nu, cv = np.sqrt(17*2.21*b2), f[:, 8]
    row = np.minimum(np.searchsorted(RD.TOPS, 10*np.maximum(pair[1]**2*f[:, 7], pair[0]**2*f[:, 5]/1792)/b2), len(RD.TOPS) - 1)
    by = (256*bits(f[:, 4]) + 7*((256 - f[:, 3])*bits(f[:, 1]) + (f[:, 3] - f[:, 10])*bits(f[:, 2]) + f[:, 10]*bits(f[:, 9])))/8e3
    H = np.array([net(entropy(17, *x[:5], sc=x[5], m2=x[6]), 4096)/8e3 for x in f[:, [0, 1, 2, 4, 3, 9, 10]]]); a, nubar, inv = np.geomspace(P/L, 120*P/L, 25), round(float(nu[np.argmin(6.3*17*nu - np.log(cv))]), 5), np.zeros((len(SHARES), len(f)))
    for lo, hi in zip(a, list(a[1:]) + [np.inf]):
        lam = (lo - 1)*RD.LN2*(L if hi == np.inf else (L*hi - P)/(hi - 1))
        for j, share in enumerate(SHARES):
            best = 9.0
            for x in (.002, .004, .007):
                kap, ln_a = RD.line(nubar, lo, x*9*2.0**44*share/lam); s = np.minimum(kap*nu, .999); u = (s/.02).astype(int); w = s/.02 - u
                best = np.minimum(best, 1.001*(np.exp(ln_a + (1 - w)*tab[row, u] + w*tab[row, u + 1]) + 1.001*x + 2e-6))
            inv[j] = np.maximum(inv[j], best)
    return by, H, cv, np.minimum(inv, 1)
def by_rounds(by, H, cv, inv, share_in_pi):
    keep = by/-np.log1p(-cv*inv[-1]**17) <= ((by + H)/-np.log1p(-cv*inv[0]**17) + H).min(); by, H, cv, inv = by[keep], H[keep], cv[keep], inv[:, keep]      # no other shape can be cheapest
    pts, c = [], cv if share_in_pi else 1
    for x, t in product(np.geomspace(.05, 6, 60), np.linspace(0, 1, 11)):      # 1 - h = e^-x, and t is the eager share
        h, he, best = 1 - exp(-x), 1 - exp(-x*t), -1.0
        for j, s in enumerate(SHARES):
            n = x/-np.log1p(-cv*inv[j]**17); ok = np.maximum(t if share_in_pi else x*t/-np.log1p(-inv[j]**17)/n, h/n) >= s*(1 - 1e-9) if j + 1 < len(SHARES) else True
            best = np.maximum(best, np.where(ok, (by*n + H*(x*t/-np.log1p(-c*inv[j]**16) + h - he))/h, -1.0))
        pts.append(((2 + h - he)/h, float(best.min())))
    return hull(pts)
print("3. the usual proofs, equal rests at 2.21, one M, 2^22 offsets: kB by mean rounds", AIMS, "with pi as proved | with the verifier's share in pi | M for eager attempts at the cheapest shape, and the least on the grid")
for name, pair, P, L, k in (("two bits", (.7, .45), 222.1, 2.0, {}), ("the level", (.7, .45), 222.1, 18.3, {}), ("three widths, two bits", (.7, .45), 222.1, 2.0, dict(three=True)), ("(0.6, 0.42), two bits", (.6, .42), 217.8, 2.0, {})):
    by, H, cv, inv = x = shapes(pair, P, L, **k); i = int(np.argmin((by + H*inv[0])/(cv*inv[0]**17)))
    print("  %s: %s | %s | %.3f, %.3f" % (name, down(by_rounds(*x, False)), down(by_rounds(*x, True)), 1/inv[0][i], 1/inv[0].max()), flush=True)
    if name == "two bits": far = float(np.max([np.where(cv*v**17 >= s, by/(cv*v**17), 0) for v, s in zip(inv, SHARES)], 0).clip(by/(cv*inv[-1]**17)).min())
x = RD.over_shapes((.7, .45), 222.1, 2.0, 9*2.0**44, 17*sqrt(17*2.21), sqrt(17*2.21), 10, lnj=J22)[1]
check("control: the printed bound returns %.1f kB (46), and one M with no limit on rounds gives %.1f" % (x, far), abs(x - 46.5) < 1 and abs(far/x - 1) < .05)
# ---- 4. relisting ----
def relist(loss, kinds=()):
    """Blocks are listed one round ahead. A kind is a share of the hit rate that a toss at the first test leaves, with the loss of a skip that goes with it."""
    g = np.concatenate([[0], np.geomspace(.02, 6, 90)]); kinds = [(1.0, loss), *kinds]; h = np.concatenate([1 - np.exp(-a*g) for a, _ in kinds]); loss = np.repeat([b for _, b in kinds], len(g)); g = np.tile(g, len(kinds)); pts = []
    for mu in np.geomspace(.02, 30, 40):
        V = np.zeros(len(g))
        for _ in range(300): C = h[:, None]*((loss*g)[None, :] + mu) + (1 - h[:, None])*V[None, :]; nxt = C.argmin(1); V = mu + g + C.min(1)
        i, alive, R, B = int(V.argmin()), 1.0, 1.0, 0.0
        for _ in range(400): R += alive*(1 + h[i]); B += alive*(g[i] + h[i]*(loss*g)[nxt[i]]); alive *= 1 - h[i]; i = nxt[i]
        pts.append((R, B))
    return hull(pts, (3.2, 3.5, 4, 5))
print("4. images times p at 3.2, 3.5, 4 and 5 rounds, by the loss of a skip")
base = relist(1.0)
for loss in (1.0, .68, .52, .38, .23, .07, 0.0): x = relist(loss); print("  %.2f: %s | saved %s" % (loss, " ".join("%.2f" % v for v in x), " ".join("%.0f%%" % (100*(1 - a/b)) for a, b in zip(x, base))))
print("  size: alpha; u = M^t / alpha at the least number of holders; the loss 2 - u; that of our arming, 2 - M^t k / g | saved with a toss at the first test")
for T in (17, 18, 19, 20, 21, 23, 25):
    r = ROWS[T]; Mt = exp(r["lm"]*(T - 16)); u = Mt/r["live"]; x = relist(max(0, 2 - u), [(a, max(0, 1 - u + a)) for a in np.linspace(u - 1, 1, 5)[:-1]]) if T < 23 else []
    print("  %d: %.3f; %.2f; %.3f; %.2f | %s" % (T, r["live"], u, max(0, 2 - u), 2 - Mt*r["pick"][0]/r["pick"][1], " ".join("%.1f%%" % (100*(1 - a/b)) for a, b in zip(x, base))))
x = hull([(2/(1 - exp(-x)) + 1, x/(1 - exp(-x))) for x in np.geomspace(.01, 9, 400)], (3.2, 3.5, 4, 5)); check("control: a loss of 1 returns the blocks of part 2", all(abs(a/b - 1) < .02 for a, b in zip(x, base)))
worst = min((1 - x)/(u - x) - (2 - u) for u in np.linspace(1, 2, 101) for i in (2, 3, 5) for x in np.linspace(0, (u - 1)/i, 21)); check("later skips lose no less than 2 - u", worst > -1e-12)
# ---- 5. sets that are named late ----
def edges(g): return [max(v*z + comb(g - v, 2) - comb(z, 2) for z in range(g - v + 1)) for v in range(g + 1)]
def least_x(g, E, al=1.0):
    """The largest x with a distribution of v that has mean g x or more and mean edges C(g, 2) x^2 or more."""
    def can(x): return linprog(np.zeros(g + 1), A_ub=-np.array([range(g + 1), E], float), b_ub=[-g*x*al, -comb(g, 2)*x*x*al], A_eq=np.ones((1, g + 1)), b_eq=[1], method="highs").status == 0
    return brentq(lambda x: .5 - can(x), .3, 1, xtol=1e-6)
def brute(g):
    """The most pairs beside v singles, over all graphs with no relation of three, four or five terms."""
    P2, best = list(combinations(range(g), 2)), [0]*(g + 1)
    for v in range(g + 1):
        free_ = [x for x in P2 if x[1] >= v]
        for mask in range(1 << len(free_)):
            E = [x for i, x in enumerate(free_) if mask >> i & 1]; z = {b for a, b in E if a < v}
            if not any(a in z and b in z for a, b in E if a >= v): best[v] = max(best[v], len(E))
    return best
check("the count of pairs meets a search over all graphs on five and six holders", brute(5) == edges(5) and brute(6) == edges(6))
print("  pairs beside v = 0 .. 9 singles:", edges(9)); check("they lie under 42 - 4 v", all(x <= 42 - 4*v for v, x in enumerate(edges(9))))
VALS = [Fr(*x) for x in ((0, 1), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (2, 3), (-1, 3), (2, 1), (-2, 1), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (3, 2), (3, 4), (2, 5), (3, 5), (-1, 4))]
def parts(n, k): return [(n,)] if k == 1 else [(a, *r) for a in range(1, n - k + 2) for r in parts(n - a, k - 1)]
def profile(types, counts):
    out = [0]*10
    for ks in product(*[range(c + 1) for c in counts]):
        if abs(sum(k*v for k, v in zip(ks, types))) == 1: out[sum(ks)] += np.prod([comb(c, k) for c, k in zip(counts, ks)])
    return tuple(out[t]/comb(9, t) for t in range(1, 10))
A = np.array(sorted({profile(t, c) for k in (1, 2, 3) for t in combinations(VALS, k) for c in parts(9, k)})).T
def mass(size, M): ts = range(size - 16, 10); return linprog(np.ones(A.shape[1]), A_ub=-A[[t - 1 for t in ts]], b_ub=[-M**-t for t in ts], method="highs").fun
def five(three_only, top=np.inf):
    """The most of 3 pairs + triples + 3 quadruples among five holders, in a family with no relation A + B = C or A + B + C = D + E whose roots of sizes sum to under top."""
    S = [x for k in (2, 3, 4) for x in combinations(range(5), k)]; code = [sum(8**i for i in x) for x in S]; two = {}
    for i, j in combinations_with_replacement(range(25), 2): two.setdefault(code[i] + code[j], []).append((i, j))
    rel = [(i, j, code.index(c)) for c, l in two.items() if c in code for i, j in l]
    if not three_only: rel += [(*x, *y) for x in combinations_with_replacement(range(25), 3) for y in two.get(sum(code[i] for i in x), ()) if not set(x) & set(y)]
    rel = {frozenset(r) for r in rel if sum(sqrt(len(S[i])) for i in r) < top}
    C = np.array([[i in r for i in range(25)] for r in rel], float)
    return round(-milp([-(1 + 2*(len(x) != 3)) for x in S], constraints=LinearConstraint(C, -np.inf, C.sum(1) - 1), integrality=np.ones(25), bounds=Bounds(0, 1)).fun)
x = five(False), five(True); check("on five holders the weighted count is at most %d, and %d under three-term relations alone" % x, x == (30, 40))
w18 = sqrt(2) + 2*sqrt(3) + 4; x = five(False, w18 + 1e-9), five(False, w18 - 1e-9); check("the count of %d needs the longest relations, on traces of 2, 3 and 3 against 4 and 4 holders: without them it is %d" % x, x[0] == 30 < x[1])
RULE = {17: lambda x: (x + x*x)*6/7, 18: lambda x: x**2 + x**3/3 + x**4/2, 19: lambda x: (2*x**3 + x**6)/2, 20: lambda x: (2*x**4 + x**8)/2, 21: lambda x: (2*x**5 + x**6 + x**8)/3, 23: lambda x: 0}
def apart(T, M): return max(min(t*x*(1 - x)**(t - 1)*M**t for t in range(T - 16, 10)) for x in np.arange(.05, .7, .001))
print("5. size: M and alpha of the row | a bound on M by relations at alpha = 1 | the alpha that they allow at the M of the row, and the factor that this forces | least M of the plantings; their mass at the M of the row; times g / k | alpha of plantings apart, and its factor")
for T in (17, 18, 19, 20, 21, 23):
    r = ROWS[T]; M = exp(r["lm"]); low = 1/brentq(lambda x: RULE[T](x) - 1, .3, 1) if T < 23 else 1.0; up = brentq(lambda M: mass(T, M) - 1, 1.001, 2, xtol=1e-5); al = min(1, 1/max(RULE[T](1/M), 1e-9))
    print("  %d: %.4f, %.3f | %.4f | %.3f, %.3f | %.4f; %.3f; %.2f | %.2f, %.2f" % (T, M, r["live"], low, al, max(1, r["live"]/al), up, mass(T, M), mass(T, M)*r["pick"][1]/r["pick"][0], apart(T, M), r["live"]/apart(T, M)))
    if T == 17: check("at 17 the relations and the plantings meet", abs(low - up) < 1e-3 and abs(low - 1/least_x(9, edges(9))) < 1e-4)
r = ROWS[17]; M, al = exp(r["lm"]), r["live"]; E3 = [36 - comb(v, 2) for v in range(10)]
print("  at 17 with no toss: M >= %.3f at alpha = 0.98, a factor %.2f (%.2f at alpha = 1); three sets: M >= %.3f and %.3f, or alpha <= %.3f; a family with two sets at most inside any 18 parties: %d of %d" % (
    1/least_x(9, edges(9), al), (1/least_x(9, edges(9), al)/M)**17, (1/least_x(9, edges(9))/M)**17, 1/(sqrt(3) - 1), 1/(sqrt(1 + 2/al) - 1), 2/(2/M + M**-2), 2*comb(25, 18)//8, comb(25, 17)))
print("  three-term relations on nine holders: M >= %.3f at alpha = 1, or alpha <= %.3f, a factor %.3f" % (1/least_x(9, E3), 57/(54/M + 36/M**2), al*(54/M + 36/M**2)/57)); check("pairs lie under 57 - 6 v", all(x <= 57 - 6*v for v, x in enumerate(E3)))
w5, w3 = 2 + 3*sqrt(2), 2 + sqrt(2); k = 769537/(r["s1"]*w5/sqrt(17)); ok = (1 - 2*RD.RE.ndtr(-k))**1792
print("  769,537 holds five parts at %.2f deviations each, which a part meets with chance %.3f; the factor is then %.3f" % (k, ok, al*ok*RULE[17](1/M)))
print("  low indices, 16 times the bounds at this count of deviations, over q / 2, on scored rows and row 0: five terms %.2f, %.2f; three terms %.2f, %.2f" % tuple(16*w*k*r[x]/sqrt(17)/(Q/2) for w in (w5, w3) for x in ("sa", "sr")))
dev = lambda a, b: (1 - 2*RD.RE.ndtr(-a))**1792*(1 - 2*RD.RE.ndtr(-b))**256
print("  three bounds at 5.0 deviations, and 4.7 on row 0: %.2f and %.2f of q / 2, met with chance %.4f" % (16*w3*5*r["sa"]/sqrt(17)/(Q/2), 16*w3*4.7*r["sr"]/sqrt(17)/(Q/2), dev(5, 4.7)))
two = lambda M: (sqrt(1 + 4*M*M) - 1)/2
nine = lambda M: brentq(lambda a: 36*a/M**2 - sum(comb(9, v)*(a/M)**v*(1 - a/M)**(9 - v)*x for v, x in enumerate(edges(9))), .1, 1.2)
check("the counts of pairs do not rise", all(a >= b for a, b in zip(edges(9), edges(9)[1:])))
print("  two sets on one attempt: alpha <= %.3f, a factor %.3f (%.3f with these bounds); with no toss M >= %.3f" % (two(M), al/two(M), al*dev(5, 4.7)/two(M), sqrt(al*al + al)))
print("  nine lone holders on one attempt: alpha <= %.3f, a factor %.3f (%.3f at the bound with a price); with no toss M >= %.3f, a factor %.2f (%.3f, %.2f at that bound); at alpha = 1: %.3f" % (
    nine(M), al/nine(M), al*ok/nine(M), *(y for a in (al, al*ok) for m in [brentq(lambda m: nine(m) - a, 1.1, 1.6)] for y in (m, (m/M)**17)), brentq(lambda m: nine(m) - 1, 1.1, 1.6)))
print("  rows of one stage, as the search of earned_nearer_shorter_attempt.py finds them: %s" % "; ".join("M %.3f, alpha %.3f: factors %.3f and %.3f" % (m, a, max(1, a/nine(m)), max(1, a/two(m))) for m, a in ((1.380, .96), (1.298, .987))))
x = max(sum(comb(t, t//2)*comb(256 - t, t - t//2)/comb(256, t)*2.0**-(t//2) for _ in [0]) for t in (48, 58, 60)); check("two uniform challenges add up to a third with chance 2^%.1f at most" % log2(x), x < 2.0**-48)
print("  deviations at which the relations at 18, 19, 20 and 21 fit under 769,537: %s" % " ".join("%.1f" % (769537/(ROWS[T]["s1"]/sqrt(T)*w)) for T, w in ((18, w18), (19, 2*sqrt(3) + sqrt(6)), (20, 4 + sqrt(8)), (21, 2*sqrt(5) + sqrt(6) + 2*sqrt(8)))))
c1 = np.zeros(256, int); c2 = c1.copy(); c1[:60] = 1; c2[30:60] = -1; c2[60:90] = 1
check("with 60 terms two challenges can add up to a third", all(np.abs(c).sum() == 60 and np.abs(c).max() == 1 for c in (c1, c2, c1 + c2)))
ROOTS = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
def on_roots(counts):
    d = {(0, 0, 0): 1}
    for (x, y), c in zip([(0, 0)] + ROOTS, counts):
        n = {}
        for (t, u, v), m in d.items():
            for k in range(c + 1): n[t + k, u + k*x, v + k*y] = n.get((t + k, u + k*x, v + k*y), 0) + m*comb(c, k)
        d = n
    return tuple(sum(m for (t, u, v), m in d.items() if t == s and (u, v) in ROOTS)/comb(9, s) for s in range(1, 10))
A = np.concatenate([A, np.array(sorted({on_roots([x - 1 for x in c]) for c in parts(16, 7)})).T], 1)
print("  an even number of terms, plantings on three challenges that add up to zero; size: least M, mass at the M of the row, times g / k |", " | ".join("%d: %.3f, %.2f, %.2f" % (T, brentq(lambda M: mass(T, M) - 1, 1.001, 2, xtol=1e-5), mass(T, exp(ROWS[T]["lm"])), mass(T, exp(ROWS[T]["lm"]))*ROWS[T]["pick"][1]/ROWS[T]["pick"][0]) for T in (17, 18, 19, 20, 21)))
# ---- 6. refinements after the top bits ----
print("6. format: log2 of B; of the calls L for one request point; of 4 sqrt(B L); of the request points that it needs; the least n_2 at which 4 B / 2^(n_2 - 16) falls under 2^192")
for fm, tau, share, g in ((87, 60, .0075, 16), (65, 49, .021, 10)):
    B, L = log2(comb(256, tau)) + tau, log2(g/share); print("  %d: %.1f; %.1f; %.1f; %.1f; %d" % (fm, B, L, 2 + (B + L)/2, (B - L)/2, int(B - 190) + 17))
def nodes(m):
    on, out = set(rng.choice(256, m, replace=False)), 0
    for _ in range(8): out += sum(x ^ 1 not in on for x in on); on = {x >> 1 for x in on}
    return out
x = np.mean([nodes(34) for _ in range(2000)])
print("  refinements that are bound ahead at all places and opened on I: %.0f kB received for an attempt at 24 B for a place, %.0f kB for %.0f nodes of 64 B in each row, and %.1f kB more sent" % (16*238*24/1e3, 16*7*x*64/1e3, x, (1792 - 238)*log2(81)/8e3))
print("all controls hold" if all(checks) else "FAILED")
