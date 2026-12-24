"""The chance that a piece, or all rests of all parties, pass the sampled key check at a row in integers, by multilevel splitting.

For one vector, 600 pairs of a challenge that passes the filters and a uniform set I climb a ladder of levels of the squared shift, by 30 moves a rung that keep their law.
A cubic through the normal quantiles of these shares gives the share of pairs over each level. Each vector then serves as a direction at all lengths: the chance that a count
is passed is weighed by the exact law of the weighted norm that the check tests. Directions are drawn under the tilt of this norm that centres it where the counts begin to bind.
Rows for any set take a union bound over the rests, on vectors in five strata of the spread of their spectrum.
Ideal or rough: coefficients on grid pieces are normal and not rounded, one tilt serves all lengths, the counts of different levels are read as independent (which lowers
the chance to pass), samples never run out of bytes, and the tail past a share of 10^-11 goes on in a straight line of quantiles. Plain sampling tests the curves from 10^-2 to 10^-5 only,
and the printed error covers the draw of vectors, not the noise of the curves or the form of the fit. The counts and levels are given parameters of the rows, and all seeds are fixed.
"""
import json
import sys
from fractions import Fraction
from math import floor, lcm, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri
from scipy.stats import binom

import _rime_capped_any_bound as AB
import _rime_capped_bound as FB
import _rime_levers_bound as LB
from _rime_capped import COS, SIN

HERE, CT, ST, TWIST = Path(__file__).resolve().parent, np.ascontiguousarray(COS.T), np.ascontiguousarray(SIN.T), np.exp(1j*np.pi*np.arange(256)/256)
PAIRS, MOVES, RUNGS, NODES = 600, 30, np.arange(-3.2, 17, .21), np.array([-2, 1.5, 5, 8.5])      # rungs and nodes count deviations of the squared shift over its mean
KEYS, POOL, CUTS, EACH, PLAIN = 300, 60000, (0, .7, .93, .99, .998, 1), 200, 10**7
# ---- pairs ----
@njit(fastmath=True)
def passes(re, im, K):
    s = top = 0.0
    for t in range(128):
        p = re[t]*re[t] + im[t]*im[t]; s += (p - K)**2; top = max(top, p)
    return top <= 490 and s <= 4096*128 + 1
@njit(fastmath=True)
def challenge(pos, sg, re, im, a, first, CT, ST):
    """A uniform challenge on the places from first on, and whether it passes the two filters."""
    re[:] = 0; im[:] = 0
    for j in range(len(pos)):
        i = np.random.randint(first + j, 256); a[first + j], a[i] = a[i], a[first + j]; pos[j] = a[first + j]; sg[j] = 2*np.random.randint(2) - 1
        for t in range(128): re[t] += sg[j]*CT[pos[j], t]; im[t] += sg[j]*ST[pos[j], t]
    return passes(re, im, len(pos))
@njit(fastmath=True)
def fresh(pos, sg, I, re, im, a, b, first, g, xe, dw, CT, ST):
    """A uniform pair whose challenge passes, and its squared shift."""
    while not challenge(pos, sg, re, im, a, first, CT, ST): pass
    e = f = 0.0
    for i in range(len(pos)):
        for j in range(len(pos)): e += sg[i]*sg[j]*g[abs(pos[i] - pos[j])]
    for r in range(I.shape[0]):
        for i in range(I.shape[1]):
            k = np.random.randint(i, 256); b[i], b[k] = b[k], b[i]; I[r, i] = b[i]; s = 0.0
            for j in range(len(pos)): s += sg[j]*xe[r, b[i] - pos[j] + 256]
            f += s*s
    return e + dw*f
@njit
def share(seed, n, K, first, CT, ST):
    np.random.seed(seed); pos, sg, re, im, a, c = np.empty(K, np.int64), np.empty(K, np.int64), np.empty(128), np.empty(128), np.arange(256), 0
    for _ in range(n): c += challenge(pos, sg, re, im, a, first, CT, ST)
    return c
@njit
def plain(seed, g, xe, dw, m, K, first, lev, n, CT, ST):
    """The number of pairs over each level, among n."""
    np.random.seed(seed); pos, sg, I, re, im, a, b, hits = np.empty(K, np.int64), np.empty(K, np.int64), np.empty((len(xe), m), np.int64), np.empty(128), np.empty(128), np.arange(256), np.arange(256), np.zeros(len(lev), np.int64)
    for _ in range(n): hits[:np.searchsorted(lev, fresh(pos, sg, I, re, im, a, b, first, g, xe, dw, CT, ST))] += 1
    return hits
@njit(fastmath=True)
def split(seed, g, xe, dw, m, K, first, lev, n, steps, CT, ST):
    """The share of pairs over each level."""
    np.random.seed(seed); R = len(xe); pos, sg, I, e, re, im = np.empty((n, K), np.int64), np.empty((n, K), np.int64), np.empty((n, R, m), np.int64), np.empty(n), np.empty((n, 128)), np.empty((n, 128))
    a, b = np.arange(256), np.arange(256)
    for k in range(n): e[k] = fresh(pos[k], sg[k], I[k], re[k], im[k], a, b, first, g, xe, dw, CT, ST)
    P, now, u, un, a1, a2 = np.zeros(len(lev)), 1.0, np.empty((R, m)), np.empty((R, m)), np.empty(128), np.empty(128)
    for z in range(len(lev)):
        good = np.where(e > lev[z])[0]
        if len(good) == 0: break
        now *= len(good)/n; P[z] = now
        if now < 1e-12: break
        for k in np.where(e <= lev[z])[0]:
            s = good[np.random.randint(len(good))]; pos[k], sg[k], I[k], e[k], re[k], im[k] = pos[s], sg[s], I[s], e[s], re[s], im[s]
        for k in range(n):
            for r in range(R):
                for i in range(m):
                    u[r, i] = 0.0
                    for j in range(K): u[r, i] += sg[k, j]*xe[r, I[k, r, i] - pos[k, j] + 256]
            for _ in range(steps):
                if np.random.random() < .5:      # one term of the challenge moves
                    j, p2, s2, d = np.random.randint(K), np.random.randint(first, 256), 2*np.random.randint(2) - 1, 0.0; p, s = pos[k, j], sg[k, j]
                    if p2 != p and (pos[k] == p2).any(): continue
                    for i in range(K):
                        if i != j: d += 2*sg[k, i]*(s2*g[abs(pos[k, i] - p2)] - s*g[abs(pos[k, i] - p)])
                    for r in range(R):
                        for i in range(m):
                            un[r, i] = u[r, i] - s*xe[r, I[k, r, i] - p + 256] + s2*xe[r, I[k, r, i] - p2 + 256]; d += dw*(un[r, i]**2 - u[r, i]**2)
                    if e[k] + d > lev[z]:
                        for t in range(128): a1[t] = re[k, t] - s*CT[p, t] + s2*CT[p2, t]; a2[t] = im[k, t] - s*ST[p, t] + s2*ST[p2, t]
                        if passes(a1, a2, K): e[k] += d; u[:] = un; pos[k, j] = p2; sg[k, j] = s2; re[k] = a1; im[k] = a2
                else:      # one place of the set moves
                    r, i, c, v = np.random.randint(R), np.random.randint(m), np.random.randint(256), 0.0
                    if (I[k, r] == c).any(): continue
                    for j in range(K): v += sg[k, j]*xe[r, c - pos[k, j] + 256]
                    if e[k] + dw*(v*v - u[r, i]**2) > lev[z]: e[k] += dw*(v*v - u[r, i]**2); u[r, i] = v; I[k, r, i] = c
    return P
auto = lambda x: np.array([(x*np.concatenate([-x, x])[256 - d:512 - d]).sum() for d in range(256)])
# ---- a row ----
class Row:
    """The weights of a row for coefficients of variance 1, the law of its weighted norm, and its vectors."""
    def __init__(s, o, tilt=True):
        s.o, s.number, m = o, o["number"], o["m"]; s.centred, s.fixed = "bw" in o, o.get("n", o["t"]) == o["t"]; s.stock = not s.fixed and AB.stock(o)
        s.K, s.first, s.R = (48, 1, 5) if s.centred else (49, 0, 6); s.rests = 1 if s.fixed else o["n"]*AB.sets(o); mean = (LB if s.centred else FB).mean_shift(o)
        w1, wa, wb = (o[f]**2*o[b]*o[x]/2**80/mean for f, b, x in (("f1", "b1", "x1"), ("f2", "ba", "x2"), ("f2", "bb", "x2")))
        s.w, s.dw = np.array([w1]*5 + [o["f2"]**2*o.get("bw", 0)*o["x2"]/2**80/mean]*s.centred + [wa]*s.R), wb - wa; s.mid = s.w + np.append(np.zeros(11 - s.R), np.full(s.R, s.dw*m/256))
        s.sd = sqrt(((256*s.K*s.mid)**2).sum()/128 + 2*s.R*m*(1 - m/256)*(s.K*s.dw)**2)      # it only spaces the rungs
        a = (s.mid[0], s.mid[-1]) if s.stock else (o["a1"], o["a2"]); s.t = np.array(a)/(1280*a[0] + 1536*a[1]); s.top = np.inf if s.stock else o["nr"]/(1280*a[0] + 1536*a[1])
        s.c = np.array(o["counts"]); s.x = (o["lv"] + o["dl"]*np.arange(len(s.c)))/2**24/mean; s.edge = s.x[0]/(1 + s.sd*ndtri(1 - s.c[0]/o["nc"]))
        if s.stock:      # a coefficient is a weighted sum of digits from -4 to 4
            cl = AB.classes(o)[0]; L = lcm(*(Fraction(u).denominator for _, u in cl)); p = np.ones(1)
            for c, u in cl:
                k = np.zeros(8*int(u*L) + 1); k[::int(u*L)] = 1/9
                for _ in range(c): p = np.convolve(p, k)
            v = (np.arange(len(p)) - len(p)//2)[p > 0]; s.p = p[p > 0]; s.v = v/sqrt(s.p @ v**2); law = lambda y: (lambda q: q/q.sum())(s.p*np.exp(y*s.v**2)); var = lambda y: law(y) @ s.v**2
        else: var = lambda y: 1/(1 - 2*y)
        th = brentq(lambda y: 1280*s.t[0]*var(y*s.t[0]) + 1536*s.t[1]*var(y*s.t[1]) - s.edge, -50, .4/s.t.max()) if tilt else 0
        s.parts = [np.cumsum(law(th*t)) if s.stock else sqrt(var(th*t)) for t in s.t]
    def same(s, r): return (s.o["m"], s.K, s.fixed, s.stock, s.rests) == (r.o["m"], r.K, r.fixed, r.stock, r.rests) and abs(np.append(s.w/r.w, s.dw/r.dw) - 1).max() < .001 and abs(s.edge - r.edge) < .01
    def draw(s, k):
        rng = np.random.default_rng((s.number, k)); part = lambda y, n: s.v[np.minimum(np.searchsorted(y, rng.random((n, 256))), len(y) - 1)] if s.stock else y*rng.normal(size=(n, 256))
        x = np.concatenate([part(s.parts[0], 5), part(s.parts[1], 6)]); return x/sqrt(s.t[0]*(x[:5]**2).sum() + s.t[1]*(x[5:]**2).sum())
    def spread(s, ks):
        """The fourth moment of the weighted spectrum, and its mean, which varies only beside a centred row."""
        p = np.array([s.mid @ abs(np.fft.fft(s.draw(k)*TWIST, axis=1))**2 for k in ks]); m = p.mean(1); return np.stack([np.log(((p/m[:, None] - 1)**4).mean(1)), m], 1)
    def form(s, k):
        x = s.draw(k); return sum(w*auto(y) for w, y in zip(s.w, x)), np.concatenate([-x[-s.R:], x[-s.R:]], axis=1), s.dw, s.o["m"], s.K, s.first, 1 + s.sd*RUNGS
    def climb(s, k, moves=MOVES):
        """The last rung under the fit, and the cubic at the nodes."""
        P = split(10**5*s.number + k, *s.form(k), PAIRS, moves, CT, ST); g = (P > 1e-11) & (P < .97)
        return [int(np.where(g)[0][-1])] + [round(float(v), 3) for v in np.polyval(np.polyfit(RUNGS[g], -ndtri(P[g]), 3), NODES)]
    def count(s, k, n): return plain(10**5*s.number + k + 1, *s.form(k), n, CT, ST)
    def law(s):
        """A grid for the weighted norm, of mean 1, and the mass of each step."""
        phi = (lambda t: np.exp(1j*np.outer(t, s.v**2)) @ s.p) if s.stock else (lambda t: (1 - 2j*t)**-.5); sk = sqrt((s.p @ s.v**4 - 1 if s.stock else 2)*(1280*s.t[0]**2 + 1536*s.t[1]**2))
        t = np.linspace(0, 10/sk, 3001); ch = phi(s.t[0]*t)**1280*phi(s.t[1]*t)**1536; y = 1 + sk*np.arange(-7, 9, .02)
        return y, np.maximum(np.trapezoid((ch[None]*np.exp(-1j*np.outer(y, t))).real, t, axis=1)/np.pi, 0)*sk*.02
def curve(lead, fit, x):
    """The share of pairs over the levels x, for each vector of weighted norm 1."""
    f, last = np.linalg.solve(np.vander(NODES), fit[:, 1:].T)[:, :, None], RUNGS[fit[:, 0].astype(int)][:, None]; u = np.maximum((x[None] - 1)/lead.sd, NODES[0]); y = np.minimum(u, last)
    return ndtr(-(((f[0]*y + f[1])*y + f[2])*y + f[3]) - (u - y)*((3*f[0]*last + 2*f[1])*last + f[2]))
def failing(s, lead, fit, wt, passing, counts=None):
    """The chance to fail by the ranges, the norm and the levels, times the number of rests, and the standard error of the last."""
    y, mass = s.law(); c = s.c if counts is None else counts; step = y[1] - y[0]; under = mass*np.clip((s.top - y)/step + .5, 0, 1); at, w = y[4::8], under.reshape(-1, 8).sum(1); keep = w > 1e-12
    at = (under*y).reshape(-1, 8).sum(1)[keep]/w[keep]; per = w[keep] @ np.array([-np.expm1(binom.logcdf(c[None], s.o["nc"], passing*curve(lead, fit, s.x/v)).sum(1)) for v in at])
    var = sum(u*u*(wt == u).sum()*per[wt == u].var(ddof=1) for u in np.unique(wt))
    ranges = 0 if s.stock else sum(2*ndtr(-2**s.o[b]/sqrt(s.o[v]))*n for b, v, n in (("nb1", "x1", 1280), ("nb2", "x2", 1536)))
    return s.rests*ranges, s.rests*(mass - under).sum(), s.rests*(wt @ per), s.rests*sqrt(var)
# ---- the stored run ----
def call(a): return getattr(a[0], a[1])(*a[2:])
def picks(s, pool):
    """The numbers of the vectors of a row, and their weights."""
    if s.fixed: return np.arange(KEYS), np.full(KEYS, 1/KEYS)
    st = np.concatenate(pool.map(call, [(s, "spread", range(k, k + 500)) for k in range(0, POOL, 500)], 1)); z = lambda v: (v - v.mean())/v.std(); order = np.argsort(z(st[:, 0]) + s.centred*z(st[:, 1])); rng = np.random.default_rng(s.number)
    parts = [order[round(a*POOL):round(b*POOL)] for a, b in zip(CUTS, CUTS[1:])]; parts = [np.sort(rng.choice(p, min(EACH, len(p)), replace=False)) for p in parts]
    return np.concatenate(parts), weights(s)
def weights(s): return np.full(KEYS, 1/KEYS) if s.fixed else np.concatenate([np.full(n, (b - a)/n) for a, b in zip(CUTS, CUTS[1:]) for n in [min(EACH, round((b - a)*POOL))]])
def main(name, rows, stored, label):
    """Writes or reads _NAME.txt, and prints the chance to pass at each row beside the value at which the check of the rows reads the bits lost."""
    S, file, ok = [Row(o) for o in rows], HERE/("_%s.txt" % name), []; lead = {s.number: next(r for r in S if s.same(r)) for s in S}; L = list({r.number: r for r in lead.values()}.values())
    def check(text, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    split(0, *S[0].form(0), 9, 1, CT, ST); S[0].count(0, 9)      # compiled before the workers start
    with Pool() as pool:
        if "--write" in sys.argv:
            out = ["python3 %s.py --write" % name, "For each row: hits of %d plain pairs on its last vector at each rung; then for each vector its number, the last rung of the fit and the cubic at four nodes." % PLAIN]
            P = [picks(r, pool)[0] for r in L]; hits = pool.map_async(call, [(r, "count", int(p[-1]), PLAIN) for r, p in zip(L, P)], 1)
            fits = [pool.map(call, [(r, "climb", int(k)) for k in p], 4) for r, p in zip(L, P)]
            for r, p, h, f in zip(L, P, hits.get(), fits): out += ["row %d: %s" % (r.number, " ".join(map(str, h[h > 0])))] + ["%d %d %.3f %.3f %.3f %.3f" % (k, *v) for k, v in zip(p, f)]
            file.write_text("\n".join(out) + "\n"); sys.exit(0)
        D = {}
        for part in file.read_text().split("\nrow ")[1:]:
            head, *body = part.strip().split("\n"); n, h = head.split(":"); D[int(n)] = np.array(h.split(), int), np.array([x.split() for x in body], float)
        check("the stored run has %s vectors for each of %d groups of rows with equal weights" % (" or ".join(map(str, sorted({len(weights(r)) for r in L}))), len(L)), [(n, len(v)) for n, (_, v) in D.items()] == [(r.number, len(weights(r))) for r in L])
        again = pool.map(call, [(r, "climb", int(D[r.number][1][-2, 0])) for r in L], 1); other = L[0].climb(POOL)
        check("one vector of each group climbs again to the stored values; control seen to fail: a further vector", all(abs(np.array(a) - D[r.number][1][-2, 1:]).max() < .0015 for r, a in zip(L, again)) and abs(np.array(other) - D[L[0].number][1][-2, 1:]).max() > .0015)
        if not L[-1].fixed: check("the vectors of the last group are drawn from the strata again", (picks(L[-1], pool)[0] == D[L[-1].number][1][:, 0]).all())
        n = PLAIN//100; few = pool.map(call, [(r, "count", int(D[r.number][1][-1, 0]), n) for r in L], 1); dev = [abs(100*a[z] - D[r.number][0][z])/sqrt(99*D[r.number][0][z]) for r, a in zip(L, few) for z in range(0, len(D[r.number][0]), 6) if D[r.number][0][z] > 10**4]
        check("the first %d plain pairs of each group lie within %.1f deviations of the stored hits" % (n, max(dev)), max(dev) < 4.5)
        print("splitting over plain sampling on the last vector of each group, at the last rungs with shares over 10^-2, 10^-3, 10^-4 and 10^-5 (100 hits)")
        ratio = lambda r, k: [curve(r, D[r.number][1][-1:, 1:], (1 + r.sd*RUNGS[[z]])/k)[0, 0]*PLAIN/h[z] for h in [D[r.number][0]] for z in [np.where(h > PLAIN*p)[0][-1] for p in (1e-2, 1e-3, 1e-4, 1e-5)]]
        q, bad = (np.log([ratio(r, k) for r in L]) for k in (1, 1.005))
        for r, v in zip(L, np.exp(q)): print("  row %d: %.2f %.2f %.2f %.2f" % (r.number, *v))
        se = q.std(0, ddof=1)/sqrt(len(L)); print("  geometric mean: %.2f %.2f %.2f %.2f, with relative errors %.2f %.2f %.2f %.2f" % (*np.exp(q.mean(0)), *se))
        check("each mean lies within three errors of 1; control seen to fail: the curves of vectors longer by 0.5% in the square", (abs(q.mean(0)) < 3*se).all() and not (abs(bad.mean(0)) < 3*se).any())
        n = 10**6; p0 = {K: sum(pool.starmap(share, [(j, n//4, K, 0, CT, ST) for j in range(4)]))/n if K == 49 else 1 for K in {s.K for s in S}}
        if 49 in p0: print("share of challenges that pass the filters: %.4f of %d" % (p0[49], n))
        job = lambda c: pool.starmap(failing, [(s, lead[s.number], D[lead[s.number].number][1][:, 1:], weights(s), p0[s.K], c(s)) for s in S], 1)
        F, G = job(lambda s: None), job(lambda s: np.append(s.c[2:], [0, 0]))
    print("row: T of N | rests | vectors of row | fails by the ranges, the norm, the levels | passes, error | %s: less one error, rounded down | the value at which the bits lost are read, and the bits that the first value adds" % label)
    low = [floor(100*(1 - sum(f)))/100 for f in F]
    for s, f, v, w in zip(S, F, low, stored): print("  %d: %d of %d%s | %d | %d | %.4f, %.4f, %.4f | %.3f, %.3f | %.2f | %.2f, %+.2f" % (s.number, s.o["t"], s.o.get("n", s.o["t"]), ", stock"*s.stock, s.rests, lead[s.number].number, *f[:3], 1 - sum(f[:3]), f[3], v, w, log2(w/v)))
    print("rows whose bits lost are read at a value over the estimate, and the bits that the estimate adds:", ", ".join("%d: %.2f" % (s.number, log2(w/v)) for s, v, w in zip(S, low, stored) if w > v) or "none")
    most, least = max(abs(v - w) for v, w in zip(low, stored)), min(w - 1 + sum(g) for g, w in zip(G, stored))
    check("the two values differ by at most %.2f; control seen to fail: with the counts of two levels higher the estimate lies %.2f or more under the value" % (most, least), most < .035 < least)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
def read(name): d = json.loads((HERE/name).read_text()); return d["rows"], d["models"]
