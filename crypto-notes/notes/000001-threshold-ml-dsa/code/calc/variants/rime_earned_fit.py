"""Arming with no premise on the share of fit challenges, and a count of this share (the last section of proofs/rime-earned-premises.md).

Run: python3 rime_earned_fit.py   (about fifteen minutes of one core, spread over up to eight)
Part 1 plays Lemma F1 on small lists, exactly, over all draws. Part 2 finds the number of draws that its condition asks on each stored row. Part 3 counts polynomials that pass the filters in integers, on strings of SHAKE256 at fixed inputs.
"""
import hashlib
import json
from fractions import Fraction as Fr
from itertools import combinations, product
from math import e, exp, log, log2
from multiprocessing import Pool, cpu_count
from pathlib import Path

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import rel_entr
from scipy.stats import binom

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)

print("1. the masses of list and mark: values 0 to 3, the first f of them fit | largest mass that differs | largest ratio of programmed to forwarded, bound")
def masses(G, g, k, W, n, f, extra=True, swap=True):
    """Masses of (list, mark), where W = M^h and a mark is None, ('plant', j) or ('swap', j)."""
    V, al, r, out = range(4), Fr(g, k)/W, n//G, {}
    fit = lambda v: v < f; first = lambda L: [j for j in range(G) if fit(L[j])][:g]
    may = lambda L, j: sum(fit(v) for v in L[:j]) < g and sum(fit(v) for i, v in enumerate(L) if i != j) >= g - 1
    def put(L, m, w): out[L, m] = out.get((L, m), 0) + w
    for pat in product((0, 1), repeat=n + 1):
        w0 = Fr(1)
        for b in pat: w0 *= Fr(f, 4) if b else Fr(4 - f, 4)
        if not w0: continue
        K = next((i + 1 for i in range(n) if pat[i]), None); last = [v for v in V if fit(v) == bool(pat[n])]
        for L in product(V, repeat=G):
            w, full = w0/4**G, len(first(L)) == g
            if K is None:
                if full and swap:
                    for j in first(L):
                        for x in last: put(L[:j] + (x,) + L[j + 1:], ("swap", j), w*al/g/len(last))
                    put(L, None, w*(1 - al))
                else: put(L, None, w)
                continue
            for c in range(f):
                if full:
                    for j in first(L): put(L[:j] + (c,) + L[j + 1:], ("plant", j), w*al/g/f)
                else: put(L, None, w*al/f)
                b = Fr(1)/(r*(k*W - g)) if extra and sum(pat) == 1 and K <= r*G and may(L, K % G) else 0; j = K % G
                put(L[:j] + (c,) + L[j + 1:], ("plant", j), w*(1 - al)*b/f); put(L, None, w*(1 - al)*(1 - b)/f)
    return out, al, first
def differs(G, g, k, W, n, f, **kw):
    out, al, first = masses(G, g, k, W, n, f, **kw); worst = 0
    for L in product(range(4), repeat=G):
        F, u = first(L), Fr(1, 4**G); full = len(F) == g
        worst = max([worst, abs(out.get((L, None), 0) + sum(out.get((L, ("swap", j)), 0) for j in range(G)) - u*(1 - al*full))] + [abs(out.get((L, ("plant", j)), 0) - u*al/g*(full and j in F)) for j in range(G)])
    return worst
def ratio(G, g, k, M, h, n, f):
    """The largest ratio of programmed to forwarded mass at a place, over all lists, ranks, picks and sets of coins that were read, but for a pick whose h coins were all read and set."""
    W = M**h; out, al, first = masses(G, g, k, W, n, f); worst = 0
    def seen(v):      # the chance of the read values v, given that not all h coins are set
        p = Fr(1)
        for b in v: p *= 1/M if b else 1 - 1/M
        return (p - (1/W if all(v) else 0))/(1 - 1/W)
    for L in product(range(4), repeat=G):
        F = first(L); m = lambda kind, j: out.get((L, (kind, j)), 0); rest = out.get((L, None), 0) + sum(m("swap", j) for j in range(G))
        if len(F) < g: worst = max([worst] + [m("swap", j)/(rest - m("swap", j)) for j in range(G)]); continue
        for best in combinations(F, k):
            low_ = [i for i in F if i not in best]
            for pick, v in product(best, [v for z in range(h + 1) for v in product((0, 1), repeat=z)]):
                q = seen(v)/k; total = (rest + sum(m("plant", i) for i in low_))*q + m("plant", pick)*all(v)
                for j in range(G):
                    if j == pick and len(v) == h and all(v): continue
                    p = (m("swap", j) + m("plant", j)*(j in low_))*q + m("plant", j)*(j == pick and all(v))
                    if p: worst = max(worst, p/(total - p))
    return worst
TOYS = [(3, 1, 1, Fr(3, 2), 1, 6), (3, 2, 1, Fr(5, 2), 1, 6), (3, 2, 2, Fr(5, 4), 1, 7), (4, 3, 2, Fr(2), 1, 5), (3, 2, 1, Fr(8, 5), 2, 6), (3, 2, 2, Fr(5, 4), 2, 6), (4, 3, 2, Fr(4, 3), 3, 5)]
for G, g, k, M, h, n in TOYS:
    W, eta = M**h, 1/(e*n); bound = (1 + eta)/((min(M - 1, k*(W - 1) - 1) if k < g else M - 1) - eta); d, q = max(differs(G, g, k, W, n, f) for f in range(5)), max(ratio(G, g, k, M, h, n, f) for f in range(5))
    print("  G %d, pick %d of %d, M %s, %d honest, %d draws | %s | %.4f, %.4f" % (G, k, g, M, h, n, d, q, bound)); check("the masses are those of Lemma 4 with no stop at each share from 0 to 1, and the ratio keeps its bound", d == 0 and q <= bound and n//G*(k*W - g) >= 1)
TOYS = [(G, g, k, M**h, n) for G, g, k, M, h, n in TOYS]
check("control seen to fail: no second plant", all(differs(*t, 1, extra=False) > 0 for t in TOYS)); check("control seen to fail: no swap", all(differs(*t, 1, swap=False) > 0 for t in TOYS))

print("2. rows: file | rows | least k M^t - g, and its row | rows that need over 2^19 draws, and the most | most bits that the ratio adds at 2^19")
def walk(x, p=""):
    if isinstance(x, dict) and "pick" in x and "lm" in x: yield p, x["pick"][0], x["pick"][1], exp(x["lm"]), x["G"], x.get("low", 1)
    elif isinstance(x, (dict, list)):
        for k, v in (x.items() if isinstance(x, dict) else enumerate(x)): yield from walk(v, p + "/" + str(k))
load = lambda name: json.loads((HERE/name).read_text()); ints = lambda name: load(name)["rows"]
BASE = ints("_rime_earned_integers.json")
spec = lambda rows: [(str(o["number"]), o["nk"], o["ng"], exp(o["lm"]/2**16), o["listed"], o["t"] - o.get("th", o["t"]) + 1) for o in rows]
STORES = "_rime_earned_rows _earned_adaptive_rows _earned_adaptive_nearer _earned_keys_rows".split()
LISTS = [("specs/rime-earned.md", spec(BASE))] + [(s + ".json", list(walk(load(s + ".json")))) for s in STORES]
low = lambda k, g, M, t: min(M - 1, k*(M**t - 1) - 1) if k < g else M - 1
slack = lambda r: r[1]*r[3]**r[5] - r[2]
meets = lambda r, x: ((2**x - 1)//r[4])*slack(r) >= 1 and r[3] - 1 > 1/(e*(2**x - 1))
needs = lambda r: next(x for x in range(19, 40) if meets(r, x))
more = lambda r, eta=1/(e*(2**19 - 1)): log2((1 + (1 + eta)/(low(*r[1:4], r[5]) - eta))/(1 + 1/low(*r[1:4], r[5])))
for name, rows in LISTS: s, far = min(rows, key=slack), [r for r in rows if needs(r) > 19]; print("  %s | %d | %.4f, %s | %d, 2^%d | 2^%.1f" % (name, len(rows), slack(s), s[0], len(far), max(map(needs, rows)), log2(max(map(more, rows)))))
L = dict(LISTS); late = lambda name: {r[0]: needs(r) for r in L[name] if needs(r) > 19}
check("each row meets (F0) at 2^20 draws, and the flip costs under 2^-15 bit more", all(needs(r) <= 20 and more(r) < 2**-15 for _, rows in LISTS for r in rows))
check("2^19 serves the specification, the stored rows of the base and those under adaptive corruption", not any(late(n) for n, _ in LISTS[:-1]))
check("control seen to fail: the row for 13 of 19 on copies at twice the variance at 2^19, and it passes at 2^20", late("_earned_keys_rows.json") == {"/13|19|3|2|two": 20})

print("3. the count: format; pk, sq | passes among 2^24 strings | share at least, at 2^-128 | p_fit at least | log2 of the chance of this count at p_fit under 2^-11")
COS = np.rint(2**24*np.cos(np.pi*np.arange(512)/256)).astype(np.int64)
@njit
def count(b, t, pk, sq, COS):
    """Terms, auto and Spec as specified, on strings of 136 bytes. The last count is of strings that run out, which pass no filter."""
    hits, d, at, sg, a = np.zeros(len(pk) + 1, np.int64), np.zeros(255, np.int64), np.zeros(t, np.int64), np.zeros(t, np.int64), np.zeros(128, np.int64)
    for s in range(len(b)//136):
        o = 136*s; d[:] = 0; p = 8; i = 255 - t
        while i < 255 and p < 136:
            x = b[o + p]; p += 1
            if x <= i: bit = i - 255 + t; d[i] = d[x]; d[x] = 1 - 2*((b[o + bit//8] >> (bit % 8)) & 1); i += 1
        if i < 255: hits[-1] += 1; continue
        m = 0
        for j in range(255):
            if d[j]: at[m] = j + 1; sg[m] = d[j]; m += 1
        a[:] = 0
        for u in range(t):
            for v in range(u):
                g = at[u] - at[v]
                if g < 128: a[g] += sg[u]*sg[v]
                elif g > 128: a[256 - g] -= sg[u]*sg[v]
        S = 0
        for j in range(1, 128): S += a[j]*a[j]
        if S > sq.max(): continue
        top = 0; most = pk.max()
        for j in range(128):
            re = 0; im = 0
            for u in range(t): z = at[u]*(2*j + 1); re += sg[u]*COS[z & 511]; im += sg[u]*COS[(z + 384) & 511]
            top = max(top, (((abs(re) + 49)**2 + (abs(im) + 49)**2) >> 40) + 1)
            if top > most: break
        for j in range(len(pk)):
            if S <= sq[j] and top <= pk[j]: hits[j] += 1
    return hits
def runs_out(need, top, room):
    """The chance that room uniform bytes do not give need terms, where term i takes a byte of at most top - need + 1 + i."""
    f = [Fr(1)] + [Fr(0)]*need
    for _ in range(room): f = [f[i]*(1 - Fr(top - need + 2 + i, 256)*(i < need)) + (f[i - 1]*Fr(top - need + 1 + i, 256) if i else 0) for i in range(need + 1)]
    return 1 - f[need]
FILTERS, N, B, SHARE = {65: (49, (55296,), (1152,)), 87: (60, (67968, 60416), (1740, 1570))}, 2**24, 2**16, {}
kl = lambda x, y: rel_entr(x, y) + rel_entr(1 - x, 1 - y)
def batch(job):
    fm, s = job; tau, pk, sq = FILTERS[fm]
    return count(np.frombuffer(hashlib.shake_256(b"share of fit challenges" + bytes([fm]) + s.to_bytes(4, "little")).digest(136*B), np.uint8), tau - 1, np.array(pk), np.array(sq), COS)
for fm, (tau, pk, sq) in FILTERS.items():
    with Pool(min(8, cpu_count())) as pool: hits = sum(pool.map(batch, [(fm, s) for s in range(N//B)]))
    out = runs_out(tau, 255, 248); print("  ML-DSA-%d: SampleInBall runs out of 256 bytes with chance 2^%.0f, Terms of 136 with 2^%.0f, and %d strings ran out" % (fm, log2(out.numerator) - log2(out.denominator), log2(runs_out(tau - 1, 254, 128)), hits[-1]))
    for h, p, s in zip(hits, pk, sq):
        x = h/N; lo = np.floor(1e5*brentq(lambda y: N*kl(x, y) - 128*log(2), 1e-4, x - 1e-9))/1e5; SHARE[p, s] = lo, np.floor(1e5*lo*tau/512*(1 - 2**-70))/1e5
        print("  %d; %d, %d | %d (%.4f) | %.5f | %.5f | %.0f" % (fm, p, s, h, x, lo, SHARE[p, s][1], -N*kl(x, 1.001*2**-11*512/tau)/log(2)))
        check("the count has chance under 2^-128 at the printed share and under 2^-2,600,000 at p_fit = 2^-11, and a stream is short with chance under 2^-200", N*kl(x, lo) >= 128*log(2) and N*kl(x, 1.001*2**-11*512/tau) > 2.6e6*log(2) and out < Fr(1, 2**200))
one = np.zeros(136, np.uint8); one[8:] = np.arange(128)*2 % 196
check("control seen to fail: a polynomial on even places with equal signs passes no filter", count(one, 59, np.array([67968, 60416]), np.array([1740, 1570]), COS).sum() == 0)

print("4. progress at these lower bounds: largest chance that a list holds fewer than g fit values | largest chance that some sample of a key check runs out")
short = max(binom.cdf(o["ng"] - 1, o["listed"], SHARE[o["peak"], o["squares"]][1]) for o in BASE); dry = max(o["nc"]*(1 - SHARE[o["peak"], o["squares"]][0]*(1 - 2**-20))**256 for o in BASE)
print("  2^%.1f | 2^%.1f" % (log2(short), log2(dry))); check("lists are short with chance under 2^-15, and samples run out with chance under 2^-59", short < 2.**-15 and dry < 2.**-59)
print("all checks hold" if all(ok) else "FAIL: a check failed"); raise SystemExit(0 if all(ok) else 1)
