"""Constants and losses for proofs/rime-earned-renewal.md: earned responses on a key that is renewed.

Run: python3 earned_renewal_terms.py   (from code/calc/variants; needs numpy, scipy, numba and mpmath; about a minute)
A generation has N places, r of them exposed and g = N - r others, and m = N - T + 1. Rows are those of kind 3 in specs/rime-earned.md, in integers and at J p_ok = 4, and the stored rows at wider copies.
"""
import importlib
import json
import sys
from fractions import Fraction as Fr
from functools import cache
from itertools import combinations
from math import comb, exp, lcm, log2
from pathlib import Path

from mpmath import mp, mpf

import _rime_earned as RE
import _rime_earned_nearer_bound as NB
from _earned_larger_groups import Stored
from _group_keys import KEYS
from group_keys_key import generation

HERE, ok, RHO, Q, P = Path(__file__).resolve().parent, [], ("0.7", "0.45"), 8380417, 2**20 - 3
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
lg = lambda x: float(mp.log(x, 2))

print("1. masks and unions")
def short(bits, below, blocks, need=1792):
    n = blocks*136*8//bits; k = n - need + 1; return n, lg(mp.binomial(n, k)*(1 - mpf(below)/2**bits)**k)
check("modulo q, 40 blocks hold %d values of 23 bits, and fewer than 1,792 lie below q with chance under 2^%.0f; control: 34 blocks modulo p' hold %d values of 20 bits, at 2^%.0f; 39 blocks give 2^%.0f"
      % (*short(23, Q, 40), *short(20, P, 34), short(23, Q, 39)[1]), short(23, Q, 40)[1] < -440 and -705 < short(20, P, 34)[1] < -700 and short(23, Q, 39)[1] > -200)
pairs = 25*sum(comb(24, s - 1) for s in range(17, 26)); out = lg(pairs*(7680*mp.exp(-200))**(1 - mpf(2)**-14))
check("all sizes at 17 of 25 have 2^%.1f pairs of a place and a set, and some rest fails the range test with chance under 2^%.1f" % (log2(pairs), out), pairs < 2**25 and out < -250)
strings = lambda g, h: 2*sum(comb(g, z) for z in range(1, h + 1)) + comb(g, 2) + 3*g + 3
check("hidden strings of a deal among 25 unexposed places, log2, for h = 5, 6 and 9: %.1f, %.1f, %.1f; control: 1,088 among nine at h = 9" % tuple(log2(strings(25, h)) for h in (5, 6, 9)), strings(25, 5) < 2**18 and strings(25, 6) < 2**19 and strings(25, 9) < 2**23 and strings(9, 9) == 511 + 511 + 36 + 30)

print("2. class | rho^2 times the price of a generation at r = 16, 12, 8, 4, 0, worse part | generations that fit | inner copies at r = 0 | log2 Lambda_emb, draws | alpha_1")
theta = lambda v: 2*mp.nsum(lambda x: mp.exp(-2*mp.pi**2*v*x*x), [1, 9]); iota = lambda v: mp.log1p(theta(v)) - mp.log1p(-theta(v))
less = lambda k, z, w, rho: Fr(-(-k.alpha[z]*Fr(w)*Fr(rho)**2*1024//1) - 4, 1024)/Fr(rho)**2
price = lambda k, r, w=1: max(sum(Fr(comb(k.m, z)**2*k.omega[z], comb(k.n - r, z))/less(k, z, w, x) for z in k.alpha) for x in RHO)
edge = lambda k: max(2*sum(comb(k.m - 1, z - 1)*k.omega[z]/less(k, z, 1, x) for z in k.alpha)/Fr(x)**2 for x in RHO)/1024
CLASSES = {"17 of 25, h = %d" % h: KEYS[17, 25, h] for h in (3, 4, 5)} | {"17 of 25, h = %d, chained, %s" % (h, t): Stored(h, t) for h in range(5, 10) for t in ("17", "mix")} | {"13 of 19, h = %d" % h: KEYS[13, 19, h] for h in (2, 3)}
sys.path.insert(0, str(HERE.parent/"rime")); ladder = importlib.import_module("sampler").ladder      # Rime's sampler
fits = lambda k, w, size=952: all(3057 + 28*sum(ladder(v[0], 1)) + 32*sum(ladder(v[1], 1)) <= 8*size for z in k.alpha for v in [[int(less(k, z, w, x)*Fr(x)**2*1024 + 4) for x in RHO]])
VECTOR, LOOK, good = 3840*2.0**-92.43 + 2.0**-117, {17: Fr(1920, 9*900**2 - 4), 13: Fr(1920, 7*1050**2 - 4)}, True
for name, k in CLASSES.items():
    rs = [k.t - 1, *[r for r in (12, 8, 4, 0) if r < k.t - 1]]; n = sum(comb(k.n, z)*k.omega[z] for z in k.alpha); rank = max(comb(k.n - r, k.m) for r in range(k.t))
    emb, draws = lg(3840*((n + 2*k.n)*iota(4) + rank*iota(mpf(1)/float(edge(k))))), log2((n + k.n)*VECTOR)
    good &= price(k, k.t - 1) + LOOK[k.t] < 1 and n < 2**25 and emb < -74 and draws < -54.5 and all(fits(k, w) for w in (1, 2, 3, 4, 8)) and all(w*price(k, r, w) <= price(k, r) for r in range(k.t) for w in (2, 3, 4))
    print("   %s | %s | %s | %d | %.1f, %.1f | %g" % (name, " ".join("%.4f" % price(k, r) for r in rs), " ".join("%d" % (1/price(k, r)) for r in rs), n, emb, draws, k.alpha[1]))
check("on each class the price at T - 1 and the look of slot 0 sum to under 1, inner copies number under 2^25, Lambda_emb is under 2^-74, draws cost under 2^-54.5, the sampler holds its fair bits up to w = 8, and w = 2, 3, 4 divide the price by w or more", good)
check("control: the prices on fives, 0.9994, 0.2446, 0.1381, 0.0946 and 0.0712; chained classes have alpha_1 at most that of fives", all(0 <= y - price(KEYS[17, 25, 5], r) < 1e-4 for r, y in ((16, .9994), (12, .2446), (8, .1381), (4, .0946), (0, .0712))) and all(k.alpha[1] <= KEYS[17, 25, 5].alpha[1] for n, k in CLASSES.items() if "chained" in n))

print("3. bits lost on MLWE at 2^44 attempts of each unexposed place: rows | r = T - 1, 12, 8, 0 | largest log2 of the terms of the key, clipped mass, nu_Z^2 / 2 ln M")
m_of = lambda o: o["n"] - o["th"] + 1
NB.den_of = lambda o: lcm(*range(1, m_of(o) + 1))
NB.g_of = lambda o: o["n"] - o["r"]
NB.low_of = lambda o: o["t"] - o["r"]
NB.held = lambda o: range(NB.low_of(o), min(o["t"], NB.g_of(o)) + 1)
count = lambda o, t: NB.g_of(o)*comb(NB.g_of(o) - 1, t - 1)*comb(o["r"], o["t"] - t)
NB.ell_at = lambda o, t: round(log2(sum(count(o, u) for u in NB.held(o))) + .05, 1)
NB.lam_s = lambda o, qa=NB.QA: NB.g_of(o)*qa*NB.two(-59) + 2**10*NB.two(-54.5)
NB.costs = cache(NB.costs)      # equal shares of the union give all t the same levels
done = {}
def lost(o, a, R, mask):
    """Rows with equal integers are read once."""
    key = json.dumps([{k: v for k, v in o.items() if k not in ("number", "eps")}, NB.KAPPA, a, R, mask], sort_keys=True)
    if key not in done: done[key] = NB.lost(o, 4/NB.offsets(o), o["eps"], a, R, mask)
    return done[key]
def line(rows, kappa, a, R, mask):
    NB.KAPPA, got, key, clip, top = kappa, [], -999, 0, 0
    for r in (rows[0]["th"] - 1, *[x for x in (12, 8, 0) if x < rows[0]["th"] - 1]):
        at = [dict(o, r=r) for o in rows]; assert all(sum(count(o, t)*2.0**-NB.ell_at(o, t) for t in NB.held(o)) <= 1 and max(NB.ell_at(o, t) for t in NB.held(o)) <= 30 for o in at)
        t = [lost(o, a, R, mask) for o in at]; got.append(float(max(x[0] for x in t)))
        key, clip, top = max(key, lg(NB.key_terms(at, [x[2] for x in t]) + len(at)*NB.two(-250))), max(clip, max(float(x[3]) for x in t)), max(top, max(float(x[4]/(2*o["lm"]*NB.two(-16))) for x, o in zip(t, at)))
    return got, key, clip, top
base = {o["number"]: dict(o, th=o["t"], vs=1) for o in json.loads((HERE/"_rime_earned_integers.json").read_text())["rows"] if o["kind"] == 3}
jobs = [("row %d, %s" % (n, "masked sums" if mask else "each response alone"), [base[n]], 130, a, 32, mask) for n, a, mask in ((13, 1024, True), (14, 1024, True), (14, 1024, False), (17, 2048, True))]
seen = {}
for name, rows, *how in jobs:
    for o in rows: o["eps"] = o.get("eps") or NB.smoothing_of(o)
    seen[name] = x = line(rows, *how); print("   %s | %s | %.1f, %.0e, %.4f" % (name, " ".join("%.2f" % y for y in x[0]), *x[1:]), flush=True)
check("control: at r = T - 1 the rows lose the 2.0 bits of the specification", all(abs(x[0][0] - 2) < .04 for x in seen.values()))
check("at each r the terms of the key lie under 2^-124, the clipped mass under 1/2 and nu_Z under (2 ln M)^(1/2), and eps_n at half of the covariance under 2^-30", all(x[1] < -124 and x[2] < .5 and x[3] < 1 for x in seen.values()) and all(o["eps"][2] < -30 for _, rows, *_ in jobs for o in rows))

print("4. stored rows at wider copies, T - 1 places exposed, 2^44 attempts summed over the generations: T of N, h, w | kB sent; modulo q | bits lost | log2 terms of the key, eps_1, eps_n | clipped mass | m_0 at the integers over that of the row")
wide, good = json.loads((HERE/"_earned_keys_rows.json").read_text()), True
for t, n, h, w in ((17, 25, 5, 2), (17, 25, 5, 3), (13, 19, 3, 2), (13, 19, 3, 3)):
    r, k = wide["%d|%d|%d|%d|two" % (t, n, h, w)], KEYS[t, n, h]; r = dict(r, at=tuple(r["at"])); x, s, wt = RE.exact(r), RE.smooth(r), k.weights(t)
    m0 = max(sum(c*wt[p]**2*(less(k, p[0], w, y) + Fr(4, 1024)/Fr(y)**2) for p, c, _ in k.terms(t)[1]) for y in RHO); good &= x["mlwe"] < 2.03 and x["key"] < -124 and s[0] < -1500 and s[1] < -20 and x["clip"] < .5 and m0 <= r["m0"] and r["pick"][1]/r["pick"][0] <= exp(r["lm"]) and r["pick"][0]*(exp(r["lm"]) - 1) > 1 and 1/r["draws"] > .06
    print("   %d of %d, %d, %d | %.0f; %.0f | %.2f | %.1f, %.0f, %.0f | %.0e | %.4f" % (t, n, h, w, r["kB"], r["kB"] + .672*r["rel"], x["mlwe"], x["key"], *s, x["clip"], m0/r["m0"]), flush=True)
check("these rows meet the conditions on parameters, with g / k at most M, k (M - 1) over 1 and a nonce kept with chance over 0.06 on the model", good)

print("5. one renewal from T of N to T of N on groups of h, with all N old places as dealers, kB: T of N, h | a new place sends; receives | a dealer sends")
def renewal(t, n, h):
    """The most bytes of a new place and of a dealer: the rounds among the new places with 28 bytes of test values and the signature kept, and one parcel from each dealer. A new place receives no seed that it deals."""
    sent, got = generation(n, h, 28 - 64, 0); dealt = [0]*n
    for x, g in enumerate(combinations(range(n), h)): dealt[g[x % h]] += 1
    head, points = 2 + 64*n + 4627, [sum((j - i) % n >= t - 1 for i in range(n)) for j in range(n)]
    return sent + 4627, max(got - 32*(dealt[j] - min(dealt)) + n*(1568 + head) + points[j]*4480 for j in range(n)), n*1568 + (n - t + 1)*4480 + head
for t, n, h in ((17, 25, 5), (17, 25, 3), (13, 19, 3)): print("   %d of %d, %d | %.0f; %.0f | %.0f" % (t, n, h, *(x/1e3 for x in renewal(t, n, h))))
ran = [json.loads(l) for l in (HERE/"../../../benchmarks/rows/rime-earned.jsonl").read_text().splitlines()]
at = lambda what, row: next(r["value"] for r in ran if r["what"] == what and r["setting"].get("row") == row)
check("control: the same count of the five rounds gives the bytes of key generation on rows 14 and 17 as measured, less the file", all(generation(25, h, 736*8 + 32, 640*7*8) == (at("bytes-keygen", row), at("in-bytes-keygen", row) - at("file-bytes", row)) for row, h in ((14, 5), (17, 3))))
print("%d of %d checks hold" % (sum(ok), len(ok)))
raise SystemExit(not all(ok))
