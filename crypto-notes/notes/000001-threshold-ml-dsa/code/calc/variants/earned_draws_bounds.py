"""Evaluates the lemmas on draws and programs in proofs/rime-earned-premises.md at the rows of specs/rime-earned.md and at the other rows of Table 6 in proofs/rime-earned.md.

Run: python3 earned_draws_bounds.py   (a few seconds)
No stored divergence enters: one value of Rime's sampler takes the bound 2^-92.43 that holds at each variance in range, and Round the bound of specs/rime-capped.md, section 12, at 300 bits.
Part 3 tests one lemma on made-up values. Each group of checks has a control that fails.
"""
import importlib
import json
import random
import re
import sys
from pathlib import Path

from _glaze_groups import key_of
from _rime_earned_bound import *

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
BASE = json.loads((HERE/"_rime_earned_integers.json").read_text())["rows"]
sys.path.insert(0, str(HERE.parent/"rime")); S = importlib.import_module("sampler")
A, ONE_VALUE = 2**14, two(-92.43)
grids = lambda o: ((o, 0), (centred(o), 0), (o, 1))

def by_rule():
    """The rows of Table 6 that no specification writes, with weights rounded to nearest, the margins 2^-30 and 2^-27, and the least windows at 2^-84."""
    out = []
    for m in re.finditer(r"^\| (\d+) \| (65|87)[^|]*\| ([\d,; ]+) \| (\d+), (\d+), (\d+), (\d+); (\d+) \|", (HERE.parents[2]/"proofs/rime-earned.md").read_text(), re.M):
        if int(m[1]) in [o["number"] for o in BASE]: continue
        b1, bw, ba, bb = (round(2**40/int(x.replace(",", ""))**2) for x in m[3].split(";"))
        o = dict(number=int(m[1]), format=int(m[2]), b1=b1, bw=bw, ba=ba, bb=bb, l=int(m[4]), ratio=int(m[5]), fine=int(m[6]), m=int(m[7]), l0=int(m[8]), ha=20, hw=20, hb=20)
        dA = G//o["l"]; c = lambda v, d, e: int(two(64)*d/(mp.sqrt(2*mp.pi*v)*(1 + rip(v, d))*(1 + two(-e))))
        o.update(ca=c(two(40)/ba, dA, 30), cw=c(two(40)/bw, G//o["l0"], 30), cb=c(two(40)*(bb - ba)/bb**2, dA//o["ratio"], 27))
        for h, k in (("ha", 0), ("hw", 1), ("hb", 2)): o[h] = next(x for x in range(4, 20) if round_bound(*grids(dict(o, **{h: x}))[k])["div"] < two(-84))
        out.append(o)
    return out
RULE = by_rule(); ALL = [("E", o) for o in BASE] + [("rule", o) for o in RULE]

def attempt(o):
    """The three bounds on Round, the chance to keep, and the logarithms of the divergences of one try, of a kept nonce and of an attempt."""
    c, w, f = (round_bound(*x)["div"] for x in grids(o)); l = l1(o); tie = 64*comb(4*l, 4)*two(-144); keep = normalisers(o)[3][0]*(1 - two(-1000))
    one = 256*l*ONE_VALUE - A*mp.log1p(-tie)/(A - 1) + 256*l*c + 256*w; x = mp.expm1((A - 1)*min(one, 1))
    nonce = mp.log1p(x/(keep*(1 - two(-10))))/(A - 1)
    return c, w, f, keep, one, nonce, nonce + l*o["m"]*f, x <= two(-22)*keep
def in_range(o):
    n = normalisers(o); s = scored(o)
    return all(g.KAP < 2**128 and g.N > 2*g.h and g.D > 2*g.e and g.N*g.D + g.e == g.e*q < 2**41 and (g.D + 2*g.e)**2 < 2**59 and g.e*(2*(g.h + 1)*g.D + 3*g.e) < 2**56 and b["y"] < mp.ln2 and b["tau"] <= two(-8) and b["phi"] > max(two(least), b["delta"] + 2*g.h*b["alpha"])
               for least, (g, b) in zip((-30.1, -30.1, -27.1), ((Grid(*x), round_bound(*x)) for x in grids(o)))) and o["ba"]*(o["ha"] + 1)*(G//o["l"]) < o["bb"]*q and o["bw"] <= o["ba"] < o["bb"] \
        and n[0]**(256*s)*n[1]**256 >= 1 + two(-20) and n[2]**(s*o["m"]) >= 1 + two(-20) and min(n[3]) >= mpf(6)/100 and 1 <= 4*2**40//o["b1"] and 2**40 <= 496*4**12*o["b1"]

print("1. draws of an attempt\n  file, row | hA, hW, hB | log2 of the bound on Round: coarse, row 0, fine | chance to keep | log2: a try, a kept nonce, an attempt")
T = []
for name, o in ALL:
    t = attempt(o); T.append(t); print("  %s %d | %d, %d, %d | %.1f, %.1f, %.1f | %.3f | %.1f, %.1f, %.1f" % (name, o["number"], o["ha"], o["hw"], o["hb"], *map(lg, t[:3]), t[3], *map(lg, t[4:7])), flush=True)
top_ = lambda n: ceil(10*max(lg(t[6]) for (m, _), t in zip(ALL, T) if m == n))/10
check("all %d rows meet conditions (i) to (v) on each grid, with phi over 2^-30.1, 2^-30.1 and 2^-27.1, the range of First, the margins 1 + 2^-20, the floor 0.06 and the condition of the lemma on a kept draw" % len(ALL), len(ALL) == 17 and all(in_range(o) for _, o in ALL) and all(t[7] for t in T))
check("an attempt lies within 2^%.1f on the nine rows and 2^%.1f on the eight by rule, under 2^-68 and 2^-59" % tuple(map(top_, ("E", "rule"))), all(t[6] < two(dict(E=-74.6, rule=-75)[m]) for (m, _), t in zip(ALL, T)))
check("control seen to fail: with four points less on each side of the coarse grid an attempt passes 2^-59, and cA higher by 2^-25, or cW by 1.5 2^-30, leaves the range", all(attempt(dict(o, ha=o["ha"] - 4))[6] > two(-59) and not in_range(dict(o, ca=o["ca"] + (o["ca"] >> 25))) and not in_range(dict(o, cw=o["cw"] + (3*o["cw"] >> 31))) for _, o in ALL))

print("2. vectors of the key: class or row | least and largest variance | most bits of a string, room | log2 of the price of a vector; of the hidden ones")
def vector(l, k): return 256*(l + k)*ONE_VALUE - A*mp.log1p(-64*comb(4*(l + k), 4)*two(-144))/(A - 1)
def room_(l, k, pairs): lanes = 4*(l + k); return max(48*lanes + 177 + 4*(l*sum(S.ladder(*a)) + k*sum(S.ladder(*b))) for a, b in pairs), 1088*(lanes//8)
V = []
for o in BASE:
    if groups(o): continue
    l, k = l1(o), scored(o) + 1; v = [(o["x1"], 1), (o["x2"], 1)] if fixed(o) else AB.draws(o); hidden = 1 + sum(comb(holders(o), z) for z, _, _ in o["sizes"])
    V.append(("row %d" % o["number"], v, *room_(l, k, list(zip(v[::2], v[1::2]))), vector(l, k), hidden*vector(l, k), 256*(l + k)*(1 if fixed(o) else 2**holders(o))*two(-80)))
for name, key, g in [("%d of %d, h = %d" % (o["t"], o["n"], o["h"]), key_of(o["t"], o["n"], o["h"]), holders(o)) for o in BASE if groups(o)]:
    v = [(8192*g*g, 1)]*2 + [(key.steps(z, r), 1) for z in key.alpha for r in (.7, .45)]; inner = g + sum(comb(g, z)*key.omega[z] for z in key.alpha)
    V.append((name, v, *room_(7, 8, list(zip(v[::2], v[1::2]))), vector(7, 8), inner*vector(7, 8), two(-69.5)))
for x in V: print("  %s | %.3g, %.3g | %d, %d | %.1f; %.1f" % (x[0], min(a/b for a, b in x[1]), max(a/b for a, b in x[1]), x[2], x[3], lg(x[4]), lg(x[5])))
check("each variance lies in 1/4 to 496 4^12, each string holds its fair bits, a vector costs under 2^-80.4, and the hidden vectors under their terms (2^-69.5 on small groups)",
      all(all(b <= 4*a <= 4*496*4**12*b for a, b in x[1]) and x[2] <= x[3] and x[4] < two(-80.4) and x[5] <= x[6] for x in V))
check("control seen to fail: strings shorter by one block do not hold the bits on rows 5 and 12", all(x[2] > x[3] - 1088 for x in V if x[0] in ("row 5", "row 12")))
check("892 copies cost under 2^-70, and the hop on a zero polynomial stays under 2^-200 at the price 2^-69.5; control seen to fail: at order 64", 892*vector(7, 8) < two(-70) and mp.exp(two(-69.5))*two(-201.5*(1 - 1/A)) < two(-200) < two(-201.5*(1 - 1/64)))
first = lambda o: 192*l1(o) + 177 + 4*l1(o)*sum(S.ladder(2**40, o["b1"]))
print("  First reads at most %d words" % max(first(o) for _, o in ALL))
def pools(a): return max(45*a + 59, 0) < 45*a + 60 and 45*a + 60 + (a - 1) + 59 < 46*a + 119 and 46*a + 119 + 2*(a - 1) + 59 < 48*a + 177 and 9*a + (a - 1) + 35*a < 45*a
check("on 20, 28, 44 and 60 lanes each window lies in its pool; a draw fails with chance under 2^-125.7, 2^-123.6, 2^-120.9 and 2^-119; control seen to fail: three ties",
      all(map(pools, (20, 28, 44, 60))) and all(64*comb(a, 4)*2.0**-144 < 2.0**x for a, x in ((20, -125.7), (28, -123.6), (44, -120.9), (60, -119))) and 64*comb(20, 3)*2.0**-108 > 2.0**-100)

print("3. a kept draw, on random distributions with three values and a failure")
rnd = random.Random(1); seen = []
moment = lambda P, Q: sum(p**A*r**(1 - A) for p, r in zip(P, Q))
for _ in range(300):
    k = mpf(rnd.uniform(.05, .95)); Q = [mpf(rnd.random()) for _ in range(3)]; Q = [k*x/sum(Q) for x in Q]; P = [x*(1 + two(-rnd.uniform(27, 40))*rnd.uniform(-1, 1)) for x in Q]
    x = moment(P + [1 - sum(P)], Q + [1 - k]) - 1; y = moment([p/sum(P) for p in P], [r/k for r in Q]) - 1
    if x <= two(-22)*k: seen.append((y <= x/(k*(1 - two(-10))), y <= x))
g24 = (1 - two(-24))**A - 1 + A*two(-24)
check("on %d pairs the kept moment lies under the bound, and g(-2^-24) = 2^%.2f passes 2^-22; control seen to fail: with no factor for the chance to keep, on %d pairs" % (len(seen), lg(g24), sum(not b for _, b in seen)), len(seen) > 200 and all(a for a, _ in seen) and g24 > two(-22) and not all(b for _, b in seen))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
