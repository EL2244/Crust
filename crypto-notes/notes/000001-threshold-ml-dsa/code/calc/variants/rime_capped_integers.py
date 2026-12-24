"""Checks the rows in integers of specs/rime-capped.md against the conditions of Theorem 1 in proofs/rime-capped.md.

Run: python3 rime_capped_integers.py   (about two minutes)
It makes nothing. It reads the rows from _rime_capped_integers.json, compares them with the specification, and tests each condition with roundings
to the safe side. Three kinds of stored values enter: the divergences of Rime's sampler (rime/sampler.py on the listed variances; one is computed again), the share
of keys that pass the check (rime_capped_pass.py sets it beside an estimate by splitting), and the rates of honest runs (rime_capped_row_rates.py). The last two move bits lost and prices, and not the theorem. Each group of checks has a control that fails.
Rounds count from the message on, with spare sessions ready for the repeats, and bytes received leave out the context and the message.
"""
import importlib
import json
import re
import sys
from math import ceil, comb, exp, floor, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr, rel_entr

from _rime_capped_bound import *
from _rime_capped_mirror import *

HERE, ok = Path(__file__).resolve().parent, []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
DATA = json.loads((HERE/"_rime_capped_integers.json").read_text()); ROWS, MODELS, GAUSS = DATA["rows"], DATA["models"], dict(DATA["gauss"])
every = lambda f: all(f(o) for o in ROWS)
spoil = lambda f, **k: not any(f(dict(o, **{n: g(o) for n, g in k.items()})) for o in ROWS)      # each row fails once it is changed

print("1. the same integers in the data and the specification")
ints = lambda s: [int(x.replace("_", "").replace(",", "")) for x in re.findall(r"\d[\d_]*", s)]
def printed(text):
    out = [dict(number=i + 1) for i in range(8)]
    for block in re.findall(r"```text\nrow +([^\n]*)\n(.*?)```", text, re.S):
        names = [dict(T="t", bA="ba", bB="bb", L="l", hA="ha", hB="hb", cA="ca", cB="cb", B1="big1", B2="big2", S0="s0", **{"L'": "ratio", "L''": "fine"}).get(n, n.lower()) for n in block[0].split()]
        for v in (ints(l) for l in block[1].splitlines()): out[v[0] - 1].update(dict(zip(names[:-1], v[1:]), counts=v[len(names):]) if names[-1] == "counts" else dict(zip(names, v[1:]), **({} if len(v) == len(names) + 1 else {"length": len(v)})))
    return out
md = (HERE.parents[2]/"specs/rime-capped.md").read_text()
check("the specification's tables equal the data", printed(md) == ROWS)
check("control seen to fail: one changed digit", printed(md.replace(str(ROWS[2]["lm"]), str(ROWS[2]["lm"] - 1))) != ROWS)

print("2. grids, normalisers and ranges")
shape = lambda o: G % (o["l"]*o["ratio"]) == 0 and G//o["l"] % 2 == 0 and o["ba"] < o["bb"] and 1 <= o["ns"] <= min(4, o["k"]) and o["k"] < 2**16 and o["fine"] <= 256 and o["lm"] > 0 \
    and o["counts"][-1] == 0 and 0 not in o["counts"][:-1] and len(o["counts"]) <= 30 and 0 < o["f1"] < 1024 and 0 < o["f2"] < 1024 and 2**15 <= o["fm"] < 2**16 and 16*o["l"] > 4*o["ha"]
check("L L' divides 2 gamma_2, V_A > V_B, slots, levels and shares lie in range", every(shape)); check("control seen to fail: L = 35, where L L' does not divide 2 gamma_2", spoil(shape, l=lambda o: 35))
listed = lambda o: 50*o["q"] < 2**31 and 3*o["nc"] < 2**32 and o["m"] <= 40 and o["nb2"] <= 15 and (G//o["l"])**2*o["ba"] < 2**42*mp.ln2 and o["ha"]*o["ratio"] + o["hb"] + 3 <= 2*o["fine"]
past = dict(q=lambda o: 2**31//50 + 1, nc=lambda o: 2**32//3 + 1, m=lambda o: 41, nb2=lambda o: 16, ba=lambda o: int(2**42*mp.ln2/(G//o["l"])**2) + 1, fine=lambda o: (o["ha"]*o["ratio"] + o["hb"])//2 + 1)      # the first value past each bound
check("the six widths that the specification lists: 50 Q < 2^31, 3 nc < 2^32, m <= 40, nb2 <= 15, dA^2 < 4 ln 2 V_A and hA L' + hB + 3 <= 2 L''", every(listed))
check("control seen to fail: each of the six at the first value past its bound, where the value before holds", all(spoil(listed, **{n: g}) and every(lambda o: listed(dict(o, **{n: g(o) + (1 if n == "fine" else -1)}))) for n, g in past.items()))
def upper(o): n = normalisers(o); return n[0]**1536 >= 1 + two(-20) and min(n[1])**(6*o["m"]) >= 1 + two(-20)
lower = lambda o: min(normalisers(o)[2]) >= mpf(6)/100
check("N_A^1536 and N_B^6m pass the bounds on the normalisers by 1 + 2^-20, and both chances to keep are 0.06 or more", every(upper) and every(lower))
check("control seen to fail: cA or cB higher by 2^-26, or cA lower by 2^-8", spoil(upper, ca=lambda o: o["ca"] + (o["ca"] >> 26)) and spoil(upper, cb=lambda o: o["cb"] + (o["cb"] >> 26)) and spoil(lower, ca=lambda o: o["ca"] - (o["ca"] >> 8)))
def ranges(o):
    c, f, dA = Grid(o, 0), Grid(o, 1), G//o["l"]; n, be, W = (o["ha"] + 1)*dA, slopes(o), (49 << o["nb1"], 49 << o["nb2"]); y = 13*sqrt(2**40/o["b1"]); E = o["f1"]**2*o["b1"]*1280*W[0]**2 + o["f2"]**2*o["bb"]*1536*W[1]**2
    far = n + (o["hb"] + 1)*dA//o["ratio"]
    return all(g.KAP < 2**127 and g.D < 2**29 and g.N*g.D + g.e == g.e*q < 2**41 and (g.D + 2*g.e)**2 < 2**62 and g.e*(2*(g.h + 1)*g.D + 3*g.e) < 2**62 and b["y"] < mp.ln2 and b["tau"] <= two(-8) and b["kd"] < 2
               for g, b in ((c, round_bound(o, 0)), (f, round_bound(o, 1)))) and 2**14 <= o["bb"] - o["ba"] and o["ba"]*n < o["bb"]*q and max(W) < 2**31 and max(1280*W[0]**2, 1536*W[1]**2) < 2**63 \
        and 2**21*(o["f1"]*o["b1"]*1280*y*W[0] + o["f2"]*o["bb"]*1536*far*W[1]) + E + 2**65*o["lm"] < 2**126 and max(be)*490*256 < 2**62 and max(o["a1"]*o["x2"]*1280*4**o["nb1"], o["a2"]*o["x1"]*1536*4**o["nb2"], o["nr"]*o["x1"]*o["x2"]) < 2**126 \
        and (49*o["ba"] + o["m"]*o["bb"])*o["q"] < 2**60 and max(o["big1"], o["big2"], o["qa"]) < 2**60 and 2**40 <= 496*4**12*o["b1"] and o["x1"] <= 496*4**12 and o["x2"] <= 496*4**10
check("the arguments of Exp and all integers lie in the stated widths", every(ranges)); check("control seen to fail: bounds on coefficients eight bits wider", spoil(ranges, nb2=lambda o: o["nb2"] + 8))
short = lambda M, n, N: -N*(rel_entr(n/N, top(M)/256) + rel_entr(1 - n/N, 1 - top(M)/256))/log(2) if n/N < top(M)/256 else 0.0      # Chernoff's bound, log2
worst = lambda r: max(short(M, n, r(M, n)) for o in ROWS for M, n in ((o["l"], 1536*o["k"]), (o["fine"], 6*o["m"]*o["k"])))
check("Digits runs out with chance at most 2^%d" % ceil(worst(room)), worst(room) < -120); check("control seen to fail: with a quarter of the margin", worst(lambda M, n: 256*n//top(M) + 2*isqrt(n) + 16) > -120)
def out_of_bytes(m, room=400):
    need = [i + 1 for i in range(207, 256)] + [i + 1 for i in range(256 - m, 256)]*6
    return min(sum(log(a/256*exp(t)/(1 - (1 - a/256)*exp(t))) for a in need) - t*(room + 1) for t in np.arange(.05, -log(1 - min(need)/256), .05))/log(2)
x, y = (max(out_of_bytes(o["m"], r) + log2(o["nc"]) for o in ROWS) for r in (400, 398))
check("some sample of a key check runs out of bytes with chance at most 2^%d (this moves p_pass alone)" % ceil(x), x < -60); check("control seen to fail: with two bytes less the bound is 2^%.1f" % y, y >= -60)

print("3. samplers: log2 of delta, the mass outside the window, the least failing mass and the bound on the divergence; the largest value at 40 centres")
rng, total, direct = np.random.default_rng(1), [], []
for o in ROWS:
    line, d = [], []
    for fine in (0, 1):
        b, g = round_bound(o, fine), Grid(o, fine); end = g.N*g.D + g.e
        at = [0, 1, g.D//2, g.D - 1, g.D, 3*g.D + 7, (g.h - 1)*g.D, g.h*g.D - 1, end - 1, end - g.e, end - g.e - 1, end - g.D, end - g.D - g.e, end - 2*g.D - 3, end - g.h*g.D, end - (g.h + 1)*g.D] + [int(v) for v in rng.integers(0, end, 24)]
        v = [round_direct(g, A) for A in at]; direct.append(max(x[0] for x in v) <= b["div"] and max(x[1] for x in v) <= b["delta"]); d.append(b["div"]); line.append("%.1f, %.1f, %.1f, %.1f; %.1f" % (*(lg(b[k]) for k in ("delta", "mu", "phi", "div")), lg(max(x[0] for x in v))))
    gy, tie = two(GAUSS["%d/%d" % (2**40, o["b1"])]), 2*64*comb(20, 4)*two(-144 + 22); total.append((max(d + [gy]), 2**10*(1280*gy + tie + 1536*d[0]) + 6*o["m"]*d[1], max(GAUSS[str(o["x1"])], GAUSS[str(o["x2"])])))
    print("  row %d: coarse %s | fine %s | first part %.1f, pieces %.1f | an attempt %.1f" % (o["number"], *line, lg(gy), total[-1][2], lg(total[-1][1])))
check("each value lies under 2^-80, an attempt under 2^-59 - 2^-75, and each direct value under its bound", all(a <= two(-80) and b <= two(-59) - two(-75) and c <= -80 for a, b, c in total) and all(direct))
g = Grid(ROWS[3], 0); check("control seen to fail: with the long gap left out the divergence at centre 0 is 2^%.0f" % lg(round_direct(g, 0, False)[0]), round_direct(g, 0, False)[0] > two(-59))
check("control seen to fail: with one point less on each side of the coarse grid an attempt passes 2^-59", all(2**10*1536*round_bound(dict(o, ha=o["ha"] - 1), 0)["div"] > two(-59) for o in ROWS))
sys.path.insert(0, str(HERE.parent/"rime")); S = importlib.import_module("sampler"); v = str(ROWS[7]["x2"]); a, b = S.line(v)[0], S.line(v, 2**70)[0]; mp.prec = 300
check("a stored divergence of Rime's sampler returns (2^%.2f); control seen to fail: 2^%.0f after 2^-34 of mass moves" % (a, b), abs(a - GAUSS[v]) < .011 and b > -80)
es = [1, 2, 2**20, 2**60, 2**81, 2**84, 2**87 - 1, 2**87, 2**90] + [int(2**x) for x in rng.uniform(60, 87, 300)]; gap = [mp.exp(-e*two(-81)) - accept_bound(e)*two(-96) for e in es]
err = 2**11*(exp_error(two(-5), 0, 7) + 4*two(-127))      # a squaring at most doubles an error and adds four units
check("Accept lies under exp(theta) by 0 to 2^%.1f, inside d_0 = 2^-57, and the proved error of its Exp is under 2^%d" % (lg(max(gap)), ceil(lg(err))), min(gap) >= 0 and max(gap) < two(-71) and err < two(-73) and accept_bound(0) == 2**96)
check("control seen to fail: a series of degree 3 in its place passes d_0", max(abs(mp.exp(-e*two(-81)) - Exp(2**35*e, 11, 1, False)[1]*two(-127)) for e in es if e < 2**87) > two(-57))

print("4. admission: the product that Admit compares never passes its true value")
def true_ln(o, places, c):
    w = np.exp(1j*np.pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256); p = abs(w @ c)**2; k = lambda f, b, x: o["chi"]*f*f*b*x/2**79
    y1, y0 = 1 + o["a1"]/2**15 - k(o["f1"], o["b1"], o["x1"])*p, 1 + o["a2"]/2**15 - k(o["f2"], o["ba"], o["x2"])*p; C = np.stack([np.concatenate([-c[256 - i:], c[:256 - i]]) for i in range(256)], 1); s = 5*np.log(y1).sum()
    for row in places:
        d = np.full(256, float(o["ba"])); d[row] = o["bb"]; s += np.log(np.linalg.eigvalsh((1 + o["a2"]/2**15)*np.eye(256) - k(o["f2"], 1, o["x2"])*C.T @ (d[:, None]*C))).sum()/2
    return s
gaps, bare, seen = [], [], 0
for o in ROWS:
    for _ in range(5):
        c = np.zeros(256, int); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49); I_ = [sorted(map(int, rng.choice(256, o["m"], replace=False))) for _ in range(6)]; c_ = list(map(int, c))
        if not passes(c_): continue
        r = admit_product(o, I_, spec(c_))
        if r: t = true_ln(o, I_, c.astype(float)); gaps.append(t - log(r[0]) - r[1]*log(2)); seen += admit(o, I_, spec(c_)); r = admit_product(o, I_, [s - 4 for s in spec(c_)]); bare.append(t - log(r[0]) - r[1]*log(2))
check("on %d pairs the product lies under the full determinant by %.3f to %.3f nats, and %d are admitted" % (len(gaps), min(gaps), max(gaps), seen), min(gaps) > 0 and max(gaps) < .2 and seen >= 30)
check("control seen to fail: with a spectrum that is low by 2^-6 it lies above", max(bare) < 0)

print("5. the theorem's terms")
print("  row: T, cap | J p_ok | log2 eps_1, eps_n | Omega_0, nu at the mean, nu_Z | log2 eps_key | a, R, log2 Gamma_0/a | clipped mass | p_pass | bits lost, target | flip | log2 Lambda_s | sigma | upsilon | hat sigma | M | log2 Q, Q_a")
terms = {}
def bits_lost(o, md, pk, eps):
    pool = o["qa"]*65536*pk; lv = levels(o, pool); L = loss(o, lv, pool, eps); ls = (o["qa"]*two(21) + 2816)*two(-80); l0 = 2**24*o["qa"]*two(ceil(eps[0]) + 2) + two(-14) + 2816*two(-112.8)
    return lv, L, 41*two(-130) + 2*pool*lv[2], L[0] - log2(md["ppass"]) + 204*two(-14) + (ls + l0)/mp.ln2, ls
level = lambda h, L: h[0] >= RC.a1_of(float(h[1])/RC.widen(L))*RC.widen(L)*(1 - 1e-9)
for o, md in zip(ROWS, MODELS):
    pk, eps = p_ok(o), smoothing(o); lv, L, ek, lost, ls = terms[o["number"]] = bits_lost(o, md, pk, eps); h = hats(o)[0]; M = exp(o["lm"]/2**16); terms[o["number"]] += (pk, eps)
    print("  %d: %d, 2^%d | %.3f | %d, %d | %.1f, %.4f, %.4f | %.2f | %d, %d, %.1f | %.1g | %.2f | %.3f, %.1f | %.1f | %.1f | %.2f, %.3f | %.3f, %.3f | %.3f, %.4f | %.3f | %.2f, %.2f" % (o["number"], o["t"], md["cap"], 65536*pk, ceil(eps[0]), ceil(eps[1]),
          omega0(o), sqrt(mean_shift(o)), mp.sqrt(lv[0][-1]), lg(ek), L[1], L[2], lg(L[3]/L[1]), L[4], md["ppass"], lost, md["lost"], log2(1 + 1/(M - 1)), lg(ls), sqrt(o["x1"])/1024, sqrt(o["x2"])/1024, 1 - o["f1"]/1024, 1 - o["f2"]/1024, *h, M, log2(o["q"]), log2(o["qa"])), flush=True)
T = lambda o: terms[o["number"]]
check("J p_ok is at most 4, eps_1 under 2^-1500, eps_n under 2^-20, eps_key under 2^-124 with 40 levels, the clipped mass under 1/2", every(lambda o: 65536*T(o)[5] <= 4 and T(o)[6][0] < -1500 and T(o)[6][1] < -20 and T(o)[2] <= two(-124) and T(o)[1][4] <= .5))
check("the bits lost stay within the target, and the widths that are left lie on or over the line of the proof's section 5", all(T(o)[3] <= md["lost"] and level(hats(o)[0], md["lost"]) for o, md in zip(ROWS, MODELS)))
check("control seen to fail: M lower by 1% in its logarithm, or twice the attempts and responses", all(bits_lost(dict(o, **k), md, *T(o)[5:])[3] > md["lost"] for o, md in zip(ROWS, MODELS) for k in (dict(lm=o["lm"]*99//100), dict(q=2*o["q"], qa=2*o["qa"]))))
check("control seen to fail: budgets higher by a tenth leave widths under the line; a bound on the score higher by 1% passes J p_ok = 4", not any(level(hats(dict(o, big1=o["big1"]*11//10, big2=o["big2"]*11//10))[0], md["lost"]) for o, md in zip(ROWS, MODELS)) and 65536*p_ok(dict(ROWS[0], s0=ROWS[0]["s0"]*101//100)) > 4)
x = float(ln_cdf(10**7, 30, mpf(2)/10**5)); from scipy.stats import binom; y = binom.logcdf(30, 10**7, 2e-5); check("control: the bound on a binomial tail is %.2f beside the exact %.2f" % (x, y), y <= x < y + .1)
holds = lambda o: o["big1"] >= 256*(49.01*(o["q"] + 5*sqrt(o["q"])) + 16*o["ns"]*1960) and o["big2"] >= 49*((256 - o["m"])*o["ba"] + o["m"]*o["bb"])/256*(o["q"] + 18*sqrt(o["q"])) + 16*o["ns"]*1960*o["bb"]
check("the budgets hold the mean charge of Q responses, their spread and the slots of 16 sessions", every(holds)); check("control seen to fail: at Q higher by 1%", spoil(holds, q=lambda o: o["q"]*101//100))
floor_ = max(2**24*T(o)[2]/md["ppass"] for o, md in zip(ROWS, MODELS)); check("the key check adds at most 2^%.1f to the bound at Q_g = 2^24" % lg(floor_), floor_ < two(-99))

print("6. sizes and prices on the stored rates\n  row: groups, lenA, lenB | draws per nonce | admitted, named, kept and decoded, combined | attempts | kB sent, received | rounds | signatures from Q and from Q_a over the cap")
use = {}
for o, md in zip(ROWS, MODELS):
    t, lA, lB, n = o["t"], 768 + enc_len(o["l"], 1536), enc_len(o["fine"], 6*o["m"]), normalisers(o); dB = G//o["l"]//o["ratio"]; bits_, own = 2*ceil(o["k"]/8), float(n[3])
    keep = own**t*(1 - 2*ndtr(-o["fine"]/2*dB/sqrt(t*(2**40/o["ba"] - 2**40/o["bb"]))))**(6*o["m"]); c = md["fits"]*RC.pz(sqrt(t*2**40/o["b1"]))**1280
    s = RC.session(keep*md["admitted"]*md["named"]*exp(-t*o["lm"]/2**16), c, o["k"], o["ns"], lA + lB*md["named"]*own, 16 + 3041, 5*16 + 224 + bits_ - o["k"]/4, 1); use[o["number"]] = s[3]*2**md["cap"], s[2]*2**md["cap"]
    down = s[6]*(5*73 + 1 + 224*t + (lA + (lB*own**t + 2)*md["named"])*o["k"] + bits_) + 75*s[3]      # the lengths of Table 1: a vector for each kept attempt, a sum for each live one
    print("  %d: %d, %d; %d, %d | %.2f | %.3f, %.3f, %.3f, %.3f | %.1f | %.1f, %.1f | %.1f | %.3f, %.3f" % (o["number"], group(o["l"]), group(o["fine"]), lA, lB, 1/n[2][0], md["admitted"], md["named"], keep, c, s[2], s[0]/1e3, down/1e3, s[1], o["q"]/s[3]/2**md["cap"], o["qa"]/s[2]/2**md["cap"]))
serves = lambda o: o["q"] >= use[o["number"]][0] and o["qa"] >= use[o["number"]][1]
check("on these rates both counts serve the cap", every(serves)); check("control seen to fail: Q lower by 3%, or Q_a lower by 3%", spoil(serves, q=lambda o: o["q"]*97//100) and spoil(serves, qa=lambda o: o["qa"]*97//100))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
