"""What earned responses in one stage send for a set that is named with the message, by rounds, at 17 of 25 beside 16 corrupt parties.

Run: python3 corner_one_stage_costs.py [--all [--new]]
Rows are stored in _corner_one_stage_rows.json (--all searches them again, in about twenty minutes on two cores). Each run reads them at their M rounded up, and some of them by the formulas of the theorem.
A stored row keeps the tilt and the bound of its search, and the run prints the chance that a check fails at this bound, from the bounds that corner_one_stage_check.py stores.
"""
import json
import sys
from functools import lru_cache
from math import comb, exp, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _corner_one_stage as OS
import _earned_wider_menu as W
import earned_nearer_menus as EM
from _earned_larger_groups import Stored

STORE, ok = Path(__file__).resolve().parent/"_corner_one_stage_rows.json", []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
SIZES, FRONTS = (17, 18, 19, 21, 25), (0, .05, .1, .15, .2, .3, .4, .5, .6, .7, .85, 1)
WAYS = {"whole": (18, 2, (2.15, 2.5, 3.2, 3.5, 4.2, 5)), "halves": (22, 3, (3.2, 3.5, 4.2, 5)), "whole 14": (14, 2, (3.2,)), "whole 16": (16, 2, (3.2,)), "whole 20": (20, 2, (3.2,)), "coded": (18, 2, (2.15, 3.2)), "flags": (18, 2, (3.2,))}
@lru_cache(None)
def setting(key, size, how):
    if key[0] == 87: L, order = EM.KEYS["0.45"][2][key[2]]; return OS.Setting(87, size, 25, 9, (.7, .45), 222.1, L, order, EM.factor(key[1], size, (.7, .45)), how)
    pair, more = (5.19, 1.721), {}
    if key[1] == "menu": m0 = round(Stored(*((9, "17") if size == 17 else (6, "mix"))).variance(size) + .001, 3)
    elif key[1] == "all": m0, more = 1/9, dict(wide=25/9, bits=130)
    else: m0, more = W.factor(key[1], pair), dict(wide=W.Key(*key[1]).whole() + 8.1*25/pair[1]**2, long=1.15, bits=130)
    return OS.Setting(65, size, 25, 9, pair, 204, 1.0, (512, 32), m0, how, **more)
A, B, C, D, E = (87, (6, "17"), "two"), (87, (6, "mix"), "two"), (87, (7, "mix"), "level"), (87, (9, "17"), "two"), (87, (9, "17"), "level")
JOBS = [(k, s, "moment", w) for k in (A, B, C) for s in SIZES for w in (WAYS if k == A else ("whole", "halves"))] + [(A, s, h, w) for s in SIZES for h in ("none", "sample") for w in ("whole", "halves")] + [(k, 17, h, "whole") for k in (D, E) for h in ("moment", "sample")]
JOBS += [(k, s, h, w) for k, s in (((65, "menu"), 19), ((65, "menu"), 21), ((65, "menu"), 25), ((65, (21, 25, 16, 5)), 21), ((65, (23, 25, 16, 3)), 23), ((65, "all"), 25)) for h in ("moment", "none") for w in ("whole", "halves")]
name = lambda *j: "|".join(map(str, j))
def one(j):
    key, size, how, way = j; lnj, pre, lims = WAYS[way]; s, out, at = setting(key, size, how), {}, (118000, 27500, 65000) if key[0] == 87 else (130000, 29000, 65000)
    for lim in lims:
        r = s.climb(at, lnj, pre, lim, (0,) if way == "flags" else FRONTS, codes=OS.RM if way == "coded" else ("none",), index=3*(pre == 3))
        if r["kB"] < 1e9: at = (r["s1"], r["sa"], r["sr"]); out[name(*j, lim)] = {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in r.items() if k not in ("tot", "sv", "rows", "ok")}
    print(j, [round(r["kB"]) for r in out.values()], file=sys.stderr, flush=True); return out
def at(*j): r = json.loads(STORE.read_text()).get(name(*j)); return r and setting(*j[:3]).again(r)
def read(j): return setting(*j[:3]).lost(at(*j))
def staged(j):
    size, pre, lim, fronts = j; r = json.loads(EM.STORE.read_text())["6|17|%d|none|0.45|two" % size]; return setting(A, size, "none").best(OS.staged(87, size, r["s1"], r["sa"], r["sb"], r["sr"], r["m"]), 22, pre, lim, fronts, 3)
def solved(r, count):
    """M for another schedule on the shape, tilt and bound of the row r. count takes ln M and returns a result, the D of its schedule and the factor on the mean over challenges."""
    S = setting(A, r["T"], "moment"); cv, D, pool = OS.curves(r["nu"], *S.order, S.hs, tuple(r["tilt"][:2])), r["D"], 1
    for it in range(12):
        x, new, more = count(OS.up(OS.least(cv, r["nu"], S.low, 0, D, pool, S.room)))
        if it > 2 and new >= D and more <= pool: return x
        D, pool = new if it < 3 else min(D, new), more if it < 3 else max(pool, more)
    raise ArithmeticError("no fixed point")
if __name__ == "__main__":
    if "--all" in sys.argv:
        out = json.loads(STORE.read_text()) if "--new" in sys.argv else {}
        with Pool(1 if "one" in sys.argv else 2) as p: [out.update(x) for x in p.map(one, [j for j in JOBS if name(*j, WAYS[j[3]][2][-1]) not in out], 1)]
        STORE.write_text(json.dumps(out, indent=0, separators=(",", ":")).replace(",\n", ",").replace("[\n", "[").replace("\n]", "]").replace("{\n", "{").replace("\n}", "}").replace("},", "},\n")); sys.exit(0)
    kb = lambda x: ("%.0f" if x >= 99.5 else "%.1f") % x; both = lambda r: "%s; %s" % (kb(r["kB"]), kb(r["down"])) if r else "-"
    print("key, check, way, rounds in the mean: kB sent; received at the sizes", *SIZES)
    for k, h, w in dict.fromkeys((j[0], j[2], j[3]) for j in JOBS if j[0][0] == 87):
        for lim in WAYS[w][2]: print("  %s, %s, %s, %g:" % (k[1:], h, w, lim), " | ".join(both(at(k, s, h, w, lim)) for s in SIZES))
    print("ML-DSA-65: key, size, check, way: kB sent; received at the means of the way")
    for j in (j for j in JOBS if j[0][0] == 65): print("  %s, %d, %s, %s:" % (j[0][1], *j[1:]), " | ".join("%g: %s" % (lim, both(at(*j, lim))) for lim in WAYS[j[3]][2]))
    SJ = [(s, *x) for x in ((2, 8.05, (0,)), (2, 3.2, (0,)), (2, 3.5, (0,)), (2, 4.2, (0,)), (4, 4.2, FRONTS), (4, 5.2, FRONTS), (4, 6, FRONTS), (4, 8.05, (0,))) for s in SIZES]
    ROWS = [(k, s, "moment", w, lim) for k, w, lim in ((A, "flags", 3.2), (A, "whole", 2.15), (A, "whole", 2.5), (A, "whole", 3.2), (A, "whole", 4.2), (A, "halves", 4.2), (B, "whole", 3.2), (C, "whole", 3.2)) for s in SIZES] + [(A, s, h, "whole", 3.2) for h in ("none", "sample") for s in SIZES] + [((65, "all"), 25, "moment", "whole", 3.2), ((65, (21, 25, 16, 5)), 21, "moment", "whole", 3.2)]
    with Pool(1) as p: T, L = dict(zip(SJ, p.map(staged, SJ, 1))), dict(zip(ROWS, p.map(read, ROWS, 1)))
    print("two stages with no check, on the stored shapes of the first menu; rounds up to the flags, rounds in the mean: kB sent; received")
    for x in dict.fromkeys(j[1:] for j in SJ): print("  %d, %g:" % x[:2], " | ".join(both(T[(s, *x)]) for s in SIZES))
    print("rows: key, check, way, mean, size | m_0 | sqrt V_1; V_W; V_A | L; L_0 | G; k of g | M | K; eager; asked; D | nu_0 | chi; Omega_0 | bits lost: MLWE; ST with the flip | attempts; rounds | kB sent, of it ahead; received | log2 eps_1, eps_n; clip at the cap; draws")
    for j in ROWS:
        r, e = at(*j), L[j]; print("  %s, %s, %s, %g, %d | %.4f | %.0f; %.0f; %.0f | %d; %d | %d; %d of %d | %.4f | %d; %d; %d; %s | %.5f | %s | %.2f; %.1f | %.1f; %.2f | %s, %s; %s | %.0f, %.0f; %.0e; %.1f" % (
            j[0][1:], *j[2:], j[1], setting(*j[:3]).m0, *[r[x]/sqrt(j[1]) for x in ("s1", "sr", "sa")], *r["grid"], r["G"], *r["pick"], exp(r["lm"]), r["K"], r["E"], r["ask"], r["D"] if r["E"] < r["K"] else "-", r["nu"], "%d; %.2f" % tuple(r["tilt"][:2]), e["mlwe"], e["st"], r["attempts"], r["rounds"], kb(r["kB"]), kb(r["ahead"]), kb(r["down"]), *e["eps"], e["clip"], r["draws"]))
    over = max(L[j]["mlwe"] - setting(*j[:3]).L for j in ROWS); check("by the formulas each row loses at most %.2f bit more than it aims at, with one check counted; eps_1 under 2^%.0f, eps_n under 2^%.0f, clipped mass at the last level or the cap under %.0e; terms of the key under 2^%.1f" % (over, *[max(e["eps"][i] for e in L.values()) for i in (0, 1)], max(e["clip"] for e in L.values()), max(e["key"] for e in L.values())), over < .06 and all(e["eps"][0] < -1500 and e["eps"][1] < -20 and e["clip"] < .5 for e in L.values()))
    check("picks meet both conditions at the printed M, and draws are kept with chance 0.06 or more", all((kp == gp or gp/kp <= (m := exp(setting(*j[:3]).low*r["lm"])) and kp*(m - 1) > 1) and r["draws"] <= 16 for j in ROWS for r in [at(*j)] for kp, gp in [r["pick"]]))
    def lose(j):
        r, S = at(*j), setting(*j[:3]); w1 = S.ready(OS.shape(S.fm, S.T, r["s1"], r["sa"], r["sr"]))[1]; return S.N*comb(S.N - 1, S.T - 1)*OS.fails(S.fm, w1, *r["tilt"][:2])
    f = {j: lose(j) for j in ROWS if j[2] == "moment" and j[0][0] == 87}; check("at the stored bounds some party fails the check with chance %s on the rows at 3.2 rounds, and %.3f at most on all rows, by a union" % (", ".join("%.3f" % f[A, s, "moment", "whole", 3.2] for s in SIZES), max(f.values())), max(f.values()) < .11)
    five = sum(f[A, s, "moment", "whole", 3.2] for s in SIZES); print("a menu of these five rows passes with chance %.2f or more by a union, which adds %.2f bit to the 0.96 that each row counts" % (1 - five, log2(.96/(1 - five))))
    j = (A, 17, "moment", "flags", 3.2); print("past the count the first row loses at 2^46, 2^48, 2^50:", ", ".join("%.1f" % min(setting(*j[:3]).lost(at(*j), la, o, -68)["mlwe"] for o in os) for la, os in ((46, ((256, 32), (128, 16))), (48, ((128, 16), (64, 6))), (50, ((64, 6), (32, 6))))))
    print("a first block in one stage, with sessions in two stages opened beside it for a set that returns; rounds: kB sent at the sizes")
    for front in (.5, 1.0):
        line = []
        for s in SIZES:
            r, t, S = at(A, s, "moment", "flags", 3.2), T[s, 2, 3.2, (0,)], setting(A, s, "moment")
            def short(lm): p = r["live"]*exp(-s*lm); K = max(1, round(front/(p*r["c"]))); x = OS.plans(p, 0, r["c"], 0, r["b"], S.resp, S.fixed, 2, K)[1]; return x, max(1, int(min(x[2]/(1.25*x[3]), K//2))), r["pick"][1]/r["pick"][0]
            x = solved(r, short); miss = 1 - 1/x[6]; line.append("%.1f: %s" % (x[1]/x[6] + miss*t["rounds"], kb(x[0]/x[6]/1e3 + miss*t["kB"])))
        print("  ", " | ".join(line))
    print("relisting under a late shift, for a set that is known ahead; rounds: kB sent with no relisting (best pick), with it and no pick (blocks under a coin, chance that a block stays, mean listings at most, D), and if each block stayed at this M | two stages")
    for lim in (3.5, 4.2):
        for s in SIZES:
            r, S = at(A, s, "moment", "whole", lim), setting(A, s, "moment"); x = OS.shape(87, s, r["s1"], r["sa"], r["sr"]); c = OS.rate(87, x, S.fl, (1, 1), round(sqrt(60*320)*.45, -2), 1, 18)*OS.RE.box(87, x["s1"], sqrt(60*320)*.7) - .005
            f = lambda lm, keep, n: OS.relisted(exp(-s*lm), c, keep, x["b"], S.resp, S.fixed, lim, n)
            def listed(lm, n):      # n blocks give at most n listings, and their mean multiplies the mean over challenges
                keep = min(1, exp(S.low*lm) - 1) if n < 3 else 1 - exp(-S.low*lm); y, mean = f(lm, keep, n), sum(keep**i for i in range(n))
                if len(y) == 1: return (1e15,), 1e9, 1
                D = max(1, int(min(y[4]/(1.25*y[5]), y[2]//y[3]))); return (y[0]/1e3, n, keep, mean, D, lm), D, mean
            y = min(solved(r, lambda lm: listed(lm, n)) for n in (2, 3, 4)); print("  %g, %d sign: %s, %s (%d, %.2f, %.2f, %d), %s | %s" % (lim, s, kb(r["kB"]), kb(y[0]), *y[1:5], kb(min(f(y[5], 1, n)[0] for n in (2, 3, 4))/1e3), kb(T[s, 2, lim, (0,)]["kB"])))
    got = [T[s, 2, 8.05, (0,)]["kB"] for s in SIZES]; check("control: on the stored shapes in two stages the model returns %s (344, 113, 79, 60, 50)" % ", ".join(map(kb, got)), all(abs(a/b - 1) < .02 for a, b in zip(got, (344, 113, 79, 60, 50))))
    import earned_nearer_shorter_attempt as ES; x = [ES.lanes((b, "one", 8.05))[0] for b in ("none", "sample")]; check("control: the printed model of one stage returns %.0f and %.0f (1,228 and 427)" % tuple(x), abs(x[0]/1228 - 1) < .003 and abs(x[1]/427 - 1) < .003)
    y = [OS.Setting(87, 17, 25, 9, (.7, .45), 222.1, 2.0, (384, 32), m, h).climb((118000, 27500, 65000), 16, 2, 8.05)["kB"] for m, h in ((2.737, "none"), (2.4, "moment"), (2.4, "sample"))]
    check("at these factors, 2^16 offsets and eight rounds this model gives %.0f with no check (masked sums, ranked picks), %.0f with a check by moments and %.0f with samples" % tuple(y), y[0] < x[0] and y[1] < 1.25*x[1] and y[2] < x[1])
    def waits(r, count=20000):
        """Signatures in a row from a credit of zero, with the ceiling 16 D: the share that meets a short credit, and mean rounds with no wait counted."""
        rng, p, cr, short, rounds = np.random.default_rng(1), r["live"]*exp(-r["T"]*r["lm"]), 0, 0, 0
        for _ in range(count):
            done = False
            while not done:
                cr, rounds, done, left = min(cr + r["K"], max(r["K"], 16*r["D"])), rounds + 2, rng.binomial(r["E"], p*r["c"]) > 0, min(4, rng.binomial(r["K"] - r["E"], p))
                while left and not done:
                    n = min(r["ask"], left); short += cr < n*r["D"]; cr, left, rounds, done = max(0, cr - n*r["D"]), left - n, rounds + 1, rng.binomial(n, r["c"]) > 0
        return short/count, rounds/count
    w = [waits(at(*x)) + (at(*x)["rounds"],) for x in ROWS if x[3] != "halves"]; check("by lot, at most %.3f of the signatures meet a short credit, and rounds lie within %.2f of the count" % (max(x[0] for x in w), max(abs(x[1] - x[2]) for x in w)), max(x[0] for x in w) < .02 and max(abs(x[1] - x[2]) for x in w) < .03)
    bad = dict(at(*j), tilt=(at(*j)["tilt"][0], at(*j)["tilt"][1] + 4)); check("control seen to fail: with a bound that is 4 higher the first row loses %.0f bits" % (z := setting(*j[:3]).lost(bad)["mlwe"]), z > 10)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
