"""Menus for 17 to 25 signers on one key for 17 of 25, with all levers joined: larger groups, masked sums, 2^22 offsets and a pick that ranks by admission.

Run: python3 earned_nearer_menus.py [--all]
Rows are stored in _earned_menus_rows.json (--all searches them again, in about twenty minutes on two cores). Each run reads them by the formulas of the theorem, and sampled rows with the margin of the check.
"""
import json
import sys
from fractions import Fraction
from functools import partial
from math import ceil, comb, exp, log2, prod, sqrt
from multiprocessing import Pool
from pathlib import Path

import _earned_more_present as MP
import _earned_shorter_attempt as SA
import _rime_earned as RE
from _earned_larger_groups import Stored

STORE, checks = Path(__file__).resolve().parent/"_earned_menus_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
CLASSES, SIZES, SAMPLES = ((6, "17"), (6, "mix"), (7, "mix")), (17, 18, 19, 20, 21, 23, 25), {18: 3e5, 19: 1e6, 20: 3e6, 21: 1e7}
KEYS = {"0.45": ((.7, .45), 222.1, {"two": (2.0, (384, 32)), "level": (16.8, (32, 6))}), "0.42": ((.6, .42), 217.8, {"two": (2.0, (384, 32)), "level": (12.5, (48, 6))})}      # widths, their printed price, bits and order
def factor(c, size, pair):
    k = Stored(*c); w = k.weights(size)
    return ceil(1000*max(sum(n*w[p]**2*Fraction(k.steps(p[0], r), 1024)/Fraction(str(r))**2 for p, n, _ in k.terms(size)[1]) for r in pair))/1000
def price(c, size, how, key, level, **more):
    pair, P, by = KEYS[key]; L, order = by[level]
    k = dict(check="none", filters=[(1, 4.0, .95)], admit=(.96,)) if how == "none" else dict(n=int(SAMPLES[size]), filters=[(1, 4.5, 1.0)], admit=(.987,))
    return MP.price(87, size, 25, 44, ((pair, L),), P, m0=factor(c, size, pair), wide=320, g=9, cost=MP.masked, split=True, orders=[order], bits=133, tails=MP.tails, **k, **more)
opts = lambda size: dict(lnj=22, rank=True, picks=SA.WIDER, low=size - 16)
def climb(j): r = SA.climb(partial(price, CLASSES[1], *j, "0.45", "two"), (118000, 43000, 22000, 65000, 34), opts(j[0])); print(j, round(r["kB"], 1), file=sys.stderr, flush=True); return j, [r[x] for x in ("s1", "sa", "sb", "sr", "m")]
def one(j, shape):
    s1, sa, sb, sr, m = shape; near = [(s1 + d, sa + e, sb + f, sr, m) for d, e, f in ((0, 0, 0), (-3000, 0, 0), (3000, 0, 0), (0, -1000, 0), (0, -1000, -1000))]
    r = min((x for o in near if (x := price(*j, lever=SA.lever(at=(o[1], o[2], m, sr), **opts(j[1])), only=o, fine=190))), key=lambda x: x["kB"]); print(j, round(r["kB"], 1), file=sys.stderr, flush=True)
    return name(j), {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in r.items() if k not in ("tot", "sv")}
JOBS = [(c, s, how, key, lv) for key in KEYS for c in CLASSES for how in ("none", "sample") for lv in ("two", "level") for s in SIZES if (how == "none" or s in SAMPLES) and (key == "0.45" or s in (17, 19, 21))]
name = lambda j: "|".join(map(str, (*j[0], *j[1:])))
at = lambda *j: MP.printed(json.loads(STORE.read_text()).get(name(j)))
menu = lambda c, how, key, lv: [r for s in SIZES if (r := at(c, s, how, key, lv) or at(c, s, "none", key, lv))]
def lifted(r):
    """A sampled row with the margin of the check, which grows as rests shorten."""
    return r if r["check"] == "none" else dict(r, at=[*r["at"][:2], round(r["at"][2] + .005*sqrt(2.737/r["m0"])*.45/r["pair"][1], 4), *r["at"][3:]])
work = lambda r: r["attempts"]*1.35*(1.07 + .2*r["draws"] + r["pick"][1]/RE.fit_pool(87, *r["filt"])[1]*.005)/1e3      # seconds of a signer at the rates of rime_earned_costs.py, with no charge for ranking (0.03 ms a value in earned_nearer_costs.py)
A16 = ((CLASSES[0], "none", "0.45", "two"), (CLASSES[1], "none", "0.45", "two"), (CLASSES[1], "sample", "0.45", "two"), (CLASSES[2], "none", "0.45", "level"), (CLASSES[1], "none", "0.42", "two"))
def bits(j): return MP.lost([lifted(r) for r in menu(*j)], *KEYS[j[2]][2][j[3]][1])
if __name__ == "__main__":
    if "--all" in sys.argv:
        with Pool(2) as p:
            shape = dict(p.map(climb, [(s, "none") for s in SIZES] + [(s, "sample") for s in SAMPLES], 1)); out = dict(p.starmap(one, [(j, shape[j[1:3]]) for j in JOBS], 1))
        STORE.write_text(json.dumps(out, indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n")); sys.exit(0)
    kb = lambda x: ("%.0f" if x >= 99.5 else "%.1f") % x; M = [(c, how, key, lv) for key in KEYS for c in CLASSES for how in ("none", "sample") for lv in ("two", "level")]
    with Pool(2) as p: E = dict(zip(M, p.map(bits, M, 1)))
    print("class, check, second width, aim: kB sent; received at the sizes", *SIZES, "| bits that the menu loses on MLWE; on SelfTargetMSIS with the flip; log2 of the terms of the key")
    for j in M: print("  %s, %s, %s, %s:" % j, " | ".join("%s; %s" % (kb(r["kB"]), kb(r["down"])) if (r := at(j[0], s, *j[1:])) else "-" for s in SIZES), "| %.2f; %.1f; %.1f" % tuple(E[j][x] for x in ("mlwe", "st", "key")))
    print("core-hours of the samples at 150 ns a pair:", "; ".join("%d: %d rests, %.0e samples, %.1f" % (s, comb(24, s - 1), n, comb(24, s - 1)*n*150e-9/3600) for s, n in SAMPLES.items()))
    print("chance that all four checks pass, at two bits and at the level: %.2f, %.2f" % tuple(prod(r["pp"] for r in menu(CLASSES[1], "sample", "0.45", lv)) for lv in ("two", "level")))
    rest = MP.lost(menu(CLASSES[0], "none", "0.45", "two")[1:], 384, 32); import earned_nearer_costs as EC; J = json.loads(EC.STORE.read_text())
    for n in (0, 1e6):
        r = J[EC.name((45, "two", 6, n))]; e = EC.read(r, orders=[(384, 32)]); paid = -log2(r["pp"]*(.98 if n else 1))
        print("the first menu with the row of earned_nearer_costs.py for 17 (%.0f kB): bits lost %.2f; terms of the key 2^%.1f" % (r["kB"], max(e["mlwe"], rest["mlwe"] + paid), log2(2**e["key"] + 2**rest["key"])))
    print("rows: class, check, aim, size | m_0 | sqrt V_1; V_W; V_A; V_B | L, L', L'', m; L_0 | G; k of g | M, rounded up | K; D | mean nu | chi nu^2, Omega_0 | key passes | attempts, rounds | s of one core for a signer | log2 eps_1, eps_n")
    worst = [-1e9, -1e9]
    for c, how, _, lv in A16[:4]:
        for s in SIZES:
            if not (r := at(c, s, how, "0.45", lv)): continue
            e = MP.narrow(r); worst = [max(a, b) for a, b in zip(worst, e)]
            print("  %s, %s, %s, %d | %.3f | %.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %d; %d of %d | %.4f | %d; %d | %.4f | %d, %.1f | %.2f | %.1f, %.1f | %.2f | %.0f, %.0f" % (c, how, lv, s, r["m0"], *[r[x]/sqrt(s) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3],
                  r["G"], *r["pick"], exp(r["lm"]), r["K"], r["D"], r["nu"], r["chi"], r["om"], r["pp"], r["attempts"], r["rounds"], work(r), *e), flush=True)
    print("s of one core for a signer from 18 signers on, least and most, on five menus, the first being that of Table A10:", "; ".join("%.2f, %.2f" % (min(x), max(x)) for c, *j in A16 for x in [[work(r) for r in (at(c, s, *j) for s in SIZES[1:]) if r]]))
    check("eps_1 lies under 2^%.0f, and eps_n at half of the covariance under 2^%.0f" % tuple(worst), worst[0] < -1500 and worst[1] < -20)
    check("menus with no check lose at most 0.1 bit over their aim, and all keep the terms of the key under 2^-123.9, the clipped mass under 1/2 and SelfTargetMSIS over the price of MLWE less its loss", all(e["key"] < -123.9 and e["clip"] < .5 and MP.ST[87] - e["st"] > KEYS[j[2]][1] - e["mlwe"] and (j[1] != "none" or e["mlwe"] < KEYS[j[2]][2][j[3]][0] + .1) for j, e in E.items()))
    check("each pick meets both conditions at the printed M, and each row keeps a draw with chance 0.06 or more", all(MP.fits_pick(r) and r["draws"] <= 16 for j in JOBS for r in [at(*j)]))
    r = at(CLASSES[1], 19, "none", "0.45", "two"); bad = MP.lost([r], 384, 32, mask=False)["mlwe"]; check("control seen to fail: the row for 19, read with each response seen alone, loses %.0f bits" % bad, bad > 10)
    x = MP.price(87, 17, 25, 44, (((.7, .45), 2.0),), 222.1, m0=2.737, wide=320, check="none", filters=[(1, 4.0, .95)], admit=(.96,), only=(118000, 42000, 22000, 65000, 41), fine=180)["kB"]; check("control: with no lever the search returns %.0f kB (511)" % x, abs(x/511.2 - 1) < .003)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
