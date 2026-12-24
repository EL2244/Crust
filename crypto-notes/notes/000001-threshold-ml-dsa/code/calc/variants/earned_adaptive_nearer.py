"""What the guess of the corrupt set costs the five changes of proofs/rime-earned-nearer.md at 17 of 25, on the widths (0.7, 0.5).

Run: python3 earned_adaptive_nearer.py [--all]   (under a minute; --all searches the rows again, in about ten)
Rows are stored in _earned_adaptive_nearer.json and read by the formulas of earned_nearer_costs.py and earned_nearer_menus.py. The price 227.0 is that of proofs/glaze-narrower-key.md.
"""
import json
import sys
from fractions import Fraction as Fr
from math import ceil, comb, exp, lcm, log2, sqrt
from pathlib import Path

import numpy as np

import _earned_adaptive_nearer as X
import earned_nearer_costs as NC
import earned_nearer_menus as EM
import group_keys_key as gk
from _earned_larger_groups import Stored

STORE, checks, LEVEL, GUESS = Path(__file__).resolve().parent/"_earned_adaptive_nearer.json", [], 203.8, log2(comb(25, 16))
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
EM.KEYS["0.5"] = (X.PAIR, X.PRICE, {"room": (.7, (1024, 32)), "two": (2.0, (384, 32))})
SIZES, short = (17, 18, 19, 21, 25), lambda r: {k: float("%.6g" % v) if isinstance(v, (float, np.floating)) else v for k, v in r.items() if k not in ("tot", "sv")}
shape = lambda r: "%.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %d of %d | %.4f; %d; %d" % (*[r[x]/sqrt(r["T"]) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], *r["pick"], ceil(1e4*exp(r["lm"]))/1e4, r["K"], r["D"])
tilt = lambda r: 2*r["th"]*r["chi"]*max(r["w1"]/1792, (1 - r["w1"])/2048)      # 2 theta_b v_b, as omegas() of _rime_earned.py sets it
if __name__ == "__main__":
    if "--all" in sys.argv:
        old = json.loads(EM.STORE.read_text()); out = {NC.name(j): short(X.row(*j)) for j in X.JOBS}
        out.update(EM.one(((6, "17"), s, "none", "0.5", lv), [old[EM.name(((6, "17"), s, "none", "0.45", "two"))][k] for k in ("s1", "sa", "sb", "sr", "m")]) for lv in ("room", "two") for s in SIZES)
        STORE.write_text(json.dumps(out, indent=0, separators=(",", ":"), default=float).replace(",\n", ",").replace("},", "},\n")); sys.exit(0)
    S, E = json.loads(STORE.read_text()), []
    print("the guess takes %.2f bits" % GUESS)
    print("1. exactly 17: aim, h, samples | kB sent; received | rounds | hours | sqrt V_1; V_W; V_A; V_B | grids | pick | M; K; D | v; E_2, E_inf | passes | a; R | bits lost: MLWE; ST | over the level after 16 falls: MLWE; ST | log2 key terms; eps_c; clipped mass")
    for j in X.JOBS:
        r = S[NC.name(j)]; e = NC.read(r); E.append((r, e))
        print("  %s | %.0f; %.0f | %.1f | %.0f | %s | %d; %.2f, %.1f | %.2f | %d; %d | %.2f; %.1f | %+.1f; %+.1f | %.1f; %.0f; %.0e" % (NC.name(j), r["kB"], r["down"], r["rounds"], NC.hours(r), shape(r), r["v"], r["f"], r["top"], r["pp"], e["a"], e["R"], e["mlwe"], e["st"],
              X.PRICE - e["mlwe"] - GUESS - LEVEL, NC.ST - e["st"] - GUESS - LEVEL, e["key"], e["lat"], e["clip"]), flush=True)
    check("each row loses at most 0.15 bit over its aim and keeps the level after 16 falls; key terms under 2^-124, eps_c under 2^-80, a draw kept with chance 0.16 or more",
          all(e["mlwe"] < r["L"] + .15 and X.PRICE - e["mlwe"] - GUESS >= LEVEL and e["key"] < -124 and e["lat"] < -80 and e["clip"] < .5 and 1/r["draws"] >= .16 and r["G"] <= 4096 for r, e in E))
    check("multipliers: v E_inf at most 1/20 and nu_Z^2 at most tau' E_inf; the check: 2 theta_b v_b at most %.2f" % max(tilt(r) for r, _ in E if r["n"]),
          all(r["v"] >= 16 and r["v"]*r["top"]*r["nu"]**2/59 <= .05 and e["nuz"]**2 <= r["top"]*r["nu"]**2 and (not r["n"] or tilt(r) <= 1) for r, e in E))
    check("picks at exactly 17 meet both conditions, and bounds() returns the stored bounds of (E3)", all(r["pick"][1]/r["pick"][0] <= exp(r["lm"]) and r["pick"][0]*(exp(r["lm"]) - 1) > 1 and np.allclose(NC.bounds(r, r["h"]), (r["f"], r["top"]), rtol=1e-4) for r, _ in E))
    print("   for a signature: %.1f to %.1f s of one core at a signer, %.0f to %.0f attempts; signatures that 2^44 attempts cover: 2^%.1f to 2^%.1f" % (*[f(x(r) for r, _ in E) for x in (NC.work, lambda r: r["attempts"]) for f in (min, max)], *[44 - log2(f(r["attempts"] for r, _ in E)) for f in (max, min)]))
    print("2. a menu on groups of six, no check: aim | kB sent; received at the sizes", *SIZES, "| bits lost: MLWE; ST | over the level after 16 falls | log2 key terms")
    for lv in ("room", "two"):
        rows = [EM.MP.printed(S[EM.name(((6, "17"), s, "none", "0.5", lv))]) for s in SIZES]; L, o = EM.KEYS["0.5"][2][lv]; e = EM.MP.lost(rows, *o); n = [max(x) for x in zip(*map(EM.MP.narrow, rows))]
        print("  %.1f | %s | %.2f; %.1f | %+.1f; %+.1f | %.1f" % (L, " | ".join("%.0f; %.0f" % (r["kB"], r["down"]) for r in rows), e["mlwe"], e["st"], X.PRICE - e["mlwe"] - GUESS - LEVEL, NC.ST - e["st"] - GUESS - LEVEL, e["key"]))
        for r in rows: print("      %d | %.3f | %s | %.1f attempts, %.1f rounds" % (r["T"], r["m0"], shape(r), r["attempts"], r["rounds"]))
        check("the menu loses at most 0.1 bit over its aim, picks meet both conditions, eps_1 under 2^%.0f, eps_n under 2^%.0f" % tuple(n), e["mlwe"] < L + .1 and e["key"] < -123.9 and e["clip"] < .5 and all(EM.MP.fits_pick(r) and r["draws"] <= 16 for r in rows) and n[0] < -1500 and n[1] < -20)
    print("3. classes at (0.7, 0.5): h | budget | m_0 at the sizes | least squared steps | log2: draws of the key, a weighted sum | 59 largest sizes of a row over 2^15, mean and eight deviations")
    div, ok, rng = {}, True, np.random.default_rng(1); bits = lambda v: div.setdefault(v, 2.0**gk.divergence(v))
    for h, printed in ((6, (2.568, 1.500, 1.095, .703, .373)), (9, (2.400, 1.443, 1.058, .680, .360))):
        k = Stored(h, "17"); unit = 2**24*2520*lcm(*k.kappa.values()); b = float(max(k.budget(r) for r in X.PAIR)); m = [EM.factor((h, "17"), s, X.PAIR) for s in SIZES]; least = min(k.steps(z, .5) for z in k.alpha)
        draws = 9*(3840*bits(8192*81) + 2**-118.1) + sum(comb(9, z)*k.omega[z]*(1792*bits(k.steps(z, .7)) + 2048*bits(k.steps(z, .5)) + 2**-118.1) for z in k.alpha)
        top = max(sum(c*abs(k.weights(T)[p])*unit*gk.most(k.steps(p[0], .7)) for p, c, _ in k.terms(T)[1]) for T in range(17, 26))
        big = np.sort(abs(rng.normal(size=(20000, 256))), 1)[:, -59:].sum(1)*256*.5*sqrt(m[0])/2**15; edge = big.mean() + 8*big.std()
        print("  %d | %.5f | %s | %d | %.1f, %.1f | %.2f, %.2f" % (h, b, " ".join("%.3f" % x for x in m), least, log2(draws), log2(top), big.mean(), edge))
        ok &= b < 1 and all(x <= y for x, y in zip(m, printed)) and all(EM.factor((h, "17"), s, X.PAIR) <= EM.factor((h, "17"), s, (.7, .45)) for s in range(17, 26)) and least > 2500 and log2(draws) < -71.5 and log2(top) < 52 and edge < 1
    check("budgets under 1, m_0 within the printed table and at most that at 0.45 for all nine sizes, over 2,500 squared steps, draws under 2^-71.5, sums under 2^52, sizes within 16 bits", ok)
    check("control seen to fail: at the width 0.1 the budget of sixes is %.4f" % Stored(6, "17").budget(.1), Stored(6, "17").budget(.1) > 1)
    r = S[NC.name((.7, 9, 1e7))]; bad = NC.read(r, shaped=False)["mlwe"]; check("control seen to fail: at this M a plain nonce loses %.1f bits and leaves the level after 16 falls" % bad, X.PRICE - bad - GUESS < LEVEL)
    r = json.loads(NC.STORE.read_text())[NC.name((45, "two", 6, 0))]; e = NC.read(r)
    check("control: the stored row of that file on sixes with no check reads %.0f kB and %.2f bits (328 and 2.0), %+.1f after 16 falls" % (r["kB"], e["mlwe"], 222.1 - e["mlwe"] - GUESS - LEVEL), round(r["kB"]) == 328 and abs(e["mlwe"] - 2) < .05)
    f = max(f for f in range(17) if 222.1 - 2.4 - log2(comb(25, 16)/comb(24 - f, 16 - f)) >= LEVEL); print("at (0.7, 0.45) and 2.4 bits lost both wins keep the level up to %d falls" % f)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
