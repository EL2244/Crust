"""What levers on one attempt save for Rime with earned responses at 17 of 25 on ML-DSA-87's verifier.

Run: python3 earned_nearer_shorter_attempt.py [--all [--new]]
Shapes are stored in _earned_shorter_rows.json (--all climbs to them again, in about twenty minutes on two cores). Each run prices the stored shapes.
Three bases: no check on groups of five (row 14), and 10^7 samples at the factor 2.40, on the widths (0.7, 0.45) at two bits and on (0.6, 0.42) at ML-DSA-65's level.
"""
import json
import sys
from functools import partial
from math import exp, hypot, log, sqrt
from multiprocessing import Pool
from pathlib import Path

from scipy.special import ndtr

import _earned_nearer as NR
import _earned_shorter_attempt as SA
import _kept_pieces as KP
import _rime_earned as RE

STORE, checks = Path(__file__).resolve().parent/"_earned_shorter_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
BASE = {"none": (((.7, .45), 2.0), 222.1, dict(check="none", filters=[(1, 4.0, .95)], admit=(.96,), m0=2.737)), "sample": (((.7, .45), 2.0), 222.1, dict(n=10**7, filters=[(1, 4.5, 1.0)], admit=(.987,), m0=2.40)),
        "level": (((.6, .42), 12.5), 217.8, dict(n=10**7, filters=[(1, 4.5, 1.0)], admit=(.987,), m0=2.40))}
RM = ("none", "RM(1,4)", "RM(1,5)", "RM(1,6)", "RM(1,7)"); PICK, TWO = dict(rank=True, picks=SA.WIDER), dict(filters=[(2, 4.5, 1.0), (2, 5.0, 1.05), (2, 6.0, 1.1)])
FEW = dict(rank=True, picks=[p for p in SA.WIDER if p[1] <= 8])
LEVERS = {"base": ({}, {}), "J = 2^18": (dict(lnj=18), {}), "J = 2^20": (dict(lnj=20), {}), "J = 2^22": (dict(lnj=22), {}), "ranked by admission": (dict(rank=True), {}), "and wider picks": (PICK, {}), "two fixed coefficients, picks up to 8": (FEW, TWO),
          "coded grids": (dict(codes=RM), {}), "E8 alone": (dict(codes=("none", "RM(1,3)")), {}), "with Golay and RM(2,5)": (dict(codes=RM + ("Golay", "RM(2,5)")), {}), "12 rounds": ({}, dict(lim=12)), "16 rounds": ({}, dict(lim=16)), "30 rounds": ({}, dict(lim=30)),
          "ratio 1.1": ({}, dict(ratio=1.1)), "J p_ok = 3": (dict(jp=3.0), {}), "J p_ok = 6": (dict(jp=6.0), {}), "late top bits": (dict(late=True), {}), "the first offset that passes, J p_ok counted as 1": (dict(jp=1.0, full=True, lnj=14.6), {}), "counted as 16": (dict(jp=16.0, full=True), {}), "counted as 32": (dict(jp=32.0, full=True), {}),
          "joined: 2^20, picks": (dict(PICK, lnj=20), {}), "joined: 2^22, picks": (dict(PICK, lnj=22), {}), "and coded grids": (dict(PICK, lnj=22, codes=RM), {}), "and 16 rounds": (dict(PICK, lnj=22, codes=RM), dict(lim=16)),
          "odd steps on RM(2,5)": (dict(codes=RM + ("RM(2,5)",), odd=True), {}), "and odd steps on RM(2,5)": (dict(PICK, lnj=22, codes=RM + ("RM(2,5)",), odd=True), {})}
OWN = ("base", "J = 2^18", "J = 2^20", "J = 2^22", "and wider picks", "coded grids", "joined: 2^20, picks", "joined: 2^22, picks", "and coded grids", "odd steps on RM(2,5)", "and odd steps on RM(2,5)")      # the others take the shape of their base
STARTS = [(118000, 42000, 22000, 65000, 41), (118000, 43000, 22000, 65000, 34)]
def price(b, **k): key, P, kw = BASE[b]; return NR.price(87, 17, 25, 44, (key,), P, wide=320, **dict(kw, **k))
def climb(j):
    b, n = j; o, k = LEVERS[n]; r = min((SA.climb(partial(price, b), s, o, **k) for s in STARTS["lnj" in o:1 + ("codes" in o or "lnj" in o)]), key=lambda x: x["kB"]); print(j, round(r["kB"], 1), file=sys.stderr, flush=True); return "|".join(j), [r[x] for x in ("s1", "sa", "sb", "sr", "m")]
def at(j, shape): b, n = j; o, k = LEVERS[n]; s1, sa, sb, sr, m = shape; return price(b, lever=SA.lever(at=(sa, sb, m, sr), **o), only=tuple(shape), fine=190, **k)
JOBS = [(b, n) for n in LEVERS for b in BASE if b != "level" or n in ("base", "J = 2^20", "and wider picks", "coded grids", "16 rounds") or n[:3] in ("joi", "and", "odd")]
# ---- one stage, and lanes of kept pieces by the formula of _kept_pieces.py ----
def lanes(j):
    b, form, lim = j; ad, info = BASE[b][2]["admit"][0], {}
    def shapes(fm, T): return [dict(sa=sa, sb=sa, sr=65000, m=0, b=224*w[0] + 32*w0[0], ok=1.0, grid=(w[1], 1, 0, w0[1]), tot=256/65000**2 + 1792/sa**2, rows=(256**2/65000**4 + 7*256**2/sa**4)/(256/65000**2 + 1792/sa**2)**2, sv=0.0, draws=8)
                               for sa in range(24000, 36001, 1000) for w0 in [SA.grid(65000**2/T, 256, .25, ("none",))] for w in [SA.grid(sa*sa/T, 1792, log(8) - .25, ("none",))]]
    def rate(fm, x, fl, pk, key, ad): w = round(1.02*hypot(x["sa"], key)); return RE.RL.picked(SA.hints(fm, w, w - 1, 0, 1792, round(512*ndtr(-SA.G2/sqrt(57000**2 + 65000**2)) + SA.MORE[fl][pk[1] > 1] - .75, 2), 16*log(2), 0), pk[2])
    def run(p, c, most, att, resp, fixed, lim, turn):
        r = KP.lane_price(17, range(3, min(10, int(lim/5)) + 1), -log(p/ad)/17, ad, c, att, resp, fixed, lim, True)
        if r is None: return (1e12, 0, 1/p/c, 1/c, 1, 1, 1)
        info[round(r[0])] = r[7]["down"]; return (r[0], r[1], 3.15*r[7]["pieces"], r[3], r[4], 1, r[6])
    r = price(b, lim=lim, top=3, lever=(shapes, rate, RE.allowed, lambda *a: ad, 1.0, SA.schedule) if form == "one" else (shapes, rate, lambda lm: RE.PICKS[0], lambda *a: ad, 13.0, run))
    return r["kB"], info.get(round(r["kB"]*1e3), r["down"])
if __name__ == "__main__":
    if "--all" in sys.argv:
        old = json.loads(STORE.read_text()) if "--new" in sys.argv else {}
        with Pool(2) as p: old.update(p.map(climb, [j for j in JOBS if "|".join(j) not in old and j[1] in OWN], 1))
        old.update({"|".join(j): old[j[0] + "|" + ("and coded grids" if j[1][:3] == "and" and j[1][4] == "1" else "coded grids" if "codes" in LEVERS[j[1]][0] else "base")] for j in JOBS if j[1] not in OWN})
        STORE.write_text(json.dumps({k: old[k] for k in map("|".join, JOBS)}).replace("], ", "],\n")); sys.exit(0)
    S = json.loads(STORE.read_text())
    with Pool(2) as p: R = dict(zip(JOBS, p.starmap(at, [(j, S["|".join(j)]) for j in JOBS], 1))); LJ = [(b, f, r) for b in ("none", "sample") for f, r in (("one", 8.05), ("lanes", 30), ("lanes", 60))]; L = p.map(lanes, LJ, 1)
    print("kB sent; received (change of the bytes sent, %) with no check | with a sample | at the level")
    for n in LEVERS: print("  %s:" % n, " | ".join("%.0f; %.0f (%+.1f)" % (r["kB"], r["down"], 100*r["kB"]/R[b, "base"]["kB"] - 100) if (r := R.get((b, n))) else "-" for b in BASE))
    print("rows: widths; m | L, L', L'', L_0; codes | bytes per attempt | k of g; G; share fit | M | K; D | chi, Omega_0 | attempts, rounds, rate of combining, draws")
    for j in JOBS:
        if j[1] in ("base", "coded grids") or j[1][:3] in ("joi", "and", "odd"):
            r = R[j]; print("  %s, %s: %s | %s; %s | %.0f | %d of %d; %d; %.4f | %.3f | %d; %d | %d, %.1f | %.1f, %.1f, %.3f, %.1f" % (*j, S["|".join(j)], r["grid"], r["codes"], r["b"], *r["pick"], RE.most(SA.share(87, r["filt"]), r["pick"][1]), SA.share(87, r["filt"]), exp(r["lm"]), r["K"], r["D"], r["chi"], r["om"], r["attempts"], r["rounds"], r["c"], r["draws"]))
    print("second seeds in a chain, four parts to a session, at 16 and 30 rounds: kB sent; received:", "; ".join("%s %s: %.0f; %.0f" % (b, n, r["kB"] - .132*r["sessions"], r["down"] - .132*17*r["sessions"]) for b in ("none", "sample") for n in ("16 rounds", "30 rounds") for r in [R[b, n]]))
    print("one stage and lanes with a host, kB sent; received:", "; ".join("%s %s %d: %.0f; %.0f" % (*j, *x) for j, x in zip(LJ, L)))
    v = 42000**2/17; print("bits for a place at the summed width 42,000 among 17 signers, at the least real step with the ripple of 32 steps:", "; ".join("%s %.3f" % (c, SA.ideal(v, c, SA.ripple(v, 32, "none"))) for c in SA.CODES))
    check("control: the base returns %.1f kB for row 14 (511)" % R["none", "base"]["kB"], abs(R["none", "base"]["kB"]/511.2 - 1) < .003)
    check("control: gains of the printed picks %s" % [round(SA.gain(*p[:2]), 3) for p in RE.PICKS[1:]], all(abs(SA.gain(*p[:2]) - p[2]) < .002 for p in RE.PICKS))
    x = 2.0; th = 1 + 240*exp(-x) + 2160*exp(-2*x) + 6720*exp(-3*x) + 17520*exp(-4*x) + 30240*exp(-5*x) + 60480*exp(-6*x); s = 32; var = x*(2*SA.G2/s)**2/(2*SA.pi**2)
    check("control: RM(1,3) gives the theta series of E8 (%.3f, %.3f)" % (exp(8*SA.ripple(var, s, "RM(1,3)")), th), abs(exp(8*SA.ripple(var, s, "RM(1,3)"))/th - 1) < .002)
    check("each joined row keeps a draw with chance 0.06 or more, and a share of fit values over 2^-11", all(r["draws"] <= 16 and SA.share(87, r["filt"]) > 2**-11 for r in R.values()))
    bad = price("none", lever=SA.lever(at=(42000, 22000, 41, 65000), lnj=8), only=(118000, 42000, 22000, 65000, 41), fine=190); check("control seen to fail: with 2^8 offsets row 14 sends %.0f kB" % bad["kB"], bad["kB"] > 600)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
