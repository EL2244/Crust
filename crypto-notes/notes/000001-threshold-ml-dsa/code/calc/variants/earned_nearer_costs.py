"""What Rime with earned responses sends at exactly 17 of 25 when the levers are joined: larger groups, the check on all sets, more offsets, a ranked pick and a shaped nonce.

Run: python3 earned_nearer_costs.py [--all]
Rows are stored in _earned_nearer_rows.json (--all searches them again, in about half an hour on two cores). Each run reads the stored rows by the formulas, at each number of holders.
A row covers 2^44 attempts of each party on ML-DSA-87's verifier. Keys are priced as proofs/glaze-narrower-key.md and security/margins.md print them.
"""
import json
import sys
from functools import partial
from math import ceil, comb, exp, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _earned_more_present as MP
import _earned_nearer as NR
import _earned_sets_check as SC
import _earned_shaped_nonce as SH
import _earned_shorter_attempt as SA
import _rime_earned as RE
from _earned_larger_groups import Stored

STORE, checks = Path(__file__).resolve().parent/"_earned_nearer_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
KEYS, M0, ST = {45: ((.7, .45), 222.1), 43: ((.7, .43), 220.2), 42: ((.6, .42), 217.8)}, {5: 2.737, 6: 2.568, 7: 2.472, 9: 2.400}, 275.0
SH.ORDERS = np.array(sorted({*SH.ORDERS, 384.}))      # with the order of the menus
LOW, QUOTA, NS = ((3.0, .3),), .04, 150e-9      # the lower class of norms, the share of rests in the upper class, and seconds for a pair of rest and sample, as in earned_nearer_sets_check.py
spread = lambda r: round(sqrt(2*(r["w1"]**2/1792 + (1 - r["w1"])**2*r["rows"]/256)), 5)      # the deviation of the weighted norm
def setting(h, n, sets, sk=.0275):
    k = dict(m0=M0[h], wide=320, filters=RE.FILTERS[3:4], sets=sets)
    return dict(k, check="none", admit=(.92,)) if not n else dict(k, check="sample", n=int(n), th=.5, admit=(.97,), tails=SC.plain) if sets else dict(k, check="sample", n=int(n), th=1., admit=(.97,), tails=SC.classes(LOW, sk, 1.))
def bounds(r, h):
    """The bounds of (E3) over their units, as in earned_nearer_shaped_nonce.py."""
    f, top = SH.square_tail(r["w1"], (r["sa"]/r["sb"])**2, (r["sa"]/r["sr"])**2, r["m"], (2.0**(-155 if r["check"] == "none" else -31),))[0]
    if r["check"] != "none": return f, top
    k = Stored(h, "17"); w = k.weights(17); e = float(sum(c*w[p]**2 for p, c, _ in k.terms(17)[1]))*1.5/1024/(k.variance(17)*r["pair"][1]**2)
    return (f**.25 + (50*4*e*e)**.25)**4, (sqrt(top) + sqrt(50*e))**2
def row(key, level, h, n, sets=0, lnj=22, lim=8.05):
    pr, P = KEYS[key]; k = dict(setting(h, n, sets), lim=lim); base = partial(NR.price, 87, 17, 25, 44, ((pr, 2.0 if level == "two" else round(P - 205.3, 1)),), P); opt = dict(lnj=lnj, rank=True, picks=SA.WIDER, draws=6.25)
    r = SA.climb(base, (118000, 42000, 22000, 65000, 34), opt, **k); x = tuple(r[y] for y in ("s1", "sa", "sb", "sr", "m")); k = dict(setting(h, n, sets, spread(r)), lim=lim); at = lambda **m: base(lever=SA.lever(at=(x[1], x[2], x[4], x[3]), **opt), only=x, fine=r["chi"], **k, **m)
    f, top = bounds(r, h); vs = [v for v in ((22, 26, 30) if not n else (32, 37, 42)) if v*top*r["nu"]**2/59 <= .05]
    v, y = min(((v, at(cost=SH.shaped(v*r["nu"]/59, f, top, n=6))) for v in vs), key=lambda z: z[1]["kB"])
    return dict(y, v=v, f=f, top=top, h=h, sets=sets, lnj=lnj, plain=at()["kB"], split=0 if sets else at(cost=MP.masked, split=True)["kB"])
def jobs():
    j = [(key, lv, h, n) for n in (1e7, 1e6, 0) for key in (45, 42) for h in (9, 6) for lv in ("two", "level")] + [(43, "two", 9, 1e7), (45, "two", 7, 1e7), (42, "level", 7, 1e7)]
    return j + [(key, "two", 6, 2e7, 680) for key in (45, 42)] + [(key, lv, 9, 1e7, 0, 22, 16) for key, lv in ((45, "two"), (42, "two"), (42, "level"))]
name = lambda j: "|".join(map(str, j))
def one(j): r = row(*j); print(name(j), round(r["kB"], 1), file=sys.stderr, flush=True); return name(j), {k: float("%.6g" % v) if isinstance(v, (float, np.floating)) else v for k, v in r.items() if k not in ("tot", "sv")}
def read(r, la=44, D=None, shaped=True, orders=RE.ORD):
    """Bits lost on MLWE and, with the flip, on SelfTargetMSIS, at each number of holders; order and split; log2 of the terms of the key; nu_Z and the clipped mass there; log2 eps_c."""
    SC.LIFT = .005*sqrt(2.737/r["m0"])*.45/r["pair"][1]; SC.plain.cache_clear()      # the margin of the check grows as rests shorten
    (kp, gp), Qa, t = r["pick"], 9*2.0**la, setting(r["h"], r["n"], r["sets"], spread(r)).get("tails", RE.tails); lv = t(*r["at"]); x = lv[0].copy(); x[-1] = max(x[-1], (r["om"] + (262 + r["lu"])*RE.LN2 + log(Qa*4*gp))/r["chi"]); lv = (x, *lv[1:]); cost = SH.shaped(r["v"]*r["nu"]/59, r["f"], r["top"], n=12) if shaped else None
    b, a, R, g0 = NR.nats(r["nu"], r["lm"], Qa/(D or r["D"]), Qa*4*gp/kp, {h: lv for h in range(1, 10)}, r["P"], orders, cost); inv = 1/(a*(1 - 1/R)); lam = b - r["P"]*inv - log2(r["pp"]*(.98 if r["n"] else 1)) + (Qa*2.0**-59 + 2**-13)/RE.LN2; inv += 2**-14
    M, x = exp(r["lm"]), lv[0][-1]; flip = log2(1 + 1/min(M - 1, kp*(M - 1) - 1)); key = log2(len(lv[0])*1.01*2.0**-130 + 16*Qa*gp*2.0**(130 + r["lu"] + (r["n"] > 0 and not r["sets"]))*exp(r["om"] - r["chi"]*x) + (not r["n"])*2.0**(r["lu"] - 153.9))
    out = dict(mlwe=lam + r["P"]*inv, st=lam + ST*inv + flip, a=a, R=R, g0=log2(g0/a), key=key, nuz=r["nu"]*sqrt(x))
    if shaped: hh = r["nu"]**2/59; out.update(clip=cost(r["nu"]*np.sqrt(lv[0]), r["lm"], a, 1)[0][-1]); e1 = RE.smooth(r)[0]; out.update(e1=e1, lat=max(SH.lattice(v, kk, r["v"], r["f"]*256*hh*hh, r["top"]*hh, e1) for v, kk in zip(*SH.LAST)))
    return out
def late(r):
    """ms of a signer for an attempt after the message."""
    g = r["pick"][1]; return 1.35*(.37 + g/RE.fit_pool(87, *r["filt"])[1]*.005) + .03*g
def work(r, shaped=5):
    """Seconds of one core of a signer for a signature, at the rates of rime_earned_costs.py, with g values of Omega at 0.03 ms and an assumed 5 ms for the multiplier."""
    return r["attempts"]*(1.35*(.7 + .2*r["draws"]) + late(r) + shaped)/1e3
hours = lambda r: (r["sets"] or comb(24, 16)*(QUOTA + (1 - QUOTA)*LOW[0][1]))*r["n"]*NS/3600
if __name__ == "__main__":
    if "--all" in sys.argv:
        with Pool(2) as p: got = dict(p.map(one, jobs(), 1))
        STORE.write_text(json.dumps(got, indent=0, separators=(",", ":"), default=float).replace(",\n", ",").replace("},", "},\n")); sys.exit(0)
    S = json.loads(STORE.read_text()); ex = {}
    print("key, level, h, samples | kB sent; received | plain nonce; plain with the union by holders | sqrt V_1; V_W; V_A; V_B | L, L', L'', m; L_0 | k of g; G | v; E_2, E_inf | M; K; D | mean nu; nu_Z | chi nu^2, Omega_0 | passes; hours | a; R; log2 Gamma_0/a | bits lost: MLWE; ST | log2 key terms, eps_1, eps_c; clipped mass | attempts; rounds; draws; bytes | s of one core for a signer")
    for j in jobs():
        r = S[name(j)]; e = ex[j] = read(r)
        print("  %s | %.0f; %.0f | %.0f; %.0f | %.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %d of %d; %d | %d; %.2f, %.1f | %.3f; %d; %d | %.4f; %.4f | %d, %.1f | %.2f; %.1f | %d; %d; %.1f | %.2f; %.1f | %.1f, %.0f, %.0f; %.1e | %.1f; %.1f; %.1f; %.0f | %.1f" % (
            name(j), r["kB"], r["down"], r["plain"], r["split"], *[r[x]/sqrt(17) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], *r["pick"], r["G"], r["v"], r["f"], r["top"], exp(r["lm"]), r["K"], r["D"], r["nu"], e["nuz"], r["chi"], r["om"], r["pp"], hours(r),
            e["a"], e["R"], e["g0"], e["mlwe"], e["st"], e["key"], e["e1"], e["lat"], e["clip"], r["attempts"], r["rounds"], r["draws"], r["b"], work(r)), flush=True)
    over = max(e["mlwe"] - S[name(j)]["L"] for j, e in ex.items())
    check("by the formulas each row loses at most %.2f bit more than it aims at; key terms under 2^%.1f; eps_c under 2^%.0f; clipped mass under %.0e" % (over, *[max(e[x] for e in ex.values()) for x in ("key", "lat", "clip")]), over < .15 and all(e["key"] < -124 and e["lat"] < -80 and e["clip"] < .5 for e in ex.values()))
    check("each row keeps a draw with chance 0.16 or more, has G at most 4,096 and keeps SelfTargetMSIS %.0f bits over ML-DSA-65's level" % min(ST - e["st"] - 203.8 for e in ex.values()), all(1/r["draws"] >= .16 and r["G"] <= 4096 for r in S.values()) and all(ST - e["st"] > 220 for e in ex.values()))
    r = S[name((45, "two", 9, 1e7))]
    check("controls seen to fail: at this M a plain nonce loses %.1f bits, and D = 1 loses %.1f" % (read(r, shaped=False)["mlwe"], read(r, D=1)["mlwe"]), read(r, shaped=False)["mlwe"] > 3 and read(r, D=1)["mlwe"] > 3)
    print("bits lost past the count, at 2^44, 2^46, 2^48, 2^50:", "; ".join("%s: %s" % (name(j), ", ".join("%.1f" % read(S[name(j)], la)["mlwe"] for la in (44, 46, 48, 50))) for j in ((45, "two", 9, 1e7), (42, "two", 9, 1e7), (45, "two", 6, 0))))
    print("bits lost at the order and split of the menus, (384, 32):", "; ".join("%s: %.2f" % (name(j), read(S[name(j)], orders=[(384, 32)])["mlwe"]) for j in ((45, "two", 6, 0), (45, "two", 6, 1e6), (45, "two", 6, 1e7), (45, "two", 9, 1e7))))
    x = NR.price(87, 17, 25, 44, (((.7, .45), 2.0),), 222.1, m0=2.737, wide=320, check="none", filters=RE.FILTERS[3:4], admit=(.96,), only=(118000, 42000, 22000, 65000, 41), fine=180)["kB"]
    check("control: with no lever the search returns %.1f kB for row 14 of the base (511)" % x, abs(x - 511) < 1.5)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
