"""What a margin on the weights of rests can save on rows 14 to 16 of proofs/rime-earned.md (17 of 25, groups of five, no check), once its leak is paid (section 9 there).

Run: python3 earned_weights_margin.py   (about two minutes)
Let the weights miss equation (1) of proofs/glaze-group-keys.md by up to e. The least factor m_0(e) comes from the search of _earned_road_end.py, and a dual vector bounds it from below.
By Lemma 2 of proofs/glaze-set-counts.md, Q releases of each of g = 9 holders add the precision e^2 g Q X, where X is the charge of one release. This takes a share l of the budget 1 / rho^2,
so a rest has the variance m_0(e) rho^2 / (1 - l). A row keeps its shape, pick, order and price of the key, as _rime_earned_rows.json stores them. Omega, M and D are found again, and attempts follow M^17.
Charges: 59 over the largest variance of the part, as r_b of Proposition 5 (b) has it; 59 times the mean of 1 / V over the places of a scored row, which is the trace of the charge on this polynomial
over 256, so that a proof with one budget for the part pays no less; the peak of the filter on the finest width.
Variances of copies are real numbers here, and weights are not rounded.
"""
import json
import sys
from functools import lru_cache
from math import comb, exp, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

import _earned_nearer as NR
import _earned_road_end as RD
import _group_keys as GK
import _rime_earned as RE

checks, T, G, TAU, QA = [], 17, 9, 59, 2.0**44
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
KEY, ES = GK.Key(17, 25, 5, g0=3), np.concatenate([np.arange(0, 4e-5, 5e-6), np.arange(4e-5, 4.01e-4, 2e-5), [6e-4, 1e-3, 2e-3, 4e-3]])
def under(key, e, turns=3000):
    """A lower bound on m_0(e). Its root is the least sum over z of the norms of the weights on sets of z, and each y with dual norms at most 1 gives y b - e |y|_1 under it."""
    ts, terms = key.terms(key.t); a, b, z = np.array([x[2] for x in terms], float).T, 1/np.array(ts, float), np.array([x[0][0] for x in terms])
    a = a/np.sqrt([x[1]*comb(key.m, x[0][0])*key.omega[x[0][0]] for x in terms]); share, best = np.full(key.m + 1, 1/key.m), 0
    for i in range(turns):
        U, s, Vt = np.linalg.svd(a*np.sqrt(share[z]), full_matrices=False); Li = U.T/s[:, None]; r = RD.boxed(Li, Li @ b, e) if e else 0*b
        w, y = Vt.T @ (Li @ (b - r)), Li.T @ (Li @ (b - r)); part = np.sqrt(share*np.bincount(z, w*w, key.m + 1)); share = np.maximum(part/part.sum(), 1e-9)
        if i % 50 == 49: y = y/np.sqrt(np.bincount(z, (a.T @ y)**2)).max(); best = max(best, y @ b - e*abs(y).sum())
    return best**2/.9993
S = json.loads((Path(__file__).resolve().parent/"_rime_earned_rows.json").read_text()); ROWS = {n: S[k + "|17|25|groups 5"] for n, k in ((14, "narrower|two"), (15, "narrower|level"), (16, "wider|level"))}
@lru_cache(None)
def level(n, f1=1, f2=1, fixed=False):
    """ln M of row n if the variances of a rest take the factors f1 and f2 in the two parts, at the stored price D or at the price that follows M^17."""
    r = ROWS[n]; s = r["w1"]*f1 + (1 - r["w1"])*f2; v = dict(RE.omegas(87, r["w1"]*f1/s, (r["sa"]/r["sb"])**2, (r["sa"]/r["sr"])**2, r["m"], tuple(r["filt"]), 0., 600, r["chi"]))[r["chi"]]
    at = list(r["at"]); at[6] = v[int(r["admit"]*len(v)) - 1] + .2; lv = {h: RE.tails(*at) for h in (1, 2, 9)}; left = r["L"] - .0125 - G*2.0**-24/RE.LN2
    lost = lambda lm: NR.nats(r["nu"]*sqrt(s), lm, G*QA/(r["D"]*(1 if fixed else exp(T*(lm - level(n, fixed=True))))), G*QA*4*r["pick"][1]/r["pick"][0], lv, r["P"], [(r["a"], r["R"])])[0]
    return brentq(lambda lm: log(lost(lm)/left), r["lm"] - .03, r["lm"] + .03, xtol=1e-8)
saved = lambda n, f1, f2: 100*(1 - exp(T*(level(n, f1, f2) - level(n, fixed=True))))
if __name__ == "__main__":
    check("control: the solver returns M = %.4f, %.4f and %.4f (stored %.4f, %.4f and %.4f)" % (*[exp(level(n, fixed=True)) for n in ROWS], *[exp(r["lm"]) for r in ROWS.values()]), all(abs(level(n, fixed=True) - r["lm"]) < 3e-4 for n, r in ROWS.items()))
    up, low = np.array([RD.missed(KEY, e, 3000) for e in ES]), np.array([under(KEY, e) for e in ES]); fall = low/up[0]
    print("e | m_0 found; lower bound | fall of the bound"); [print("  %.1e | %.4f; %.4f | %.2f%%" % (e, u, l, 100*(1 - f))) for e, u, l, f in zip(ES, up, low, fall) if round(e*1e6) in (0, 10, 20, 60, 100, 140, 200, 300, 400, 1000, 4000)]
    check("the bound lies under the value found, by at most %.3f%%" % (100*(1 - low/up).max()), (low <= up*(1 + 1e-9)).all() and (low > .9995*up).all())
    check("control seen to fail: the bound at e = 0 lies over the value found at 1e-4", low[0] > up[ES.searchsorted(.99e-4)])
    print("row; charge; log2 Q | r_1, r_2 | one margin: e, attempts saved | a margin for each part: e_1, e_2, attempts saved"); got = {}
    for n, r in ROWS.items():
        V1, VW, VA, VB = (r[k]**2/T for k in ("s1", "sr", "sa", "sb")); (p1, p2), honest, paid = r["pair"], QA*r["rel"]/r["attempts"], QA/r["D"]; mean, top = TAU*((256 - r["m"])/VA + r["m"]/VB)/256, r["filt"][1]*TAU
        for k, (name, Q, X1, X2) in enumerate((("largest variance", honest, TAU/V1, TAU/VW), ("mean", honest, TAU/V1, mean), ("mean", paid, TAU/V1, mean), ("peak", paid, top/V1, top/VB))):
            r1, r2 = 1/(G*Q*X1*p1*p1), 1/(G*Q*X2*p2*p2); f1, f2 = (np.where(ES*ES < .9*x, fall/(1 - ES*ES/x/.9993), 9) for x in (r1, r2))
            near = np.argsort(r["w1"]*f1 + (1 - r["w1"])*f2)[:3]; one = max((saved(n, f1[i], f2[i]), ES[i]) for i in near); i, j = f1.argmin(), f2.argmin(); got[n, k] = r1, r2, one[0], saved(n, f1[i], f2[j])
            print("  %d; %s; %.1f | %.1e, %.1e | %.1e, %.2f%% | %.1e, %.1e, %.2f%%" % (n, name, log2(Q), r1, r2, one[1], one[0], ES[i], ES[j], got[n, k][3]), flush=True)
    check("control: r_1 and r_2 of row 14 at the largest variance are the 2.6e-05 and 1.9e-05 of earned_wider_counted.out", ["%.1e" % x for x in got[14, 0][:2]] == ["2.6e-05", "1.9e-05"])
    q = 4e-4**2/got[14, 2][1], 4e-4**2/got[14, 3][1]; check("control: at e = 4e-4 the leak takes %.3f and %.2f of the budget of its second part (0.036 and 0.37 in earned_nearer_road_end.out)" % q, abs(q[0] - .036) < .001 and abs(q[1] - .37) < .01)
    free = [saved(14, fall[i], fall[i]) for i in (ES.searchsorted(.99e-4), ES.searchsorted(3.99e-4), len(ES) - 1)]
    check("control seen to fail: with the leak unpaid, e = 1e-4, 4e-4 and 4e-3 would save %.1f, %.1f and %.1f%% on row 14, the last two more than each line of this row" % tuple(free), min(free[1:]) > max(got[14, k][3] for k in range(4)))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
