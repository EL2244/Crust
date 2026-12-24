"""What the forms under counts send for 2^44 attempts when a credit stands for their counts, and how little an untested share can save there.

Run: python3 earned_wider_counted.py [--all]
Rows are stored in _earned_wider_counted_rows.json (--all searches them again, in about a quarter of an hour on two cores). Each run computes two controls again and runs the leak on one polynomial.
"""
import json
import sys
from math import exp, log2
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _earned_wider_counted as W
import _rime_earned as RE

HERE = Path(__file__).resolve().parent; STORE, checks = HERE/"_earned_wider_counted_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
H, C = "small, centred, 2^16 offsets", "third, centred, 2^16 offsets"
FORMS = (("a centred row", H, {}), ("two fixed coefficients", "two fixed, centred, 2^16 offsets", {}), ("180 places on a basis", "small, 180", {}), ("a third stage, C = 4", C, {}), ("a third stage, C = 8", C, dict(C=8)))
SIZES = (4, 7), (5, 9), (7, 10), (7, 13)
jobs = lambda: [("levers", f, T, T, 1.25, k) for _, f, k in FORMS for T in (9, 13, 17)] + [("levers", H, *z, 1.25, {}) for z in SIZES + ((3, 5),)] + [(k, e) for k in ("live", "ramp") for e in (False, True)]
run = lambda j: W.levers(*j[1:5], **j[5]) if j[0] == "levers" else getattr(W, j[0])(*j[1:])
def one(j): r = [float("%.5g" % x) for x in run(j)]; print(j, r, file=sys.stderr, flush=True); return json.dumps(j), r
if __name__ == "__main__":
    if "--all" in sys.argv:
        old = json.loads(STORE.read_text()) if STORE.exists() and "--more" in sys.argv else {}
        with Pool(2) as p: old.update(p.imap_unordered(one, [j for j in jobs() if json.dumps(j) not in old], 1))
        STORE.write_text(json.dumps({k: old[k] for k in map(json.dumps, jobs())}, indent=0).replace(",\n", ", ").replace("], ", "],\n")); sys.exit(0)
    S = json.loads(STORE.read_text()); at = lambda *j: S[json.dumps(j)]; kb = lambda x: ("%.0f" if x >= 99.5 else "%.1f") % x
    L, E = (json.loads((HERE/f).read_text()) for f in ("_rime_levers_rows.json", "_rime_earned_rows.json"))
    print("a fixed set on the levers' filters, kB sent; received at 9, 13, 17 signers, with a credit | under two counts, as stored")
    for name, f, k in FORMS: print("  %s:" % name, " | ".join("%s; %s" % tuple(map(kb, at("levers", f, T, T, 1.25, k)[:2])) for T in (9, 13, 17)), "||", ", ".join(kb(L["%s|3|%d|%d|0" % (f, T, T)][0]) for T in (9, 13, 17)) if not k else "-")
    print("any set, kB sent; received at", *["%d of %d" % z for z in SIZES])
    print("  no helper, a centred row, a credit:", " | ".join("%s; %s" % tuple(map(kb, at("levers", H, *z, 1.25, {})[:2])) for z in SIZES))
    print("  the same at 3 of 5: %s; %s. Under a cap of 2^24 signatures, as stored, at 3 of 5, 7 of 10, 9, 13 and 17:" % tuple(map(kb, at("levers", H, 3, 5, 1.25, {})[:2])), ", ".join(kb(L["%s|3|%d|%d|24" % (H, *z)][0]) for z in ((3, 5), (7, 10), (9, 9), (13, 13), (17, 17))))
    print("  no helper and no reduced basis, under two counts, as stored:", " | ".join(kb(L["small|3|%d|%d|0" % z][0]) for z in SIZES))
    print("tables with a check on angles, kB sent (centred) under a count of honest releases; with a credit:", " | ".join("%s: %s (%s); %s (%s)" % (n, *map(kb, at(k, False)[:2] + at(k, True)[:2])) for n, k in (("all-live, 13 of 25", "live"), ("ramp, 17 of 25, eight corrupt", "ramp"))))
    check("control: under their counts the two rows on tables return %.1f and %.1f kB (92.2 and 52.9)" % (at("live", False)[0], at("ramp", False)[0]), abs(at("live", False)[0]/92.2 - 1) < .01 and abs(at("ramp", False)[0]/52.9 - 1) < .01)
    x = W.levers(H, 13, 13, 1.0)[0]; check("control: at ratio 1 the model of the levers returns %.0f kB at 13 of 13 (394)" % x, abs(x/394 - 1) < .01)
    x = W.levers(H, 13, 13, 121.0)[0]; check("control seen to fail: with a response for each attempt it misses the row with a credit, at %.0f kB" % x, x > 1.1*at("levers", H, 13, 13, 1.25, {})[0])
    print("an untested share: row | log2 Q | r_1, r_2 of part (b) | V kappa over the rated variance, one holder | the most that attempts fall by (b)")
    top = 0
    for k in ("rated||9|9|sample|44|1.25", "rated||13|13|sample|44|1.25", "rated||17|17|sample|44|1.25", "rated||7|10|sample", "narrower|two|17|25|groups 5"):
        r = E[k]; T, g, tau = r["T"], r["N"] - r["T"] + 1, RE.F[r["fm"]]["tau"] - 1; Q = 2.0**44*r["rel"]/r["attempts"]; u = [v*v/T/(tau*Q*s*s) for v, s in zip((r["s1"], r["sr"]), r["pair"])]; top = max(top, *u)
        print("  %d of %d on %d | %.1f | %.1e, %.1e | %.1e, %.1e | %.3f%%" % (T, r["N"], r["fm"], log2(Q), u[0]/g, u[1]/g, *u, 100*(1 - exp(-T*r["lm"]*max(u)/g))))
    check("all these shares lie under 2^%.1f" % log2(top), top < 2**-12)
    low = min(np.sort(RE.fit_pool(fm, *fl)[2], 0)[:420].mean(0).min()/(RE.F[fm]["tau"] - 1) for fm, fl in ((65, (1, 4.5, 1.0)), (87, (1, 4.0, .95)))); check("the lowest seven tenths of the squared spectrum at a root have a mean of %.2f times the number of terms or more" % low, low > 1/3)
    print("the levers' row for 9 of 9 and 2^20 (first width 39,333, share 0.990, 2.6 attempts a signature): least squares errs by 1/8 of a unit of the key part after 2^%.1f responses, and 2^44 attempts give 2^%.1f or more" % (log2(64*39333**2/(48*.99**2)), 44 - log2(2.6)))
    a = W.leak(.9, 250.0**2, .35, 150000); check("at the share 0.9 the error is %.4f beside V kappa = %.4f, the key part is missed by %.3f, and rounding gives it after 150,000 responses" % a[:3], abs(a[0]/a[1] - 1) < .25 and a[2] < 1.2*(a[3] + a[1]) and a[4])
    a = W.leak(0, 600.0**2, 1.6, 40000); check("control seen to fail: with the whole shift tested the estimate misses the key part by %.2f, beside %.2f for the tested vector and %.2f for V kappa" % (a[2], a[3], a[1]), a[2] > .9*a[3] and abs(a[0]/a[1] - 1) < .25)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
