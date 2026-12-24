"""Where local tests on fresh pieces end at 17 of 25 on ML-DSA-87: the price with free tails, a bound on proofs, unequal rests and weights that miss their sums.

Run: python3 earned_nearer_road_end.py [--all]   (about ten minutes on two cores)
--all searches the rows of the ladder again (about a quarter of an hour on two cores) and stores them in _earned_road_end_rows.json. Prices of keys are those that proofs/glaze-narrower-key.md prints.
"""
import json
import sys
from math import exp, log, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

from scipy.integrate import quad

import _earned_road_end as RD
import _group_keys as GK

STORE, checks = Path(__file__).resolve().parent/"_earned_road_end_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
KEYS = {"wider": ((1.0, .663), 242.8), "narrower": ((.7, .45), 222.1), "narrowest": ((.6, .42), 217.8)}
JOBS = [(s, m0, lv, "narrower") for s in list(RD.STEPS)[1:] for m0 in (2.737, 2.40, 2.21) for lv in ("two", "level")] + [(s, m0, lv, "narrowest") for s in ("all norms", "flat") for m0 in (2.737, 2.40) for lv in ("two", "level")]
name = lambda j: "|".join(map(str, j))
def one(j, **k): key = KEYS[j[3]]; r = RD.row(j[0], j[1], 2.0 if j[2] == "two" else round(key[1] - 205.3, 1), key, **k); return name(j), {x: r[x] for x in ("kB", "down", "attempts", "lm", "nu", "c", "live", "b", "rounds", "rel", "s1", "sa", "sb", "sr", "m")}
def bound(j):
    key, lv, m0, how, peak, k = j; pair, P = KEYS[key]; whole, point, g = 17*sqrt(17*m0), sqrt(17*m0), 9
    if how == "unequal": s = 16 + (17*m0 - 16)**(1/3); whole, point, g = s**1.5, sqrt(s), 1
    return RD.over_shapes(pair, P, 2.0 if lv == "two" else P - 203.8, g*2.0**44, whole, point, peak, **k)
if __name__ == "__main__":
    if "--all" in sys.argv:
        with Pool(2) as p: STORE.write_text(json.dumps(dict(p.map(one, JOBS, 1)), default=float, indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n"))
        sys.exit(0)
    S = json.loads(STORE.read_text()); at = lambda *j: S[name(j)]
    print("1. kB sent, two bits; level | attempts, M^17, ln M / nu at two bits")
    for j in JOBS[::2]: a, b = S[name(j)], at(j[0], j[1], "level", j[3]); print("  %s key, factor %s, %s: %.0f; %.0f | %.1f, %.1f, %.2f; rounds %.1f; %.0f B an attempt, verifier %.2f" % (j[3], j[1], j[0], a["kB"], b["kB"], a["attempts"], exp(17*a["lm"]), a["lm"]/a["nu"], a["rounds"], a["b"], a["c"]))
    x = RD.row("none", 2.737, 2.0, only=(118000, 42000, 22000, 65000, 41), fine=180, filters=RD.RE.FILTERS[3:4])["kB"]; check("control: row 14 returns %.0f kB (511)" % x, abs(x/511 - 1) < .01)
    r = at("flat", 2.40, "two", "narrower"); x = one(("flat", 2.40, "two", "narrower"), only=tuple(r[k] for k in ("s1", "sa", "sb", "sr", "m")))[1]["kB"]; check("a stored row is found again (%.1f kB)" % x, abs(x/r["kB"] - 1) < .01)
    print("2. the bound: attempts; kB on normal noise; bytes an attempt; shape; b_0; verifier's share")
    B = [(k, lv, m0, "alike", 10, {}) for k, m0 in (("narrower", 2.21), ("narrower", 2.37), ("narrower", 2.70), ("narrowest", 2.21), ("wider", 2.21), ("wider", 2.37), ("narrower", 1.0)) for lv in ("two", "level")]
    B += [("narrower", lv, 2.21, h, p, {}) for h, p in (("alike", 59), ("unequal", 10), ("unequal", 59)) for lv in ("two", "level")]
    B += [("narrower", "level", 2.21, "alike", 10, k) for k in (dict(tau=57), dict(lnj=log(2.0**24)), dict(more=.06))]
    B += [(k, lv, m0, "alike", 10, dict(three=True)) for k, m0 in (("narrower", 2.21), ("narrower", 2.37), ("narrower", 2.70), ("narrowest", 2.21), ("wider", 2.21)) for lv in ("two", "level")]
    B += [("wider", "two", 2.21, "unequal", 10, {}), ("wider", "level", 2.21, "unequal", 10, {}), ("wider", "level", 2.21, "alike", 59, {})]
    J22 = log(2.0**22); best = quad(lambda x: x*64*RD.RE.ndtr(x)**63*exp(-x*x/2)/sqrt(2*pi), -9, 9)[0]      # the mean of the largest of 64 normal values
    B += [("narrower", lv, 2.21, "alike", 10, k) for k in (dict(lnj=J22), dict(lnj=J22, three=True)) for lv in ("two", "level")]
    B += [("narrower", lv, 2.21, h, 59, dict(lnj=J22, three=True)) for h in ("alike", "unequal") for lv in ("two", "level")] + [(k, "level", 2.21, "alike", 10, dict(pick=round(best, 3))) for k in ("narrower", "wider")]
    FIT = dict(fit=RD.RE.F[87]["wider"]); B += [(*j[:5], FIT) for j in B[:8]]      # with the factor that the model of hints takes beside a centred row
    RD.spread(); RD.front(); RD.front(**FIT); RD.front(three=True); RD.front(lnj=J22, three=True)
    with Pool(2) as p: out = p.map(bound, B, 1)
    for j, v in zip(B, out): print("  %s, %s, factor %s, %s, peak %d tau %s: %.2f; %.2f; %.0f; %s; %.5f; %.2f" % (*j[:5], j[5] or "", *v[:3], " ".join(map(str, v[3])), *v[4:]))
    up = [b[i]/a[i] for a, b in zip(out, out[-8:]) for i in (0, 1)]; check("the factor on hints raises attempts and kB by %.1f to %.1f%%" % (100*min(up) - 100, 100*max(up) - 100), 1.03 < min(up) and max(up) < 1.06)
    h2 = lambda e: -e*log2(e) - (1 - e)*log2(1 - e); print("  any public opening: %.0f B an attempt" % (256*(log2(8380417/(2*261888 + 2000)) + log2(17)/2 - h2(75/2048) - 75/2048)))
    b0, cv = out[1][4], out[1][5]; top = 590*(.45/out[1][3][3]/b0)**2; print("  any key-free simulation, tests along one rest, at the shape of the second line, where one term has the share %.4f: two bits %.1f, level %.1f" % (top, *(RD.along(17, b0*sqrt(17*2.21), 2.21, L, 9*2.0**44, top, cv) for L in (2.0, 18.3))))
    r = at("flat", 2.21, "two", "narrower"); n = RD.least(17, round(r["nu"], 5), 17*r["nu"], 222.1, 2.0, 9*2.0**44, 1e5)[0]
    check("at the shift of the row with free tails the bound reads %.1f under its M^17 = %.1f, by less than 5%%" % (n, exp(17*r["lm"])), .95 < n/exp(17*r["lm"]) < 1)
    n2 = RD.least(17, round(r["nu"], 5), 17*r["nu"], 222.1, 2.0, 9*2.0**54, 1e5)[0]; check("control seen to fail: read at 2^54 attempts the bound (%.1f) passes this M^17" % n2, n2 > exp(17*r["lm"]))
    side = [((9 if j[3] == "alike" else 1)*2.0**44/RD.LN2/(2.0 if j[1] == "two" else KEYS[j[0]][1] - 203.8), 1.2*v[0]) for j, v in zip(B, out)]
    check("the side terms: mu (a - 1) is over 2.1e6, and the verifier's error under 8e-4 of a signature", all(.04*q/(17*n) > 2.1e6 and 17*n/sqrt(q) < 8e-4 for q, n in side))
    print("3. unequal rests: the root of the least factor; local minima from two unequal starts, with the largest over the least squared length")
    for T, N, F in ((3, 5, 1.358), (5, 7, 1.481), (4, 7, 1.525)):
        u, v = RD.unequal(T, N, min), RD.unequal(T, N, lambda s: s[sum(s) % len(s)]); check("%d of %d: %.4f; %.4f (%.4f), %.4f (%.4f)" % (T, N, sqrt(F), *u, *v), abs(u[0] - sqrt(F)) < 1e-3 and abs(v[0] - sqrt(F)) < 1e-3)
    x = RD.unequal(3, 5, min, 1); check("control seen to fail: after one turn the rests are unequal (%.3f, ratio %.1f)" % x, x[0] > 1.17 and x[1] > 2)
    print("4. weights that miss (1) by e: m_0 at e = 0, 1e-4, 4e-4, 1e-3 | the precision that 9 * 2^44 / 115 releases add at 4e-4, at the mean and at the peak on the fine width")
    for h in (3, 5, 9): print("  h = %d:" % h, ", ".join("%.3f" % RD.missed(GK.Key(17, 25, h, g0=3), e, 3000) for e in (0, 1e-4, 4e-4, 1e-3)))
    q = 9*2.0**44/115*(4e-4)**2*59*.45**2; print("  %.3f, %.2f" % (q*(215/10186**2 + 41/5336**2)/256, 4*q/5336**2))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
