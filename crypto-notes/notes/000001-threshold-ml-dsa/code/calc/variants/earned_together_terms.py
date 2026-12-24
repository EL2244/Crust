"""Factors, small terms and levels of the options of Rime with earned responses taken together (proofs/rime-earned-together.md).

Run: python3 earned_together_terms.py   (about six minutes)
Part 1 counts the sets that serve a win. Part 2 bounds the term for taking writes back. Part 3 reads the joined parameter sets with the calls of all parties counted.
Part 4 reads the entries of calc/margins against quantum queries under the clock at Commit, with cloned credits, and Part 5 with the terms of bound sessions. Nothing is priced here.
"""
import contextlib
import copy
import io
import sys
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, e, log2

with contextlib.redirect_stdout(io.StringIO()):
    import earned_join_costs as J
EQ, mg, ok = J.EQ, J.mg, []


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


print("Part 1. The guess")


def least(T, N, f, missed):
    """The least number of sets of T - 1 parties that hold C and miss so many given parties outside C, over all C of at most f parties."""
    sets = [set(u) for u in combinations(range(N), T - 1)]
    return min(sum(set(range(c)) <= u and not u & set(range(N - missed, N)) for u in sets) for c in range(f + 1))


small = [(T, N, f) for T, N in ((3, 5), (4, 7), (5, 7), (5, 9)) for f in range(T)]
check("a count over all sets gives P_1, P_2 and the share g / (N - f) for two signatures, at 3 of 5, 4 of 7, 5 of 7 and 5 of 9",
      all([least(T, N, f, k) for k in (0, 1, 2)] == [comb(N - f - k, T - 1 - f) for k in (0, 1, 2)] and Fraction(least(T, N, f, 1), least(T, N, f, 0)) == Fraction(N - T + 1, N - f) for T, N, f in small))
check("control seen to fail: the count for one missed party is not that for none", any(least(T, N, f, 1) != comb(N - f, T - 1 - f) for T, N, f in small))
static = lambda T, N, f, k: Fraction(comb(N - f, T - 1 - f), comb(N - f - k, T - 1 - f))
sizes = ((7, 10), (11, 13), (13, 19), (17, 25))
check("with f parties named ahead the factors are (N - f) / g and C(N - f, 2) / C(g, 2), and the first is at most the number of covering sets",
      all(static(T, N, f, 1) == Fraction(N - f, N - T + 1) <= ceil(Fraction(N - f, N - T + 1)) and static(T, N, f, 2) == Fraction(comb(N - f, 2), comb(N - T + 1, 2)) for T, N in sizes for f in range(T)))
print("   bits at f = 0, on the core; on the other terms:", ", ".join("%d of %d %.1f; %.1f" % (T, N, log2(static(T, N, 0, 1)), log2(static(T, N, 0, 1) + static(T, N, 0, 2))) for T, N in sizes))

print("Part 2. Taking writes back")
worst = -1e9
joined = list(J.S.values())
more = [(0, r["fm"], r["T"], r["N"], 0, r["K"], r["G"], r["m"]) for r in joined] + [(3, 87, 17, 25, 3, 129, 4096, 34)]
for kind, fm, T, N, h, K, G, m in list(EQ.ROWS.values()) + more:
    g, k = N - T + 1, {65: 6, 87: 8}[fm]
    omega = log2(2*G*g) + 64 + 4*((k - 1)*m - 256*k)
    worst = max(worst, log2(3) + (257 + omega)/2 + log2(e*(g*2.0**64 + 1)) + log2(comb(N, T - 1)))
check("on the 16 sets of the table, row 17 and %d stored sets for adaptive corruption, eps_rp times e (g Q + 1) times P lies under 2^%d for Q, n' <= 2^256 and Q_a <= 2^64" % (len(joined), worst + 1), worst < -2400)

print("Part 3. Margins after T - 1 corruptions, in gates; at the depths 2^40; 2^64, with the calls of all N parties in n")
holders = EQ.lifted


def everyone(d, deal=0, more=0):
    q = holders(d, deal)
    run = q["let"]["Hn"].split(" + ")[-1]
    q["let"]["Hn"] = "log2(N*(2**(Qc + 13)*att + 2**Qa*(2*cand + 4*T + 1)) + N*2**24) + %d + %s" % (more, run)
    return q


gap = far = 0
for name, like, inst, b in (("8.2|1.68|208.5|0.95|13|13|sample", 2, "mlwe-grid65-wide", 8), ("0.7|0.45|222.1|2|17|17|sample", 10, "mlwe-glaze87-late", 12),
                            ("0.7|0.45|222.1|2|13|19|groups 3", 13, "mlwe-glaze87-late", 10), ("0.7|0.5|227|2|17|25|groups 5", 14, "half", 0), ("0.7|0.5|227|0.7|17|25|groups 5", 14, "half", 10)):
    d, r = J.entry(name, like, inst)
    got = []
    for way in (holders, everyone, lambda x, deal=0: everyone(x, deal, 100)):
        EQ.lifted = way
        got.append(J.three(d, Ad=1, Rl=1)[1] + J.three(d, b, Ad=1)[1])
    gap, far = max(gap, *[abs(x - y) for x, y in zip(got[0], got[1])]), max(far, *[abs(x - y) for x, y in zip(got[0], got[2])])
    print("   %d of %d, %s, coin of %d bits: flagged %s | strong answered %s" % (r["T"], r["N"], inst, b, "; ".join("%+.1f" % x for x in got[1][:3]), "; ".join("%+.1f" % x for x in got[1][3:])), flush=True)
check("no margin moves by 0.05 bit against the calls of the holders alone (%.3f); control seen to fail: 2^100 times the calls move one by %.0f bits" % (gap, far), gap < .05 and far > 1)

print("Part 4. Levels at the depths 2^40; 2^64: no clone, 2^34 cloned credits, any number")
for ident, att in (("rime-earned", 68), ("rime-earned", 5), ("rime-earned-any", 10), ("rime-earned-groups", 60)):
    d = next(x for x in EQ.designs if x["id"] == ident and x["model"] == "QROM" and not mg.is_strong(x) and x["setting"]["att"] == att)
    print("   %d of %d, K = %d: %s" % (d["setting"]["T"], d["setting"]["N"], att,
          " | ".join("; ".join("%.1f" % EQ.pr[m].level(d, over)[0] for m in ("q40", "q64")) for over in ({}, dict(cp=1, Qcp=34, cs=1), dict(cp=1, Qcp=40, cs=2)))), flush=True)


def gated(d, f, bits=256):
    """The entry with the factor and the terms of Theorem 3 (a) and Table 2, for a static set of f corrupt parties and runs."""
    d = copy.deepcopy(d)
    L, h0, kind = d["let"], d["setting"]["N"] - f, {"rime-earned": 1, "rime-earned-any": 2, "rime-earned-groups": 3}[d["id"]]
    run, sets = {1: "G", 2: "Gk", 3: "Rg"}[kind], "parties" if kind == 1 else "sets"
    new = {k: "log2(%d/g)" % h0 for k in ("ad", "adc", "adr") if k in L}
    new["Hn"] = L["Hn"].replace("(N if Ad else g)", "N").replace("4*T", "4*T + 6")
    new["nF"] = "log2(binom(h0 + 1, 2) + 1)" if kind == 1 else "log2(g + binom(h0, 2))"
    new["j32"] = {1: "log2(h0 + (h0 + 1)*2**G)", 2: "Gk + log2(2*h0 + h0*h0 + 2)", 3: "log2(1 + binom(h0 - 2, h - 2)*2**G + 2**G)"}[kind]
    new["j64"] = {1: "G + log2(2*h0 + h0*N + 2**Qc)", 2: "log2(h0 + h0*2**Gk + g*2**(Gk + Qc))", 3: "log2(h0 + 2*h0*2**G + g*2**(G + Qc))"}[kind]
    if kind == 1:
        new["e0"] = "G + log2(1.01*h0) - 256"
    d["let"] = {k: new.get(k, v) for k, v in L.items()}
    d["counts"]["h0"] = h0
    on = {sets: "ad" if kind == 1 else "adr"}
    d["terms"] = [t for t in d["terms"] if t["instance"] not in ("mldsa-87", "mlkem-1024")] + [dict(instance="mldsa-87", role="machinery", loss=dict(on, keys="log2(h0)"))]
    if h0 > 1:
        d["terms"].append(dict(instance="mlkem-1024", role="machinery", loss=dict(on, hybrid=run + " + log2(h0*(h0 - 1)/%d)" % (2 if kind == 2 else 1))))
    d["hash"].append(dict(log2="2 + D + Qh - %d" % bits, short="search on gates", root=True, under=dict(on, keygen=run)))
    d["stat"] += [dict(log2="1 + Hn - 256", under=dict(on, keygen=run)), dict(log2=run + " + 2*log2(h0) - 174", under=on), dict(log2="2*G + 2*log2(h0) - 255", under=on)]
    return d


print("Part 5. Bound sessions, flagged win, padded opening, no cloned credit: levels at the depths 2^40; 2^64 with no gates | at f = T - 1 | at f = 0 (what binds; level without MLWE)")
drop = near = 0
for ident, att in (("rime-earned", 68), ("rime-earned", 5), ("rime-earned-any", 10), ("rime-earned-groups", 60)):
    d = next(x for x in EQ.designs if x["id"] == ident and x["model"] == "QROM" and not mg.is_strong(x) and x["setting"]["att"] == att)
    over, T, N = dict(Rl=1, pad=1) if "pad" in d["counts"] else dict(Rl=1), d["setting"]["T"], d["setting"]["N"]
    got = [[EQ.pr[m].level(x, over) for m in ("q40", "q64")] for x in (d, gated(d, T - 1), gated(d, 0))]
    rest = [EQ.pr[m].level(gated(d, 0), over, (d["terms"][0]["instance"],))[0] for m in ("q40", "q64")]
    near = max(near, *[a[0] - b[0] for a, b in zip(got[0], got[1])])
    drop = max(drop, *[a[0] - b[0] - log2(N/(N - T + 1)) for a, b in zip(got[0], got[2])])
    print("   %d of %d, K = %d: %s (%s; %s)" % (T, N, att, " | ".join("; ".join("%.1f" % x[0] for x in y) for y in got), ", ".join(x[2] for x in got[2]), "; ".join("%.1f" % x for x in rest)), flush=True)
short = EQ.pr["q64"].level(gated(d, T - 1, 192), over)[0]
check("at f = T - 1 these terms lower a level by %.2f bit at most" % near, near < .1)
check("beside the factor N / g, these terms lower a level at f = 0 by %.1f bit at most; control seen to fail: with tags of 24 bytes the last set falls to %.0f" % (drop, short), drop < .5 and short < 190)
print("%d of %d checks hold" % (sum(ok), len(ok)))
sys.exit(0 if all(ok) else 1)
