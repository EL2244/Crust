"""Joined rows of Rime with earned responses: falls of all but one, the strong form and quantum queries at once (section 8 of proofs/rime-earned-properties.md).

Run: python3 earned_join_costs.py   (about two minutes)
Rows come from the stored searches, terms from the entries of calc/margins and earned_quantum_terms.py. The widths (0.7, 0.5) take their stored prices (margins/narrow_keys.py). Nothing is priced here.
Memory holds states and stored replies, at the rates of the crate (_earned_memory.py).
"""
import contextlib
import copy
import io
import json
import sys
from math import comb, exp, log, log2
from pathlib import Path

import _earned_memory as EM
import _rime_earned as RE
from _rime_capped import session
with contextlib.redirect_stdout(io.StringIO()):
    import earned_quantum_terms as EQ

here, mg, ok = Path(__file__).resolve().parent, EQ.mg, []
S = json.loads((here/"_earned_adaptive_rows.json").read_text())
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
EQ.instances["half"] = json.loads((here.parent/"margins/_data/quoted/narrow-keys.json").read_text())["instances"]["narrow-half"]


def entry(name, like, inst):
    """The entry of margins for the row like, with the numbers of a stored row."""
    r = S[name]; eps = RE.smooth(r); x = RE.exact(r, eps=(max(eps[0], -1500), max(eps[1], -60))); g = r["N"] - r["T"] + 1
    lam = x["mlwe"] - r["P"]*(1/(x["a"]*(1 - 1/x["R"])) + 2**-14) + log2(r["pp"]) - (x["ls"] + 2**-13)/log(2)
    d = copy.deepcopy(next(y for y in EQ.rows if y["setting"]["row"] == like))
    d["setting"].update(att=r["K"], Dr=r["D"], M=exp(r["lm"]), best=r["pick"][0], fit=r["pick"][1], pp=r["pp"], a=x["a"], R=x["R"], g0=x["g0"],
                        xa=log2((lam*log(2)/g - 2**(44 + x["g0"])/r["D"])*r["pick"][0]/r["pick"][1]) - 44)
    d["terms"][0]["instance"] = inst
    return d, r


def strong(d, b):
    """The answered win for the flip, by the partition (b = 0) or a coin, and MSIS beside it."""
    d = copy.deepcopy(d)
    for t in d["terms"]:
        if "flip" in t["loss"]:
            t["loss"]["flip"] = "pw*%d" % b if b else "pw*(log2(N - T + 1) + Qr + 1.4427)"
    runs = {k: v for k, v in d["terms"][0]["loss"].items() if k in ("keygen", "sets", "parties")}
    d["terms"].append(dict(instance=d["setting"]["st"][2:], role="core", loss=runs))
    return d


def level(d, model, mark, **over):
    x, _, binds, _ = EQ.pr[model].level(d, over)
    return x - mg.yardstick(EQ.pr[model], mark), binds


def three(d, b=None, **over):
    out = []
    for m in ("gates", "q40", "q64"):
        e = d if m == "gates" else EQ.lifted(d)
        out.append(level(e if b is None else strong(e, b), m, b is not None, **over))
    return "; ".join("%+.1f" % x for x, _ in out) + " (" + ", ".join(y for _, y in out) + ")", [x for x, _ in out]


def sent(r, b):
    T, g = r["T"], r["N"] - r["T"] + 1; resp, fixed = 32*RE.F[r["fm"]]["l"]*(20 if g > 1 else 19), 224 + 32*(T - 1)*(g > 1)
    s = session(r["live"]*exp(-T*r["lm"]), r["c"]*(1 - (2.**-b if b else 0))**T, r["K"], r["ask"], r["b"], resp + (g > 1 and b > 0), fixed, 1)
    return s[0]/1e3, r["down"]*s[6]/r["sessions"], s[1], s[2]/s[3]/r["D"], 3*EM.held(r["fm"], r["K"])


if __name__ == "__main__":
    d, r = entry("0.7|0.45|222.1|2|17|25|groups 5", 14, "mlwe-glaze87-late")
    check("control: row 14 returns the entry of the margins (xa %.2f for -51.36), 511 kB (%.0f) and the margins of section 7: %s" % (d["setting"]["xa"], sent(r, 0)[0], three(d, Ad=1)[0]),
          abs(d["setting"]["xa"] + 51.36) < .05 and abs(sent(r, 0)[0] - 511) < 1 and ["%+.1f" % x for x in three(d, Ad=1)[1][1:]] == ["-4.7", "-2.8"])
    check("control seen to fail: on the price of the narrower key the row of 900 kB falls under the level", three(entry("0.7|0.5|227|0.7|17|25|groups 5", 14, "mlwe-glaze87-late")[0], Ad=1)[1][0] < -3)
    check("the rates of memory, which are fitted to the crate's %d runs with spare sessions, meet them within 2%%, and give three sessions %.1f and %.0f MB at 13 of 13 and 17 of 17 on ML-DSA-65 (K 68 and 556 in rime_earned_costs.out); control seen to fail: 10.2 and 13.9 kB for an attempt" % (len(EM.gaps()), 3*EM.held(65, 68), 3*EM.held(65, 556)),
          len(EM.gaps()) > 10 and max(EM.gaps()) < .02 and min(EM.gaps({65: (0, .0102), 87: (0, .0139)})) > .5)
    print("margins in bits after T - 1 falls, in gates; at the depths 2^40; 2^64 (what binds). The strong form stands beside the strong form of a stock key: %s" % "; ".join("%.1f" % mg.yardstick(EQ.pr[m], True) for m in ("gates", "q40", "q64")))
    for name, like, inst, bs in (("8.2|1.68|208.5|0.95|13|13|sample", 2, "mlwe-grid65-wide", (0, 6, 8)), ("0.7|0.45|222.1|2|17|17|sample", 10, "mlwe-glaze87-late", (0, 12, 16)),
                                 ("0.7|0.45|222.1|2|13|19|groups 3", 13, "mlwe-glaze87-late", (0, 10, 12)), ("0.7|0.45|222.1|1.2|13|19|groups 3", 13, "mlwe-glaze87-late", (0, 10, 12)),
                                 ("0.7|0.5|227|2|17|25|groups 5", 14, "half", (0, 8)), ("0.7|0.5|227|0.7|17|25|groups 5", 14, "half", (0, 6, 7, 8, 10))):
        d, r = entry(name, like, inst)
        print(name, "| K %d, D %d | approval %s | flagged %s" % (r["K"], r["D"], three(d, Ad=1)[0], three(d, Ad=1, Rl=1)[0]))
        print("   widths %.0f; %.0f; %.0f; %.0f, grids %d, %d, %d, %d; %d, filter %s, G %d, pick %d of %d, M %.3f | partition with no fall %s | two runs: flagged %s, strong at b = %d %s | online error 2^%.1f | log2 signatures %.1f, rounds for a new set %.0f, gates add %.1f%%"
              % (*[r[x]/r["T"]**.5 for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], r["filt"][1:], r["G"], *r["pick"], exp(r["lm"]), three(d, 0)[0].split(" (")[0],
                 three(d, Ad=1, Rl=1, G=1)[0].split(" (")[0], bs[-1], three(d, bs[-1], Ad=1, G=1)[0].split(" (")[0], EQ.pr["gates"].online(d, dict(Ad=1, Rl=1)),
                 44 - log2(r["attempts"]*sent(r, bs[-1])[1]/r["down"]), sent(r, bs[-1])[2] + 3*r["sessions"]*sent(r, bs[-1])[1]/r["down"], (32 + 32*(r["T"] - 1)*(2 + (r["N"] == r["T"])))*r["sessions"]/r["kB"]/10))
        for b in bs:
            print("   b = %d: %.1f; %.1f kB, %.1f rounds, earned over spent %.2f, three sessions %.1f MB | strong answered %s" % (b, *sent(r, b), three(d, b, Ad=1)[0]) + (" | a deal %s" % "; ".join("%+.1f" % level(strong(EQ.lifted(d, 1), b), m, True, Ad=1)[0] for m in ("q40", "q64")) if like > 12 else ""), flush=True)
    for ident, T, how in (("rime-flags", 3, {}),):
        got = [next(x for x in EQ.designs if x["id"] == ident and x["model"] == m and not mg.is_strong(x) and x["setting"]["T"] == T and all(x["setting"][a] == v for a, v in how.items())) for m in ("ROM", "QROM")]
        print("%s at T = %d, as the margins hold it, with the switch for falls: %s" % (ident, T, "; ".join("%+.1f" % level(got[m != "gates"], m, False, **{a: 1 for a in ("Ad",) if a in got[m != "gates"].get("counts", {})})[0] for m in ("gates", "q40", "q64"))),
              ["Ad" in x.get("counts", {}) for x in got])
    print("ML-KEM-1024 for 2^10 devices at 17 of 25, after falls, in gates: %+.1f" % (EQ.pr["gates"].price("mlkem-1024") - mg.yardstick(EQ.pr["gates"], False) - 10 - log2(9) - log2(comb(25, 16))))
    print("a guess of 9 holders among 2^10 seeds: %.1f bits; names of one party under falls at 17 of 25: %.1f bits; a root of the count of signatures grows by %.2f; the cross term at 1/8: %.2f bit, and %.1f on the online error"
          % (log2(comb(1024, 9)), log2(comb(24, 16)), ((42 + log2(comb(25, 16)))/42)**.5, log2(9/8), log2(9)))
    print("bound sessions under falls, bits: T of N | the guess of section 3 | the sum over final sets")
    for T, N in ((13, 13), (17, 17), (7, 10), (13, 19), (17, 25)):
        print("   %d of %d | %.1f | %.1f" % (T, N, log2(comb(N, T - 1)), log2(sum(comb(N, f)*(N - f)/(N - T + 1) for f in range(T)))))
    check("the sum is T 2^(T - 1) at N = T", abs(sum(comb(13, f)*(13 - f) for f in range(13)) - 13*2**12) < 1)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
