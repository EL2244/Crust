"""What Rime with earned responses sends, on ML-DSA-65 and -87, when no party counts attempts or responses.

Run: python3 rime_earned_costs.py [--all [--more]]
Rows are stored in _rime_earned_rows.json (--all searches them again, in about an hour on two cores, and --more starts from the stored shapes). Each run reads the rows that it lists one by one and all rows past 2^44 attempts by the formulas of the theorems, simulates the credit and searches a sample again. M is printed rounded up.
Rounds and work after the message count with spare sessions ready for the repeats, so all work of Commit, Open and Refine counts as ahead. Work is an estimate at typed rates for an attempt, which rest on a check against the crate's runs in benchmarks/rows alone. Hours count samples at the times stored there for key checks, each projected from a part of one run, in the mean over runs until a key passes. The time for several rests comes from one row (7 of 10, m = 34), so it is rough on the others and errs low at m = 41, and the levers' filter has no run.
A row covers 2^44 attempts of each party unless it names more. Widths on ML-DSA-65 are pairs that security/margins.md prices, and so are the three keys on ML-DSA-87.
"""
import json
import sys
from math import ceil, comb, exp, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

from scipy.optimize import brentq
from scipy.special import ndtr

import _rime_earned as RE

STORE, checks = Path(__file__).resolve().parent/"_rime_earned_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
KEYS = {"rated": (RE.RATED, 204), "stock": (((sqrt(20/3),)*2,), 203.8), "stock 87": ((sqrt(2),)*2, 267.0), "wider": ((1.0, .663), 242.8), "narrower": ((.7, .45), 222.1)}
SHARE = {(7, 10): (1.856, 5.024), (9, 13): (2.005, 6.743), (11, 13): (1.716, 3.773), (13, 19): (2.223, 10.06), (17, 25): (2.378/.99, 0)}      # the variance of a rest and of a piece (rime_capped_any.py); 17 of 25 is recentred
SAMPLES = {(65, 7, 10): 5e7, (65, 9, 13): 1e7, (65, 11, 13): 7e7, (87, 7, 10): 1e8, (87, 13, 19): 3e6}
GROUPS = {(17, 25, 5): 2.737, (17, 25, 4): 3.035, (17, 25, 3): 3.599, (13, 19, 3): 2.940, (13, 19, 2): 3.870}
def row(key, level, T, N, how, la=44, ratio=1.25, first=None, **more):
    """level: 2 bits lost, or all but 1.5 of the room over ML-DSA-65's level. how: sample, loose (a sample on the levers' filter), listed (1,000 sets), none, none 90, none mild (the milder filter), true, or groups h."""
    fm, (pr, P) = 65 if key in ("rated", "stock") else 87, KEYS[key]; k = dict(stock="stock" in key, ratio=ratio, check=how if how in ("none", "true") else "none" if how[0] in "ng" else "sample")
    keys = pr if key == "rated" else ((pr[0], .7),) if key == "stock" else ((pr, round(P - 205.3, 1) if level == "level" else 2.0),); least = min(x[0][1] for x in keys)
    if N > T: m0, piece = SHARE[T, N]; k.update(m0=m0, wide=comb(N, T - 1)*(piece + 1/(12*least**2)) if piece else 320)
    if how[0] == "g": k.update(m0=GROUPS[T, N, int(how[-1])], wide=320)
    if how == "none 90": k.update(bits=90)
    if k["check"] == "none": k.update(filters=RE.FILTERS[1:4], admit=(.96,))
    else: k.update(n=int(2e7 if how == "listed" else SAMPLES.get((fm, T, N), 1e9 if fm == 65 or T > 17 or la > 44 else 1e8)), filters=RE.FILTERS[:2], admit=(.99 if k["stock"] else .987,))
    if how == "listed": k.update(sets=1000*T//N)
    if how in ("loose", "none mild"): k.update(filters=RE.FILTERS[how != "loose":][:1])
    k.update(more); r = first or RE.price(fm, T, N, la, keys, P, **k)
    return RE.price(fm, T, N, la, ((tuple(r["pair"]), r["L"]),), P, **dict(k, filters=[tuple(r["filt"])], only=tuple(r[x] for x in ("s1", "sa", "sb", "sr", "m")), fine=r["chi"]))
BARE = (("narrower", "two", 17, 17, "sample"), ("narrower", "two", 13, 19, "none"), ("narrower", "two", 17, 25, "groups 5"), ("narrower", "level", 17, 25, "groups 5"))
def jobs():
    j = [("rated", "", T, T, "sample", 44, r) for T in (9, 11, 13, 17) for r in (1.25, 1.1)] + [("stock", "", T, T, "sample") for T in (9, 11, 13)] + [("rated", "", *s, "sample") for s in ((7, 10), (9, 13), (11, 13))]
    j += [("rated", "", T, T, "sample", la) for T in (9, 11, 13) for la in (54, 64)] + [("rated", "", *s, "none") for s in ((9, 9), (13, 13), (7, 10), (9, 13))]
    for key in ("narrower", "wider", "stock 87"):
        for lv in ("two", "level"):
            j += [(key, lv, T, T, "sample") for T in (9, 13, 17, 25)]
            if key[0] != "s": j += [(key, lv, 17, 17, "none"), (key, lv, 7, 10, "sample"), (key, lv, 7, 10, "none")] + [(key, lv, *s, h) for s in ((13, 19), (17, 25)) for h in ("none", "listed", "true")] + [(key, lv, 13, 19, "sample"), (key, lv, 17, 25, "none 90")]
        if key[0] != "s": j += [(key, lv, T, N, "groups %d" % h) for T, N, h in GROUPS for lv in ("two", "level")] + [(key, "level", *s, la) for la in (54, 64) for s in ((9, 9, "sample"), (13, 13, "sample"), (17, 17, "sample"), (25, 25, "sample"), (7, 10, "none"), (13, 19, "none"), (17, 25, "none"), (17, 25, "listed"))]
    j += [("rated", "", T, T, "loose") for T in (9, 11, 13, 17)] + [(k, lv, *s, "none mild") for k in ("narrower", "wider") for lv in ("two", "level") for s in ((13, 19), (17, 25))]
    return j + [(k, lv, T, N, h, 44, 0, p) for k, lv, T, N, h in (("rated", "", 9, 9, "sample"), ("rated", "", 13, 13, "sample"), ("rated", "", 17, 17, "sample"), ("narrower", "level", 17, 25, "none"), ("wider", "level", 17, 17, "sample"), *BARE) for p in (4, 2, 1)]
name = lambda j: "|".join(map(str, j))
def one(j, first=None): r = row(*j[:7], first=first, **(dict(per=j[7]) if len(j) > 7 else {})); print(name(j), r and round(r["kB"], 1), file=sys.stderr, flush=True); return name(j), {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in r.items() if k not in ("tot", "sv")}
if __name__ == "__main__":
    if "--all" in sys.argv:
        old = json.loads(STORE.read_text()) if STORE.exists() and "--more" in sys.argv else {}
        with Pool(2) as p: old.update(p.starmap(one, [(j, old.get(name(j))) for j in jobs()], 1))
        STORE.write_text(json.dumps({k: old[k] for k in map(name, jobs())}, indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n")); sys.exit(0)
    S = json.loads(STORE.read_text()); at = lambda *j: S.get(name(j)); kb = lambda r: "-" if not r else ("%.0f" if r["kB"] >= 99.5 else "%.1f") % r["kB"]; both = lambda r: "-" if not r else "%s; %.0f" % (kb(r), r["down"])
    old = json.loads((STORE.parent/"_rime_levers_rows.json").read_text()); lev = lambda T, N, u=3: old["small, centred, 2^16 offsets|%d|%d|%d|0" % (u, T, N)][0]
    print("ML-DSA-65, kB sent; received | rounds, attempts, D, log2 signatures | two counts (levers) | ratio 1.1 | no credit: four, two, one responses a session | no key check | 2^54, 2^64 attempts | Glaze centred, with shared proofs, on modules, on transfers")
    for T, N in ((9, 9), (11, 11), (13, 13), (17, 17), (7, 10), (9, 13), (11, 13)):
        r = at("rated", "", T, N, "sample", 44, 1.25) or at("rated", "", T, N, "sample"); gz = [old.get("%s|3|%d|%d|0" % (x, T, N), ["-"])[0] for x in ("Glaze", "Glaze, shared proofs", "Glaze on modules, long pools", "Glaze on transfers")]
        print("  %d of %d: %s | %.1f, %.0f, %d, %.1f | %.0f | %s | %s, %s, %s | %s | %s, %s | %s" % (T, N, both(r), r["rounds"], r["attempts"], r["D"], 44 - log2(r["attempts"]), lev(T, N), kb(at("rated", "", T, N, "sample", 44, 1.1)), *[kb(at("rated", "", T, N, "sample", 44, 0, p)) for p in (4, 2, 1)],
              kb(at("rated", "", T, N, "none")), *[kb(at("rated", "", T, N, "sample", la)) for la in (54, 64)], ", ".join("%.0f" % x if x != "-" else x for x in gz)))
    print("  on the levers' filter:", "; ".join("%d of %d: %s" % (T, T, kb(at("rated", "", T, T, "loose"))) for T in (9, 11, 13, 17)))
    print("  stock pieces (rung 2):", "; ".join("%d of %d: %s" % (T, T, both(at("stock", "", T, T, "sample")).replace(";", ",")) for T in (9, 11, 13)))
    print("ML-DSA-87, kB sent at two bits lost; at ML-DSA-65's level and 1.5 bits over it")
    for key in ("stock 87", "wider", "narrower"):
        print("  %s key:" % key, " | ".join("%d of %d %s: %s; %s" % (T, N, h, kb(at(key, "two", T, N, h)), kb(at(key, "level", T, N, h))) for T, N, h in [(T, T, "sample") for T in (9, 13, 17, 25)] + (key[0] != "s")*[(17, 17, "none"), (7, 10, "sample"), (7, 10, "none"), (13, 19, "sample"), (13, 19, "listed"), (13, 19, "none"), (13, 19, "none mild"), (13, 19, "true"), (17, 25, "listed"), (17, 25, "none"), (17, 25, "none mild"), (17, 25, "none 90"), (17, 25, "true")]))
        if key[0] == "s": continue
        print("    on small groups, no check:", " | ".join("%d of %d, groups of %d: %s; %s" % (T, N, h, *[kb(at(key, lv, T, N, "groups %d" % h)) for lv in ("two", "level")]) for T, N, h in GROUPS))
        print("    2^54, 2^64 attempts, at the level:", "; ".join("%d of %d %s: %s, %s" % (*s, *[kb(at(key, "level", *s, la)) for la in (54, 64)]) for s in ((9, 9, "sample"), (13, 13, "sample"), (17, 17, "sample"), (25, 25, "sample"), (7, 10, "none"), (13, 19, "none"), (17, 25, "listed"), (17, 25, "none"))))
    print("  no credit, four, two and one responses a session:", "; ".join("%s %s, %d of %d %s: %s" % (*j, ", ".join(kb(at(*j, 44, 0, p)) for p in (4, 2, 1))) for j in (("narrower", "level", 17, 25, "none"), ("wider", "level", 17, 17, "sample"), *BARE)))
    pf = lambda t, sq, pk, c8: (1 - comb(t, 2)/sq - 128*c8*(t/(pk - 1))**4)*(t + 1)/512
    check("the proved share of fit values is %.4f on ML-DSA-65 and %.4f on ML-DSA-87; a masked response takes %d and %d blocks" % (pf(48, 2048, 490, 25.7), pf(59, 3042, 600, 25.4), -(-3200//136), -(-4480//136)), pf(48, 2048, 490, 25.7) > .013 and pf(59, 3042, 600, 25.4) > .0152 and 24 + 72/59 + 9/59 < 25.4)
    CH = [("rated", "", T, T, "sample", 44, 1.25) for T in (9, 11, 13, 17)] + [("stock", "", 9, 9, "sample"), ("stock", "", 13, 13, "sample"), ("rated", "", 7, 10, "sample"), ("rated", "", 11, 13, "sample"), ("stock 87", "two", 13, 13, "sample"), ("stock 87", "level", 17, 17, "sample")]
    CH += [(k, lv, *s) for k in ("wider", "narrower") for s in ((17, 17, "sample"), (13, 19, "none"), (17, 25, "none")) for lv in ("two", "level")] + [("narrower", "level", *s) for s in ((25, 25, "sample"), (7, 10, "none"), (17, 25, "listed"), (17, 25, "groups 4"), (17, 25, "none mild"))] + [("rated", "", 17, 17, "loose")] + [(k, lv, 17, 25, "groups 5") for k, lv in (("narrower", "two"), ("narrower", "level"), ("wider", "level"))] + [("narrower", "two", 13, 19, "groups 3")]
    runs = {}
    for v in map(json.loads, (STORE.parent/"../../../benchmarks/rows/rime-earned.jsonl").read_text().splitlines()): runs.setdefault(v["id"].replace(v["what"] + "-", "", 1), dict(v["setting"]))[v["what"]] = v["value"]
    nc = {o["number"]: o["nc"] for o in json.loads((STORE.parent/"_rime_earned_integers.json").read_text())["rows"]}
    one = {v["row"]: v["cpu-party-keygen"]/1e3/nc[v["row"]] for k, v in runs.items() if "projected" in k}      # seconds for a sample of the check
    first = {65: (one[1] + one[2])/2, 87: (one[9] + one[10])/2}      # on one rest, by format
    block = (one[5] - first[65])/11      # a block of eight rests, of which row 5 has eleven
    sample = lambda r, rests, block=block: first[r["fm"]] + (rests > 1)*ceil(rests/8)*block*(3840*59/(2816*48) if r["fm"] == 87 else 1)      # on ML-DSA-87 by coefficients times terms
    hours = lambda r, rests, norms=True: r["n"] and r["n"]*sample(r, rests)/3600/r["pp"]*(ndtr(r["z"]) if norms and rests == 1 and not r["stock"] else 1)      # a grid piece that fails the test of norms takes no sample
    print("rows: key, T of N, check | sqrt V_1; V_W; V_A; V_B | L, L', L'', m; L_0 | filter; share fit; G; k of g | M | K; D | n_c; l_c; hours | mean nu; nu_Z; clipped mass | chi nu^2, Omega_0, admitted | key passes | a; R; log2 Gamma_0/a | bits lost: MLWE; ST with the flip | log2 key terms, eps_1, eps_n, eps_2 | draws | bytes per attempt")
    ex, worst, up, moved = {}, [0, -1e9, -1e9, -1e9, 0, -1e9], lambda x, d: ceil(x*10**d)/10**d, []
    for j in CH:
        r = S[name(j)]; T, N, f = r["T"], r["N"], RE.F[r["fm"]]; eps = RE.smooth(r); e = ex[j] = RE.exact(r, eps=(max(eps[0], -1500), max(eps[1], -60))); fl = tuple(r["filt"]); share = RE.fit_pool(r["fm"], *fl)[1]
        rests = 1000*T//N if j[4] == "listed" else comb(N - 1, T - 1)
        e2 = log2(r["G"]*(N - T + 1)) + 44 + 128 + 4*((f["k"] - 1)*r["m"] - 256*f["k"]); worst = [max(a, b) for a, b in zip(worst, (e["clip"], e["key"], eps[0], eps[1], e["mlwe"] - r["L"], e2))]
        at_M = lambda M: RE.exact(dict(r, lm=log(M)), eps=(max(eps[0], -1500), max(eps[1], -60))); moved.append([max(x["mlwe"] - e["mlwe"], x["st"] - e["st"]) for x in (at_M(up(exp(r["lm"]), 4)), at_M(round(exp(r["lm"]), 3)))])
        print("  %s %s, %d of %d, %s | %.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %s; %.4f; %d; %d of %d | %.4f | %d; %d | %.0e; %d; %s | %.4f; %.4f; %.1e | %d, %.1f, %.3f | %.2f | %d; %d; %.1f | %.2f; %.1f | %.1f, %.0f, %.0f, %.0f | %.1f | %.0f" % (
            j[0], j[1], T, N, j[4], *[r[x]/sqrt(T) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], fl, share, r["G"], *r["pick"], up(exp(r["lm"]), 4), r["K"], r["D"], r["n"], r["lu"], "-" if j[4] == "loose" else "%.1f" % hours(r, rests), r["nu"], e["nuz"], e["clip"], r["chi"], r["om"], r["admit"], r["pp"],
            e["a"], e["R"], e["g0"], e["mlwe"], e["st"], e["key"], *eps, e2, r["draws"], r["b"]), flush=True)
    check("by the formulas each row loses at most %.2f bit more than it aims at; clipped mass under 2^%.1f; key terms under 2^%.1f; eps_1 under 2^%d, eps_n under 2^%d and the part of eps_2 for old inputs under 2^%d" % (up(worst[4], 2), up(log2(worst[0]), 1), up(worst[1], 1), *map(ceil, (worst[2], worst[3], worst[5]))),
          worst[4] < .1 and worst[0] < 2**-16 and worst[1] < -124 and worst[2] < -2900 and worst[3] < -68 and worst[5] < -5100)
    check("at the printed M no row loses more than at the stored one; control seen to fail: M rounded to the nearest thousandth costs up to %.1f bit more" % max(x[1] for x in moved), max(x[0] for x in moved) < 1e-6 and max(x[1] for x in moved) > .1)
    check("on ML-DSA-87 each row keeps SelfTargetMSIS 5 bits or more over ML-DSA-65's level, and on ML-DSA-65 within its 7.7 bits of room", all(RE.ST[S[name(j)]["fm"]] - e["st"] >= (203.8 if S[name(j)]["fm"] == 65 else 208.8) for j, e in ex.items()))
    ad = [RE.admitted(S[name(j)], 300)[0] - S[name(j)]["admit"] for j in CH]; check("on fresh pairs the rows admit from %.3f under to %.3f over their aimed shares" % (-min(ad), max(ad)), min(ad) > -.035)
    far = [RE.exact(r, draw=-68)["mlwe"] - r["L"] for r in S.values() if r["la"] > 44]; check("the %d rows past 2^44 attempts lose at most %.2f bit more than they aim at, with draws within 2^-68 for an attempt" % (len(far), max(far)), max(far) < .1)
    r = S[name(CH[2])]; bad = RE.exact(dict(r, D=1)); check("control seen to fail: with no price on a response (D = 1) the row for 13 of 13 loses %.1f bits" % bad["mlwe"], bad["mlwe"] > 3)
    print("per signature and signer, with spare sessions ready for the repeats: kB sent; received | rounds after the message, attempts, sessions, responses | ms ahead, ms after the message, coordinator's s (estimated at typed rates, with 4 microseconds for a candidate and 10 for its filters)")
    rates = lambda fm, draws, g, fl: [(1.35 if fm == 87 else 1)*x for x in (.7 + .2*draws, .37 + g/RE.fit_pool(fm, *fl)[1]*(.005 if fl[0] else .014), 13.5)]      # ms for an attempt: ahead, after the message, at the coordinator
    for j in CH:
        r = S[name(j)]; ms = [r["attempts"]*x for x in rates(r["fm"], r["draws"], r["pick"][1], r["filt"])]
        print("  %s %s, %d of %d, %s: %s | %.1f, %.1f, %.2f, %.2f | %.0f, %.0f, %.1f" % (*j[:5], both(r), r["rounds"], r["attempts"], r["sessions"], r["rel"], *ms[:2], ms[2]/1e3))
    ran = {1: CH[0], 2: CH[2], 5: CH[6], 9: CH[10], 10: CH[16], 12: CH[18], 13: CH[31], 14: CH[28]}      # rows of the proof's Table 6 that the crate runs
    def gaps(more):
        xs = [(rates(r["fm"], r["draws"], more*r["pick"][1], r["filt"]), v) for v in runs.values() if v.get("row") in ran and "attempts" in v for r in [S[name(ran[v["row"]])]] if (r["T"], r["N"], r["fm"]) == (v["t"], v["n"], v["format"])]
        return [(x[0] + x[1])*v["attempts"]/v["cpu-party-mean"] - 1 for x, v in xs], [x[2]*v["attempts"]/v["cpu-coordinator"] - 1 for x, v in xs], {v["row"] for _, v in xs}
    x = gaps(1); check("on eight rows of the crate for earned responses the rates lie from 10% under to 30% over the mean signer's time for an attempt, and within 20% of the coordinator's; control seen to fail: the rates with no candidates",
          x[2] == set(ran) and -.1 < min(x[0]) and max(x[0]) < .3 and max(map(abs, x[1])) < .2 and min(gaps(0)[0]) < -.1)
    print("a sample of the key check takes %.1f and %.1f microseconds on one rest on ML-DSA-65 and -87, and a block of eight rests adds %.1f on ML-DSA-65" % tuple(1e6*x for x in (*first.values(), block)))
    whole = sorted((v["row"], v["n"], v["cpu-party-mean-keygen"]/3.6e6) for v in runs.values() if v.get("check") == "whole" and "cpu-party-mean-keygen" in v)
    total = lambda norms: sum(n*hours(r, comb(r["N"] - 1, r["T"] - 1), norms) for k, n, _ in whole for r in [S[name(ran[k])]])/sum(n*h for _, n, h in whole) - 1
    check("whole checks on the specification's rows 1, 2, 5, 9 and 10 took the mean party %.2f, %.2f, %.2f, %.2f and %.2f hours, and summed over their parties the count lies within 5%%; control seen to fail: a sample for each draw that fails the test of norms"
          % tuple(h for *_, h in whole), len(whole) == 5 and abs(total(True)) < .05 < abs(total(False)))
    r = S[name(ran[5])]; x = [r["n"]*sample(r, 84, b)/3600/whole[2][2] - 1 for b in (block, 0)]; check("on row 5 the time projected from a part of a run lies within 5% of the whole check, which does not test the split into first rest and blocks; control seen to fail: no time for blocks", abs(x[0]) < .05 < abs(x[1]))
    print("bits lost on MLWE past the count of a row, with order, split and threshold chosen again and draws within 2^-68 for an attempt: 2^44, 2^45, 2^46, 2^48, 2^50, 2^52, 2^56, 2^64 | on ML-DSA-87, log2 of the attempts up to which the row keeps ML-DSA-65's level")
    for j in (CH[0], CH[2], CH[3], CH[5], CH[6], CH[7], CH[8], CH[9], CH[10], CH[12], CH[14], CH[15], CH[16], CH[18], CH[20], CH[21], CH[22], CH[28], CH[29], CH[30]):
        r = S[name(j)]; lost = lambda la: RE.exact(r, la, -68)["mlwe"]; far = "-" if r["fm"] == 65 else "%.1f" % brentq(lambda la: lost(la) - r["P"] + 203.8, 44, 56, xtol=.05)
        print("  %s %s, %d of %d, %s:" % j[:5], ", ".join("%.1f" % x if x < r["P"] else "all" for x in map(lost, (44, 45, 46, 48, 50, 52, 56, 64))), "|", far, flush=True)
    print("the credit, over 200,000 signatures: cap in responses, sessions in stock, filled before each session in no round of its own | share that wait, rounds after the message, mean and most sessions in hand, responses times D over attempts | sessions to open before the first response; share of first signatures that wait")
    for j in (CH[0], CH[2], CH[3], ("rated", "", 13, 13, "sample", 44, 1.1), CH[16], CH[21]):
        r = S[name(j)]; a = (r["K"], r["ask"], r["live"]*exp(-r["T"]*r["lm"]), r["c"], r["D"]); first = lambda s: sum(RE.credit(i, 1, *a, 16, s)[0] for i in range(2000))/2000
        print("  %s %s, %d of %d, D = %d, K = %d:" % (*j[:4], r["D"], r["K"]), "; ".join("%d, %d | %.3f, %.2f, %.1f, %d, %.3f" % (cap, s, *RE.credit(1, 200000, *a, cap, s)) for cap, s in ((4, 3), (8, 3), (16, 3), (10**6, 3))), "| %d; %.2f, %.2f" % (-(-r["D"]//r["K"]), first(3), first(6)))
    x = RE.credit(1, 200000, *a, 16, 3); check("responses times D stay under the attempts (%.3f), and waits add under 0.2 round" % x[4], x[4] <= 1 and x[1] < r["rounds"] + .2)
    x = RE.credit(1, 200000, *a[:4], 2*r["D"], 8, 3); check("control seen to fail: at twice the price the stock of opened sessions grows without bound (%d)" % x[3], x[3] > 1000)
    for T, N, want in ((9, 9, 54.8), (13, 13, 394), (17, 17, 3335), (7, 10, 59.7)):
        x = row("rated", "", T, N, "sample", ratio=1.0, filters=RE.FILTERS[:1])["kB"]; check("control: at ratio 1 and the levers' filter the model returns %.1f kB at %d of %d (%s)" % (x, T, N, want), abs(x/want - 1) < .03)
    j = ("narrower", "two", 17, 17, "sample"); x = row(*j)["kB"]; check("a stored row is found again (%.1f kB)" % x, abs(x/S[name(j)]["kB"] - 1) < .001)
    import capped_level as CV
    print("Rime with accept bits first, resized to 2^44 attempts on ML-DSA-65 (capped_level.py; plain, shaped and centred):", "; ".join("%d of %d: %.0f, %.0f" % (T, T, *[CV.rime(T, 1, T, None, 42, .8, CV.NARROW, 1, 0, u, u, 1)[0] for u in (False, True)]) for T in (9, 11, 13)))
    print("rivals as the notes compute them, and not as they ran, kB sent; received (rounds), for 2^64 signatures on dealt keys and listed sets, with pools and spare commitments ready: Glaze joined on ML-DSA-87: 7 of 10 48; 163 (5.0), 13 of 19 87; 333 (5.2), 17 of 25 151; 466 (5.3), 17 of 17 74; 431 (5.1); narrower key 61; 323, 85; 435, 55; 423 at 13 of 19, 17 of 25, 17 of 17; tossed proof 39; 110, 78; 225, 142; 319, 65; 288; on ML-DSA-65 81; 178, 509; 522, 2,297; 1,385 at 7 of 10, 13 of 19, 17 of 25. Unaided Moulin 3.4 MB; Rime-87 with estimates 140 at 7 of 10; lanes under two counts 182 and 1,128 at 13 and 17 for 2^44 challenges")
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
