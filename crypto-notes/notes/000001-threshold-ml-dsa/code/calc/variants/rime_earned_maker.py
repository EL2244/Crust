"""Makes the rows in integers of specs/rime-earned.md (Tables 4 to 8) from the rows of the search, with the columns admitted and pass of Table 14, and compares them with the rows in _rime_earned_integers.json.

Run: python3 rime_earned_maker.py   (about five minutes)
Inputs: the rows behind Table 6 of proofs/rime-earned.md (_rime_earned_rows.json); widths of pieces, the sharing at 7 of 10 and three scores from the rows of the second and third file; the variances of noises
at 13 of 19 and the prices of the instances as the proof prints them;
the crate's count of offsets (rime-earned/runs/named.txt); and the simulated tails in _rime_earned_tails.txt, of which each run repeats the first 60,000 samples of all keys.
Chosen, and so typed: the score at L = 32, the cap of 85 on L'', the settings that make() tries (chi nu^2, the share to admit, the test of norms in deviations, the chance to fail each level, levels 0.3 deviation apart)
and small margins in admission() and least_lm(). Of these settings the maker takes the one that sends least at the aimed loss.
Pass is read on a model of keys (_rime_earned_tails.py) that extends the simulated tails by a parabola, and rime_earned_whole_checks.py gives it with no such step. Admitted is a sample in floating point,
on pairs that rows with equal filters share. rime_earned_integers.py compares the stored rows with the specification and checks them against the theorems.
"""
import json
import re
import sys
from multiprocessing import Pool

import _rime_earned_tails as TL
from _rime_earned_make import *

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
read = lambda f: json.loads((TL.HERE/f).read_text())
SEARCH, DATA = read("_rime_earned_rows.json"), read("_rime_earned_integers.json"); TABLE, MODEL = ({o["number"]: o for o in DATA[k]} for k in ("rows", "models"))
PLAN = {1: "rated||9|9|sample|44|1.25", 2: "rated||13|13|sample|44|1.25", 5: "rated||7|10|sample", 9: "wider|two|17|17|sample", 10: "narrower|two|17|17|sample", 12: "narrower|two|13|19|none", 13: "narrower|two|13|19|groups 3",
        14: "narrower|two|17|25|groups 5", 17: "narrower|two|17|25|groups 3"}
SECOND = next(o for o in read("_rime_capped_any_integers.json")["rows"] if o["number"] == 9)      # 7 of 10 on the rated widths
SCORE = {**{o["l"]: (o["d0"], o["cap"]) for o in read("_rime_levers_integers.json")["rows"]}, 32: (6, 550)}      # part 1 sets each choice beside the best of a list
NOISE = (55.7, 72.7, 297.3, 241.4, 182.3, 64.8)      # v_1 to v_6 at 13 of 19 (section 6 of the proof)
SHAPE = {1: "row 5", 2: "row 5"}      # the fit of these rows takes the shape of the tail from row 5
FIELDS = ORDER + ["sizes", "counts"]
def sharing(T, N, gam, vs):
    """The least variance of a rest over real weights and over weights in steps of 2^-12 (by moves of one or two weights), and these weights."""
    g = N - T + 1; idx, v, hs = [(k, j) for k, _ in vs for j in range(min(k, T))], dict(vs), range(1, min(T, g) + 1)
    cnt = np.array([comb(T - 1, h - 1)*comb(N - T, g - h) for h in hs], float); B = np.array([[comb(h - 1, j)*comb(g - h, k - 1 - j) if k - 1 - j >= 0 else 0 for k, j in idx] for h in hs], float)
    t, d = np.array([1/h for h in hs]), np.array([v[k]/256*comb(T - 1, j)*comb(N - T, k - 1 - j) for k, j in idx]); w = np.linalg.solve(gam/256*B.T @ (cnt[:, None]*B) + np.diag(d), gam/256*B.T @ (cnt*t))
    f = lambda w: gam/256*cnt @ (t - B @ w)**2 + d @ w**2; u = np.rint(w*2**12); cur, go = f(u/2**12), True
    while go:
        go = False
        for i, s, j, s2 in ((i, s, j, s2) for i in range(len(u)) for s in (1, -1) for j, s2 in [(0, 0)] + [(j, s2) for j in range(len(u)) for s2 in (1, -1, 2, -2, 3, -3)]):
            x = u.copy(); x[i] += s; x[j] += s2
            if f(x/2**12) < cur - 1e-12: u, cur, go = x, f(x/2**12), True
    return f(w), cur, [[k, vv, [int(u[i]) for i, (kk, _) in enumerate(idx) if kk == k]] for k, vv in vs]
def first(num):
    """All integers but those of admission and of the check."""
    r = SEARCH[PLAN[num]]; kind = 1 if r["T"] == r["N"] else 3 if "groups" in PLAN[num] else 2; o = shape(r, ORDER, number=num, kind=kind, h=int(PLAN[num][-1]) if kind == 3 else 0)
    X = (SECOND["p1"], SECOND["p2"]) if r["fm"] == 65 else tuple(ceil(Fr(str(x))**2*2**20) + 4 for x in r["pair"])
    if kind == 1: o["x1"], o["x2"] = X
    if kind == 3: o["p1"], o["p2"] = (round(1000*x) for x in r["pair"]); o["x1"], o["x2"] = (ceil(Fr(str(r["m0"]))*o[p]**2*2**20/10**6) for p in ("p1", "p2"))
    if kind == 2:
        o["p1"], o["p2"] = X
        if num == 5: o["gam"], o["sizes"] = SECOND["gam"], SECOND["sizes"]
        else: vs = [(k + 1, ceil(256*v)) for k, v in enumerate(NOISE)]; o["gam"] = next(x for x in range(2500, 2700) if Fr(256, x) + sum(Fr(256*comb(7, k), v) for k, v in vs) <= 1); o["sizes"] = sharing(13, 19, o["gam"], vs)[2]
        o["x1"], o["x2"] = AB.rest(o)
    if o["nc"]: o["nb1"], o["nb2"] = (ceil(log2(6.5*sqrt(o[x]))) for x in ("x1", "x2"))
    grids(o); o["d0"], o["cap"] = SCORE[o["l"]]; set_s0(o, 65536); return o, r
aim = lambda o: 1.0 if o["format"] == 65 else 2.0
def least_lm(o, pp, pk, eps):
    """The least lm at which the search in floats meets the aim."""
    pool = holders(o)*QA*65536*mpf(pk); lv = levels(o, pool*o["ng"]); a = (np.array(lv[0], float), 0, np.array(lv[1], float)); left = aim(o) + log2(pp) - float(spare(o, eps)) - .004
    P = PRICE(o); orders = [y for y in RE.ORD + [(16384, 16), (16384, 32), (16384, 64)] if left/30 < P/(y[0]*(1 - 1/y[1])) < left]
    f = lambda lm: log(RE.nats(1.0, lm, float(holders(o)*(QA//o["price"])), float(pool)*o["ng"]/o["nk"], a, P, orders, (1, most(o)))[0]/left); x = o["lm"]/2**16
    return ceil(2**16*brentq(f, .8*x, 1.3*x, xtol=2e-5))
def make(num, **how):
    """The row, the share that passes with its error, and the bits lost."""
    o, r = first(num); pk, eps, tried = p_ok(o), smoothing(o), []
    if not o["nc"]:
        for rel, share in ((r["chi"] - d, s) for d in (10, 5, 0) for s in (.98, .99, .995)):
            x = dict(o); admission(x, rel, 0, share, 4000); x["lm"] = least_lm(x, 1, pk, eps); tried.append((o["t"]*x["lm"]/2**16 - log(share), x, (1.0, 0)))
    else:
        K, K2 = (TL.Draws(o, 40000, s, 4.0*pieces(o), **how) for s in (1, 2)); z, e = (4.3, .01) if pieces(o) else (1.4, .03)      # the test of norms in deviations; the chance to fail at each level
        for rel, share in ((r["chi"] - 10, .995), (r["chi"] - 30, .995), (r["chi"] - 30, .999)):
            x = dict(o); admission(x, rel, z, share, 4000); l = l1(o); edge = 1 + z*np.sqrt(512*(l*x["a1"]**2 + (l + 1)*x["a2"]**2))/(256*(l*x["a1"] + (l + 1)*x["a2"]))
            x["lv"], x["dl"] = round(2**24*mean_shift(o)*(edge - .3*K.rel)), round(2**24*mean_shift(o)*edge*.3*K.rel); x["counts"] = K.counts(x, e/TL.rests(o)); pp = K2.passing(x)
            x["lm"] = least_lm(x, pp[0], pk, eps); tried.append((o["t"]*x["lm"]/2**16 - log(share) - .03*log(pp[0]), x, pp))
    _, x, pp = min(tried, key=lambda v: v[0]); low = int(100*pp[0])/100
    while (lost := terms(x, low, pk, eps)[3]) > aim(x): x["lm"] += 4
    return x, pp, float(lost)
def job(num):
    x, pp, lost = make(num, shape=SHAPE.get(num)); s = scores(x, 65536); at = [v[0] for v in scores(x, 65536, [x["cap"]]) if v[1] == x["d0"]][0]
    return x, pp, lost, at - min(s[0][0], at), gap(x, 12)
def long(num): return make(num, run="row %d long" % num)
def draws(num, seed, **how): return TL.Draws(TABLE[num], 40000, seed, 4.0*pieces(TABLE[num]), SHAPE.get(num), **how)
def spread(num): return np.std([draws(num, s, noise=s).passing(TABLE[num])[0] for s in range(100, 120)], ddof=1)
def short(num, n=2**17):
    """The model at n samples, with counts in proportion, levels under 300 left free and the last at 0: keys, those that meet the test of norms, and those that meet the counts too."""
    o = TABLE[num]; c = [x*n//o["nc"] for x in o["counts"]]; x = dict(o, nc=n, counts=[v if v >= 300 else n for v in c[:-1]] + [0]); out = np.zeros(3, int)
    for s in range(20): K = draws(num, 1000*num + s); ok = K.norms(x); out += len(ok), ok.sum(), (K.hits(x, TL.grid(x, len(c)))[ok] <= np.array(x["counts"])).all(1).sum()
    return out
def counted(seed): return [admitted(o, 20000, seed) for o in TABLE.values()]
share = lambda a, n: (a/n, sqrt(a*(n - a)/n**3))
if __name__ == "__main__":
    with Pool(4) as p: made = dict(zip(PLAN, p.map(job, PLAN, 1))); own = dict(zip(SHAPE, p.map(long, SHAPE, 1)))
    CHECKED = [n for n in PLAN if TABLE[n]["nc"]]
    with Pool(4) as p: noise, few, taken = dict(zip(CHECKED, p.map(spread, CHECKED, 1))), p.map(short, (1, 10), 1), dict(zip(TABLE, np.sum(p.map(counted, range(1001, 1041, 2), 1), 0)))
    print("1. row | fields that differ from the tables | L'' of the search | hints over the best score of the list | lm, bits lost")
    for n, v in made.items(): print("  %d | %s | %d | %.2f | %d, %.3f" % (n, "; ".join(compare(v[0], TABLE[n], FIELDS)) or "none", SEARCH[PLAN[n]]["grid"][2], v[3], v[0]["lm"], v[2]))
    check("the maker gives each integer of Tables 4 to 8; control seen to fail: rows 1 and 2 fitted on other runs", not any(compare(v[0], TABLE[n], FIELDS) for n, v in made.items()) and all(compare(own[n][0], TABLE[n], FIELDS) for n in SHAPE))
    check("the stored rates of Combine, M and kB are those of the search", all((round(r["c"], 3), round(np.exp(r["lm"]), 3), round(r["kB"], 1)) == tuple(MODEL[n][k] for k in ("combined", "M", "kB")) for n in PLAN for r in [SEARCH[PLAN[n]]]))
    got, all_ = map(int, re.search(r"all rows: (\d+) of (\d+)", (TL.HERE.parents[1]/"rime-earned/runs/named.txt").read_text()).groups())
    check("the stored share of attempts that get an offset is that of the crate's run, %.4f with an error of %.4f, where some index meets (C4) with chance %.4f to %.4f" % (*share(got, all_), *(f(1 - np.exp(-65536*p_ok(o)) for o in TABLE.values()) for f in (min, max))),
          all(m["named"] == round(got/all_, 4) for m in MODEL.values()))
    vs = [(k, v) for k, v, _ in TABLE[12]["sizes"]]; print("  m_0 on row 12: %.4f at real weights and %.4f in steps of 2^-12" % sharing(13, 19, TABLE[12]["gam"], vs)[:2])
    print("2. row | pairs in its own tails | run that gives the tail; chances at which its parabolas start; levels with a count under nc times these | pass on 40,000 keys of the model, less the error of these draws; this error | deviation over 20 new draws of keys and tails | table")
    total = lambda run: sum(g[2][0] for g in TL.stored()[run]["groups"])
    for n in CHECKED:
        run = SHAPE.get(n, "row %d" % n); x = sorted(TL.curve(g[2], TL.U)[1] for g in TL.stored()[run]["groups"])[::2]; past = [sum(c < v*TABLE[n]["nc"] for c in TABLE[n]["counts"]) for v in x]
        print("  %d | %.2e | %s; %.0e to %.0e; %d to %d of %d | %.3f; %.3f | %.3f | %.2f" % (n, total("row %d" % n), run, *x, *past, len(TABLE[n]["counts"]), *made[n][1], noise[n], MODEL[n]["passing"]))
    check("the column pass is this share, rounded down", all(int(100*made[n][1][0])/100 == MODEL[n]["passing"] for n in CHECKED))
    for n in SHAPE:
        a, b = TABLE[n]["counts"], own[n][0]["counts"]; pp = TL.Draws(TABLE[n], 40000, 2, run="row %d long" % n).passing(TABLE[n])
        print("  row %d on a long run of its own, %.2e pairs: pass at the counts of the table %.3f; %.3f | a fit gives lm %d, at each third level counts of %s times those of the table, and then %s for %s" % (n, total("row %d long" % n), *pp, own[n][0]["lm"], " ".join("%.2f" % (y/x) for x, y in list(zip(a, b))[:20:3]), b[20:], a[20:]))
    bad = {n: draws(n, 2).passing(dict(TABLE[n], lv=TABLE[n]["lv"] - 2*TABLE[n]["dl"]))[0] for n in CHECKED}
    check("control seen to fail: with levels two steps lower the shares fall to " + ", ".join("%.2f" % max(x, 0) for x in bad.values()), all(bad[n] < MODEL[n]["passing"] - .1 for n in CHECKED))
    check("a new run gives the stored numbers of the keys and the tails after 20,000 samples", all(TL.repeats(run, made[x[0]][0]) for run, x in TL.RUNS.items()))
    check("control seen to fail: a run on row 10 with bB higher by 1%", not TL.repeats("row 10", dict(TABLE[10], bb=TABLE[10]["bb"]*101//100)))
    print("  at 2^17 samples, with counts in proportion, levels under 300 free and the last at 0: keys of the model | share that meets the test of norms; error | share of these that meets the counts; error")
    for n, (a, b, c) in zip((1, 10), few): print("  %d: %d | %.4f; %.4f | %.4f; %.4f" % (n, a, *share(b, a), *share(c, b)))
    print("3. row | admitted of 400,000 pairs | share; error | stored | on the 12 pairs of 2,000 others that lie nearest the bound: largest distance to Admit in integers, in nats; equal verdicts")
    for n, v in made.items(): print("  %d | %d | %.5f; %.5f | %.4f | %.4f; %d" % (n, taken[n], *share(taken[n], 400000), MODEL[n]["admitted"], *v[4]))
    check("the stored share is this one, and the product in floats lies within 0.002 of Admit's", all(round(taken[n]/400000, 4) == MODEL[n]["admitted"] and v[4][0] < .002 for n, v in made.items()))
    x = admitted(dict(TABLE[14], fe=TABLE[14]["fe"] - 8), 3000, 77)/3000; check("control seen to fail: with fe lower by 8, row 14 admits %.2f" % x, x < .95)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
