"""What tests in turn on kept pieces send, beside Rime and Rime under two counts (proofs/kept-pieces.md).

Run: python3 kept_pieces_costs.py [--all]
The rows on the model of _rime_levers.py are stored in _kept_pieces_rows.json (--all computes them again, in about half an hour of one core), and a sample is computed again.
A cap is the number of signatures, and A is a proof for 2^44 attempts, where lanes and trees count challenges.
"""
import importlib
import json
import sys
from functools import lru_cache
from math import comb, exp, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, rel_entr
from scipy.stats import gamma

import _kept_pieces as KP
import _rime_levers as RL

HERE = Path(__file__).resolve().parent; STORE, checks, LN2 = HERE/"_kept_pieces_rows.json", [], log(2); sys.path.insert(0, str(HERE.parent/"rime"))
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
TWO, STEP, SCHED, LEVELS, PASSING = RL.TWO, RL.step, RL.schedule, RL.levels, RL.passing
RL.step = lambda T, n0, hi, lo, top, eta, count, paid: STEP(T, n0, hi, lo, top, eta, count, paid) if count else (0, 1, n0, 0)
ONE, F, MARGIN, KEEP = [(h, h, 0, 0, 0) for h in range(20000, 38001, 500)], 50/48, 1.12, .92
top_level = lambda mean, sd: mean + F*MARGIN*sd*sqrt(128/.976)
@lru_cache(None)
def sure(mean, sd, n, chi, om, lqa=54, admit=.987, lu=0):
    """The levels of _rime_capped.py, ended at a sure bound on the squared shift."""
    x = mean*(1 + sd*np.arange(-.6, 6.3, .4)); a = 4/(4*sd)**2; x = np.concatenate([x, np.linspace(x[-1], top_level(mean, sd), 9)[1:]]); p = admit*gamma.sf(a + sqrt(a)*(x[:-1]/mean - 1)/sd, a)
    if not n: return x, p, p
    c = np.ceil(n*p + 2*np.sqrt(n*p) - .05); r = np.minimum(c/n, 1 - 1e-12); lo, hi, far = np.maximum(r, 1e-70), np.ones_like(p), LN2 + om - chi*x[:-1]
    for _ in range(32):
        m = np.sqrt(lo*hi); big = n*(rel_entr(r, m) + rel_entr(1 - r, 1 - m)) + np.maximum(0, np.log(m) - far) > (130 + lu)*LN2; lo, hi = np.where(big, lo, m), np.where(big, m, hi)
    return x, c, hi
def row(T, N, lq, form, lim, rung=3, J=0):
    """form: two (two stages, all levers), one (one stage), tree2, tree3, host or turn (lanes), choose (a private choice among J candidates, two stages). N > T or lq = 64 takes the true tail of shifts."""
    RL.shapes.cache_clear(); stock, two = rung == 2, form in ("two", "choose"); filt, info = .972 if stock else .969, {}
    k = dict(fix=1, allow=(5, 6), wide=256, lim=lim, pick=form in ("two", "one"), losses=(1.5,), top=3, **(dict(stock=True, L=.7, filt=filt) if stock else {}))
    if N > T:
        from capped_joint import rest
        k.update(m=rest(T, N, T), div=N - T + 1, resp=3200)
    if N > T or lq == 64: k["n"] = 0
    RL.TWO, RL.schedule, RL.levels, RL.passing = (TWO, SCHED, LEVELS, PASSING) if two else (ONE, SCHED, sure, lambda *a: KEEP*PASSING(*a)); RL.FIX[1] = (.2*log(J or 1)/log(10), 0, 10.4)
    def sched(p, c, most, att, resp, fixed, lim, turn):
        g = (p/filt)**(1/T)
        if form == "choose": r = SCHED(p*g**(1.1/sqrt(J) - 1), c, most, att, resp, fixed, lim, turn) + ({},)
        elif form[:4] == "tree": r = KP.tree_price(T, int(form[4:]), g, filt, c, att, resp, fixed, lim, most)
        else: r = KP.lane_price(T, [G for G in range(3, 11) if G <= min(T, lim/5)], -log(g), filt, c, att, resp, fixed, lim, form == "host")
        if r is None: return (1e12, 0, 1/p/c, 1/c, 1, 1, 1)
        info[round(r[0])] = r[7]; return r[:7]
    if not two: k.update(pool=5.0 if form in ("host", "turn") else 1.0, zeta=1.5*2**-8 if form in ("host", "turn") else 2**-8)
    if J: k["C"] = J
    if form not in ("two", "one"): RL.schedule = sched
    r = RL.price(T, lq or 44, attempts=not lq, **k)
    out = {x: float("%.4g" % r[x]) for x in ("kB", "rounds", "attempts", "mean", "down", "sa", "sr", "s1", "lnM", "nu", "c", "xz", "Q", "Qa", "L", "n", "a")}; out.update(att=round(r["b"]), prior=[round(v, 3) for v in r["prior"]], ups=[round(v, 3) for v in r["ups"]])
    out.update({"g" + x if x == "a" else x: (v if isinstance(v, (tuple, int)) else float("%.4g" % v)) for x, v in info.get(round(r["kB"]*1e3), {}).items()})
    if "x" in out: out["eps"] = [round(v, 1) for v in RL.smooth(T/min(out["x"]), r)]
    return out
JOBS = ([(T, T, c, f, R) for T in (17, 13, 9) for c in (20, 24, 30, 0) for f, R in (("two", 8.05), ("two", 30), ("one", 8.05), ("tree2", 8.05), ("tree3", 16), ("host", 30), ("host", 60), ("host", 120), ("turn", 60))]
        + [(17, 17, 33, f, R) for f, R in (("two", 8.05), ("two", 30), ("host", 30), ("host", 60), ("host", 120), ("turn", 60), ("turn", 120))]
        + [(T, T, c, f, R, 2) for T in (17, 13) for c in (24, 30) for f, R in (("two", 8.05), ("two", 30), ("one", 8.05), ("host", 30), ("host", 60), ("host", 120))]
        + [(T, T, 64, f, R) for T in (17, 13, 9) for f, R in (("two", 8.05), ("one", 8.05), ("host", 60), ("host", 120))]
        + [(T, N, c, f, R) for T, N in ((17, 25), (7, 10)) for c in (24, 0) for f, R in (("two", 8.05), ("host", 60), ("host", 120))] + [(5, 5, c, f, R) for c in (24, 0) for f, R in (("two", 8.05), ("host", 30))]
        + [(T, T, c, "choose", 8.05, 3, J) for T in (17, 13) for c in (24, 30) for J in (4, 16)])
RIVALS = [(e, T, N, c) for e in ("long", "ot") for T, N, c in ((17, 17, 33), (17, 25, 24))]
def rival(j):
    from _rime_capped_rivals import covered, glaze
    return "rival|" + name(j), dict(kB=min(covered(glaze(*j[1:], eng=j[0], **k)) for k in ([dict(centred=2)] + [dict(staged=1)]*(j[0] == "ot" and j[1] == j[2]))))
name = lambda j: "|".join(map(str, j))
def one(j): return name(j), row(*j)
rate = lambda nu, lam: exp(-lam)*ndtr((lam - nu*nu/2)/nu) + ndtr(-(lam + nu*nu/2)/nu)      # the mean of min(1, e^theta) at the level lam
def first_rows():
    """The host first on Rime's rows: the least of bytes sent plus a quarter of bytes received, in the rounds of the plain form. Stock rows keep M, so K b stays within the row's K."""
    rime = importlib.import_module("_table").row; own = {tuple(r["line"][:2]): (*r["line"][2:4], r["c"]) for r in json.loads((HERE.parent/"rime/_rows_shaped.json").read_text()) if r["set"] == 65}
    for tag, T, N, shaped in (("STOCK_65", 2, 3, 0), ("STOCK_65", 3, 3, 0), ("STOCK_65", 3, 5, 0), ("STOCK_65", 4, 5, 0), ("STOCK_65", 5, 5, 0), ("STOCK_65", 3, 5, 2.113), ("STOCK_65", 5, 5, 1.902),
                              ("STOCK_87", 3, 5, 0), ("STOCK_87", 5, 5, 0), ("ESTIMATES_65", 3, 5, 0), ("ESTIMATES_65", 5, 7, 0), ("ESTIMATES_65", 7, 10, 0)):
        r = rime(tag, T, N); M, top, K0, c = (shaped, *own[T, N]) if shaped else (r.M, r.K, r.session("flags")[0], r.c); z = dict(cell=2560, resp=5152, ct=64) if tag[-2:] == "87" else {}; pl = KP.plain(T, M, c, K0, **z); best = None
        raised = lambda leaves: M**(1 + max(0, log(leaves/top))/56)
        for b in range(2, 9):
            for ask in (1, 2, 3, 4):
                for K in range(max(ask, T + 1), K0 + 1):
                    if K*b > top and tag[0] == "S": break
                    Mx = raised(K*b); x = KP.host_first(T, Mx, c, b, K, ask, (log(M)/7.5)**2/2 + 2**-15, **z)
                    if x[2] <= pl[3] + .02 and (best is None or x[0] + x[1]/4 < best[0]): best = (x[0] + x[1]/4, b, ask, K, Mx) + x
        two = min((x + (log2((M2 - 1)/(M2 - 2)), log2(M/(M - 1))) for K in range(T + 1, K0 + 1) for M2 in [raised(2*K)] if M2 > 2 and (2*K <= top or tag[0] == "E") for x in [KP.two_leaves(T, M2, c, K, **z)] if x[2] <= pl[3] + .02), default=None)
        yield tag, T, N, bool(shaped), K0, top, pl, best, two
def three(T, N, K, b):
    """Lambda of Rime's row at K b attempts, Q_a Gamma_3 and nu_max."""
    C = importlib.import_module("constants")
    from mpmath import mpf
    x = next(y for y in (list(map(int, l.split())) for l in next(iter(C.ROWS.values())).split("\n")[1:-1]) if y[:2] == [T, N]); r = C.row(T, N, K*b, *x[3:], 1); t2 = mpf(2)**-15 + r["numax"]**2/2; M = r["M"]; M2 = M*C.exp(-t2)
    e, e1 = (3*mpf(2)**-110 + C.ES*C.costs(r["numax"], C.log(m), r["zeta"])[0] for m in (M, M2)); e2 = (C.exp(t2)*e1 + e)/(C.exp(t2) - 1)
    return float(r["Lam"]), float(C.QS*K*b*C.A**2/2*(e*e/M + (C.exp(t2) - 1)/M*e2*e2 + e1*e1/(M2*(M2 - 1)))*C.exp(C.A*max(e, e2, e1/(M2 - 1)))), float(r["numax"])
def zero(T, N, Qa, nu, lam, lanes, soft=None):
    """log2 of the bound of Theorem 1 (released win) with all advantages at zero, for Q_h = 2^128, Q_run = Q_g = 2^24, Q_off = 2^92, Q_c = 2^68 and proofs at lam bits.
    soft is the chance that the first rule for soft acts on a test. Lanes take 40 levels of the key check, a pass rate of 0.7 and 1.5 bits lost."""
    h, g, (ab, cd) = 2.0**128, 2.0**24, {192: (190, 230), 228: (226, 254)}[lam]; soft = soft or 2.001*exp(-4.5/nu**2)
    once = 2.0**-201 + 3*2.0**-257 + (g*g + N*h + (N + .01)*h*g)*2.0**-256 + h*2.0**-ab + 2*h*h*2.0**-384; one = h*(2.0**-cd + 2.0**-255)
    if lanes: inner = (2.0**-200 + one + h*2.0**(68 - 382) + T*Qa*h*2.0**-511 + 1.01*(41*2.0**-130 + Qa*soft + 2**1.5*(1.01*Qa*2.0**-300)**(1 - 1/384))**(1 - 2**-14))/.7
    else: inner = 2.0**-218 + one + h*2.0**(68 - 384) + 2*h*2.0**(64 - 512) + 1.01*(Qa*(soft + 8*T*2.0**-384) + 1.5*(1.01*(Qa*2.0**-415 + 2.0**-219))**(1 - 1/4080))**(1 - 2**-14)
    return log2(once + g*(h*2.0**-256 + N*N*2.0**-512 + inner))
def spectrum(r, T, count=2000):
    """The share of keys whose sure bound lies under the top level of the row, and the share of challenges with a constant term +1 that pass the filter."""
    rng = np.random.default_rng(1); w = np.r_[[(r["prior"][0]*(1 - r["ups"][0])/r["s1"])**2]*5, (r["prior"][1]*(1 - r["ups"][1])/r["sr"])**2, [(r["prior"][1]*(1 - r["ups"][1])/r["sa"])**2]*5]
    tw = np.exp(1j*np.pi*np.arange(256)/256); p = (abs(np.fft.fft(rng.standard_normal((count, 11, 256))*tw))**2*w[:, None]).sum(1); m = 256*w.sum(); top = (p.mean(1) + F*p.std(1))/m
    c = np.zeros((count, 256)); np.put_along_axis(c, 1 + np.argsort(rng.random((count, 255)), axis=1)[:, :48], rng.choice([-1., 1.], (count, 48)), axis=1); s = abs(np.fft.fft(c*tw))**2
    return (top <= r["xz"]).mean(), (top <= r["xz"] - .15).mean(), (((s - 48)**2).mean(1) <= 2500).mean()
if __name__ == "__main__":
    if "--all" in sys.argv:
        old = json.loads(STORE.read_text()) if "--new" in sys.argv else {}
        with Pool(2) as p: S = dict(old, **dict(p.map(one, [j for j in JOBS if name(j) not in old], 1)), **dict(p.map(rival, RIVALS, 1)))
        STORE.write_text("{\n" + ",\n".join(json.dumps(k) + ":" + json.dumps(S[k], separators=(",", ":")) for k in S) + "\n}\n"); sys.exit(0)
    S = json.loads(STORE.read_text()); at = lambda *j: S[name(j)]; kb = lambda x: "%.3g" % x if x < 999.5 else "%.0f" % x
    x = KP.argument(192, 240*8380417*2**13 + 1, [1088, 7, 128, 386, 59, 32, 32, 32, 258, 258], 671, 9, True, 16, 4, 13)[0]/1e3; check("control: the count returns %.1f kB for Glaze's statement (49.8)" % x, abs(x - 49.8) < .05)
    print("proof, kB by slots (row, layers, log2 leaves, opened, points, combinations, tests):", "; ".join("%d: %.1f %s" % (n, KP.best(n)[0]/1e3, KP.best(n)[1]) for n in KP.SLOTS)); print("an opened rule leaf: %d B" % KP.LEAF)
    add = lambda e: log2(sum(2.0**v for v in e)); lo, hi = [KP.best(n) for n in KP.SLOTS], [KP.best(n, 228, digest=48) for n in KP.SLOTS]; x = [max(add(f(p[2])) for p in y) for y in (lo, hi) for f in (lambda e: e[:4], lambda e: (e[4], -256, -256))]
    check("errors of Lemma 2 for a hash call, the worst over the slots: 2^%.1f in (a), (b) and 2^%.1f in (c), (d) at 192 bits (2^-190, 2^-230), 2^%.1f and 2^%.2f at 228 bits (2^-226, 2^-254); the counts for 192 bits miss the second pair (seen to fail)" % tuple(x), x[0] <= -190 and x[1] <= -230 and x[2] <= -226 < x[0] and x[3] <= -254 < x[1])
    print("a proof at 228 bits with digests of 48 bytes, over one at 192 bits, and its counts:", "; ".join("%d: %.2f %s" % (n, b[0]/a[0], b[1]) for n, a, b in zip(KP.SLOTS, lo, hi)))
    print("\nthe host first: suite, T of N | plain K, kB sent, received, received with sent challenges, rounds | b, n_w, K, M, kB sent, received, rounds; K b, K of the row; Lambda, Q_a Gamma_3 | two leaves with no proof: kB sent, received, rounds, K; bits of the flip, and in the plain form"); got = list(first_rows()); ok = True; Z1, Z2 = [], []
    for tag, T, N, sh, K0, top, pl, b, two in got:
        lam = three(T, N, b[3], b[1]) if tag == "STOCK_65" and not sh else None; ok &= not lam or sum(lam[:2]) <= 1635
        if lam: Z1.append((T, N, 2.0**64*b[3]*b[1], lam[2]))
        print("  %s%s, %d of %d | %d, %.1f, %.1f, %.1f, %.2f | %d, %d, %d, %.3f, %.1f, %.1f, %.2f; %d, %d%s" % (tag, " shaped"*sh, T, N, K0, pl[0]/1e3, pl[1]/1e3, pl[2]/1e3, pl[3], *b[1:5], b[5]/1e3, b[6]/1e3, b[7], b[9], top, "; %.0f, %.1f" % lam[:2] if lam else "") + (" | %.1f, %.1f, %.2f, %d; %.1f, %.1f" % (two[0]/1e3, two[1]/1e3, *two[2:]) if two else ""))
    x = [g[6][0]/1e3 for g in got if (g[0], g[1], g[2], g[3]) in (("STOCK_65", 3, 5, False), ("STOCK_65", 5, 5, False), ("ESTIMATES_65", 7, 10, False))]
    check("control: the plain form returns %.1f, %.1f and %.1f kB (71.2, 207.5 and 1475.3 in rime/bytes.out)" % tuple(x), all(abs(u - v) < .1 for u, v in zip(x, (71.2, 207.5, 1475.3))))
    check("the stock rows keep Lambda within 1,635; at twice the leaves they do not (seen to fail)", ok and sum(three(3, 5, 28, 5)[:2]) > 1635)
    x = at(17, 17, 0, "two", 8.05)["kB"], at(13, 13, 24, "two", 8.05)["kB"], at(17, 17, 24, "two", 8.05, 2)["kB"]; check("control: with two stages the model returns %.0f, %.0f and %.0f kB (3,335, 110 and 3,272)" % x, all(abs(u/v - 1) < .01 for u, v in zip(x, (3335, 110, 3272))))
    some = ((13, 13, 24, "host", 60), (17, 17, 33, "turn", 60), (9, 9, 30, "tree2", 8.05))
    with Pool(2) as p: y = p.map(one, list(some) + [(13, 13, 26, "host", 60)])
    check("a sample of three stored rows is computed again; at a cap four times higher it is missed (seen to fail)", all(abs(v["kB"]/S[k]["kB"] - 1) < .002 for k, v in y[:3]) and y[3][1]["kB"] > 1.05*at(*some[0])["kB"])
    cols = (("two", 8.05), ("two", 30), ("one", 8.05), ("tree2", 8.05), ("tree3", 16), ("host", 30), ("host", 60), ("host", 120), ("turn", 60), ("turn", 120))
    print("\nunder counts, kB sent (received): T of N, cap, rung |", " | ".join("%s, %.0f rounds" % c for c in cols))
    for key in dict.fromkeys(j[:3] + j[5:6] for j in JOBS if j[3] != "choose"):
        print("  %d of %d, %s, %d | %s" % (*key[:2], "2^%d" % key[2] if key[2] else "A", key[3] if len(key) > 3 else 3, " | ".join("%s (%s)" % (kb(v["kB"]), kb(v["down"])) if v else "-" for c in cols for v in [S.get(name(key[:3] + c + key[3:]))])))
    print("a private choice among J candidates on two stages:", "; ".join("%d of %d, 2^%d, J = %d: %s" % (*j[:3], j[6], kb(at(*j)["kB"])) for j in JOBS if j[3] == "choose"))
    from _rime_capped_rivals import moulin
    print("rivals, centred (Glaze on modules with long pools, on transfers):", "; ".join("%s %d of %d, 2^%d: %s" % (*j, kb(S["rival|" + name(j)]["kB"])) for j in RIVALS), "| block sessions, 17 of 17 at 2^24, 2^30, 2^33 and 17 of 25 at 2^24:", ", ".join(kb(moulin("block sessions, centred", 17, c, d)) for c, d in ((24, 1), (30, 1), (33, 1), (24, 9))))
    print("proofs as a share of the bytes that lanes with a host send at 13 and 17 signers: %.3f to %.2f" % (lambda v: (min(v), max(v)))([at(*j)["proofs"]/at(*j)["kB"] for j in JOBS if j[3] == "host" and j[0] == j[1] > 9 and j[2] != 64]))
    print("signatures under 2^44 challenges, log2:", ", ".join("%d %s %.1f" % (T, f, 44 - log2(at(T, T, 0, f, R)["attempts"])) for T in (9, 13, 17) for f, R in (("two", 8.05), ("host", 60))))
    print("\nrows of lanes: T, cap, form, rounds | sqrt V_1, V_0, V_A (summed) | ln M, nu at an equal share; x_max | groups | shares of the variance | lanes | slots | challenges, pieces | proofs sent, the first's proof | log2 eps_1, eps_n | log2 t_1; Q_a Gamma_lev / a | simulated rounds, pieces")
    good = lev = True
    for j in [j for j in JOBS if j[3] in ("host", "turn") and j[0] == j[1] and j[2] != 64 and j[0] > 5]:
        r = at(*j); xm = min(r["x"]); nu = r["nu"]*sqrt(r["xz"]/xm*(1 + 2**-8/(1 - 2**-8))); lm = r["lnM"]/sqrt(xm); t1 = brentq(lambda t: rate(nu, lm - t) - exp(-lm), -1e-12, .5, xtol=1e-18) if r["nu"] else 0
        s3 = 2**-15 + 305*2**-26; t2 = brentq(lambda t: rate(nu, lm - t) - exp(s3 - lm), 0, .5, xtol=1e-18); el = 2*(2.0**r["eps"][1]*(exp(t2 - lm) - exp(s3 - lm)) + 2**-57)
        gl = 5*r["Qa"]*r["a"]*el**2*2**16; lev &= t1 <= 2**-15 - 305*2**-26 and gl < .01 and exp(lm) <= 3 and r["a"]*el <= 2**-20
        Z2.append((j[0], j[0], 5*r["Qa"], r["nu"]*sqrt(r["xz"]/xm)))
        if j[2] in (24, 33, 0) and j[4] == 60:
            sim = KP.simulate(j[0], r["ga"], r["x"], r["lnM"], .97, r["c"], r["lanes"], int(KP.SPAN*r["room"] + len(r["ga"])), j[3] == "host", 400); good &= .75 < sim[0]/r["rounds"] < 1.06 and .75 < sim[1]/r["pieces"] < 1.06 and (r["lanes"] < 8 or sim[1] > .88*r["pieces"])
            print("  %d, %s%s, %s, %d | %d, %d, %d | %.3f, %.4f; %.2f | %s | %s | %d | %s | %.0f, %.0f | %.0f, %.0f | %.0f, %.0f | %.1f; %.0e | %.0f, %.0f" % (j[0], "2^%d" % j[2] if j[2] else "A", ", stock"*(len(j) > 5), j[3], j[4], r["s1"], r["sr"], r["sa"], r["lnM"], r["nu"], r["xz"],
                  *(" ".join(map(str, r[k])) for k in ("ga", "x")), r["lanes"], " ".join(map(str, r["slots"])), r["attempts"], r["pieces"], r["proofs"], r["first"], *r["eps"], log2(max(t1, 1e-30)), gl, *sim))
    check("simulated lanes take 0.75 to 1.06 of the rounds and pieces of the formula, and over 0.88 of the pieces from eight lanes on", good)
    r = at(13, 13, 24, "host", 60); a = [KP.simulate(13, r["ga"], r["x"], r["lnM"], .97, r["c"], r["lanes"], 200, True, 300, keep=k)[1] for k in (True, False)]; check("control: with no piece kept the same lanes send %.1f times the pieces (seen to fail)" % (a[1]/a[0]), a[1] > 2*a[0])
    check("at each row t_1 fits under s - rho at the sure bound, M <= 3 and levelled outcomes cost under 0.01 nat", lev)
    x = [max(zero(*z, lam, k, soft) for z in Z) for lam, soft in ((192, None), (228, None), (228, 2.0**-160)) for k, Z in enumerate((Z1, Z2))]
    check("the bounds at zero advantage, the worst stock row with the host first and the worst row of lanes (nu_max up to %.3f and %.3f): 2^%.2f and 2^%.2f at 192 bits, 2^%.1f and 2^%.1f at 228 bits; with 2^-160 for a soft test 2^%.1f and 2^%.1f (seen to fail)" % (max(z[3] for z in Z1), max(z[3] for z in Z2), *x), max(x[:2]) < -61.9 and max(x[2:4]) < -97 < min(x[4:]))
    print("at nu_max = 0.2 and 228 bits the bound for 17 signers in lanes is", ", ".join("2^%.1f at Q_a = 2^%d" % (zero(17, 17, 2.0**k, .2, 228, 1), k) for k in (30, 38, 40, 48)))
    x = spectrum(at(17, 17, 33, "host", 60), 17); check("the sure bound passes %.2f of keys (0.76 priced), %.2f at a level lower by 0.15 (seen to fail); the filter passes %.2f of challenges" % x, x[0] > .76 > x[1] and x[2] > .5)
    src = (HERE/"reject_talk.py").read_text(); B = {}; exec(src[:src.index('print("Theorem 1")')], B); x = exp(B["bound"](16, 17)), exp(B["bound"](16, 16)), B["best_both"](16, 16), B["best_both"](17)
    check("with no proofs, 16 signers open %.0f pieces on equal pieces, %.0f on any split and %.0f with both widths free (whole attempts %.0f): %.2f MB; at the reference widths the mean over 17 signers falls by %.1f or %.1f" % (*x, x[2]*750*16/17/1e6, *(exp(B["bound"](17, 17))*17/16/v for v in x[:2])), x[0] > 31500 and x[1] > 22900 and x[2] > 2800 and abs(x[3] - 5309) < 1)
    coin = lambda T, M: 1 - min((T + a)/T/(1 + (1 - M**-a)*min(1, M - 1)) for a in range(1, T)); print("a late coin saves, at T = 17 and M = 1.5, 2: %.2f, %.2f; at T = 5 and M = 2.02: %.2f" % (coin(17, 1.5), coin(17, 2), coin(5, 2.02)))
    pad = lambda T, c: exp(.24*T*at(T, T, c, "one", 8.05)["lnM"])      # the factor 1.24 is that of Glaze's pad on B (proofs/glaze-variants.md), an estimate
    print("a pad that raises the exponent by the factor 1.24 costs, on one stage at 13 and 17 signers:", "; ".join("%.1f and %.1f at 2^%d" % (pad(13, c), pad(17, c), c) for c in (20, 24, 30)))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
