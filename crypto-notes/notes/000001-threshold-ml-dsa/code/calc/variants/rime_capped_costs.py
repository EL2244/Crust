"""What Rime for one signer set sends under two counts, where the gain comes from, and what its rivals send at the same cap.

Run: python3 rime_capped_costs.py [--all PART]
The rows of the theorem in proofs/rime-capped.md are computed each time, by its formula for Lambda. The wide tables take about twenty minutes, so they
are stored in _rime_capped_rows.json (--all rows, walk or rivals computes one part again), and a sample is computed again. A cap is the number of signatures.
Rounds count from the message on, with spare sessions ready for the repeats, or for Glaze spare blocks.
Rows on rung 3 choose widths by a rule: a broken line through pairs at 204.6 gates, 3.15% wider for each bit lost beyond 0.6. The estimator prices the printed rows in security/margins.md.
The rate at which hints fit comes from a model of the two stages, which is checked against rates that rime_capped_rates.py measures.
"""
import importlib
import json
import re
import sys
from math import comb, exp, lgamma, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr, logsumexp

import _rime_capped as RC
from _rime_capped import LN2, hints, parts, price

STORE, checks, CAPS = Path(__file__).resolve().parent/"_rime_capped_rows.json", [], tuple(range(18, 41)) + (42, 44, 46, 48, 50, 0)      # 0 stands for 2^44 attempts
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
STOCK = dict(stock=True, L=.7, filt=.972)
FORMS = {"rung 3": {}, "rung 3, five rounds": dict(lim=5.05, turns=(0, 1)), "rung 3, asked together": dict(turns=(0,)), "rung 3, 106 places on a coset": dict(coset=106), "rung 3, 172 places on a coset": dict(coset=172),
         "rung 3, coset, fixed place and pick": dict(coset=172, more=1, pool=5.33), "rung 3, centred row": dict(centred=True, pool=1, filt=.987),
         "rung 2": STOCK, "rung 2, two bits lost": dict(STOCK, L=2.0), "rung 2, 172 places on a coset": dict(STOCK, coset=172)}
row = lambda f, T, lq, **k: price(T, lq or 44, attempts=not lq, **FORMS[f], **k)
short = lambda r: r and [float("%.4g" % r[k]) for k in ("kB", "attempts", "rounds", "down", "sa", "sb", "nb", "s1")]
wanted = lambda f, T, lq: lq <= {7: 50, 9: 50, 11: 50, 13: 44, 17: 40}[T] if f == "rung 3" else (lq >= 20 or not lq) and lq <= {7: 50, 9: 44, 11: 40, 13: 32, 17: 24}[T] if f == "rung 2" else T in (9, 13, 17) and lq in ((19, 20, 22, 24, 30, 0) if "coset" in f and "3" in f else (20, 24, 30))
def rows(part=None): return {"%s|%d" % (f, T): [short(row(f, T, lq)) if wanted(f, T, lq) else None for lq in CAPS] for f in FORMS for T in (7, 9, 11, 13, 17) if wanted(f, T, 24) and (part is None or part(f, T))}
# ---- from Rime under a cap to the form under two counts, one lever at a time, and on to the plain cut ----
def cut(T, nu, Q, L): return exp(T*brentq(lambda l: log(Q*parts(nu, l, 1e9, 0)[0]/(L*LN2)), nu, 12*nu))
def hellinger(T, b, Q):
    tail = lambda x: RC.ndtr(-x); k = brentq(lambda k: log(Q*(tail(k) - 2*exp(b*k/2 + b*b/8)*tail(k + b/2) + exp(b*k + b*b/2)*tail(k + b))), 0, 6)
    return ((1 - tail(k))/exp(k*b + b*b/2) + tail(k + b))**-T
def walk():
    import capped_local as CL
    from capped_joint import rest
    out, old = {}, [(CL.a1_of(x), x) for x in (1.3, 1.42, 1.55, 1.7, 1.9, 2.1, 2.3, 2.58, 3)]
    hard = [(exp(np.interp(log(x), np.log([1, 1.41, 2, 2.58]), np.log([11.2, 6.3, 3.7, 2.57]))), x) for x in np.arange(1.2, 2.4, .02)]
    for T, lq in ((9, 24), (13, 24), (17, 20), (17, 24)):
        w = [[name, r["mean"], r["kB"]] for name, m in (("Rime under a cap, two bits lost", "cap"), ("responses counted, each at the longest shift", "resp")) for r in [CL.rime(T, 1, T, lq, mode=m, f=T - 1, div=1, lone=True, hmin=1, helpers=0)["r8"]]]
        o = dict(flips=CL.curve, bits=(10, 11), zeta="Rime", pool=8.0, level=False, L=2.0, pairs=old, partial=False, resp=3680, filt=.99, turns=(0,), staged=False, omega=None)
        for name, ch in (("two counts, a threshold and a sampled check", {}), ("a reserve of 2^-8 for smoothing", dict(zeta=2**-8)), ("Gaussian rounding", dict(bits=None)),
                         ("one challenge, still one stage", dict(flips=None, pool=1.0, lnj=log(4096))), ("two stages", dict(staged=True)), ("2^16 offsets under a bound", dict(lnj=log(65536), pool=4.0, filt=.969, omega=True)),
                         ("clear responses, asked in turn", dict(resp=3040, turns=(1,))), ("level with a stock key", dict(level=True, L=None, pairs=None)), ("partial test", dict(partial=True, filt=.969))):
            o.update(ch); r = price(T, lq, **o); w.append([name, r["mean"], r["kB"]])
            if name.startswith("level"): v = r
        b = lambda s1, s2: min(sqrt(49*T*(1280*x*x/s1**2 + 1536*y*y/s2**2)) for x, y in hard)
        w += [[name, x, 0] for name, x in (("down from the level form: no refusal by the format", v["mean"]*v["c"]*v["keep"]*.969), ("one length of shift, one response per signature", cut(T, v["nu"], 2.0**lq, v["L"])),
              ("the shortest hard key, two bits lost", cut(T, b(v["s1"], v["eff"]), 2.0**lq, 2)), ("the same at the reference widths", cut(T, .020277*sqrt(T), 2.0**lq, 2)), ("the plain cut, at the Hellinger error 1/Q", hellinger(T, .020277*sqrt(T), 2.0**lq)))]
        out["walk|%d|%d" % (T, lq)] = [[n, float("%.4g" % x), float("%.4g" % y)] for n, x, y in w]
    for T, N in ((7, 10), (13, 19), (17, 25)):      # on estimates: the rest's variance, masks, N - T + 1 counts, all shares under one check (past 7 of 10 at the true tail, which no check reaches)
        for f, k in (("", {}), (", coset", dict(coset=172))): out["any|%d of %d%s" % (T, N, f)] = [short(price(T, lq, m=rest(T, N, T), div=N - T + 1, shares=N*comb(N - 1, T - 1), resp=3680, n=10**7 if N == 10 else 0, omega=None, **k)) for lq in (16, 18, 20, 22, 24, 30)]
    return out
GZ = {"Glaze": {}, "Glaze, five rounds": dict(lim=5.3), "Glaze, centred": dict(centred=1), "Glaze, shared proofs": dict(proof="shared"), "Glaze, shared proofs, centred": dict(proof="shared", centred=1),
      "Glaze on modules": dict(eng="module"), "Glaze on modules, long pools": dict(eng="long"), "Glaze on transfers": dict(eng="ot"), "Glaze on transfers, centred": dict(eng="ot", centred=1),
      "Glaze, stock": dict(stock=1), "Glaze on transfers, stock": dict(eng="ot", stock=1), "Glaze on transfers, stock, centred": dict(eng="ot", stock=1, centred=1)}
RC_CAPS = (18, 20, 22, 24, 26, 28, 30, 36, 40, 50, 0)
def rivals(part=None):
    from _rime_capped_rivals import covered, glaze
    return {"%s|%d of %d" % (f, T, N): [covered(glaze(T, N, lq or 44, attempts=not lq, **GZ[f])) for lq in RC_CAPS] for T, N in ((7, 7), (9, 9), (11, 11), (13, 13), (17, 17), (7, 10), (13, 19), (17, 25)) for f in GZ
            if (T == N or "stock" not in f) and (part is None or part(f, T, N))}
def crossing(mine, theirs):
    """The largest whole doubling up to which the form sends less at each cap that it is priced for: a number, 'never', or the last cap with a plus."""
    caps = [c for c, v in zip(CAPS, mine) if c and v]; last = None
    for c in caps:
        if mine[CAPS.index(c)][0] >= theirs(c): return "never" if last is None else str(last)
        last = c
    return "%d+" % last
def smooth(T, r, z1=.14, z=2**-8):
    """log2 of eps_1 at zeta_1 (1 - eta) Sigma(I) for all sets I but with chance 2^-200, and of eps_n in Lemma 1 (the count of rime_capped_constants.py)."""
    sys.path.insert(0, str(STORE.parent.parent/"rime")); ln_ideal = importlib.import_module("_renyi").ln_ideal
    k, m, q = sqrt(z1*(.75 if r["ups"][1] else 1)/T), int(r["nb"])//6, RC.q; dw = lambda w: q/(sqrt(2*np.pi)*w*k); lc = lambda n, j: lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)
    t = [lc(256, j) + 5*(ln_ideal(dw(r["s1"]), j) - (256 - j)*log(q)) + min(x + log(-np.expm1(-x)) if x > 0 else -np.inf, 6*m*log(r["sa"]/r["sb"]) + 6*ln_ideal(dw(r["sa"]), j)) for j in range(256) for x in [6*ln_ideal(dw(r["sb"]), j)]]
    e, g = logsumexp(t) + 6*lc(256, m) + 200*LN2, np.arange(1, 500, .25)
    return e/LN2, (np.logaddexp(e + z1*g*g/(2*(1 - z1)), LN2 + log_ndtr(-g*sqrt(z))).min() - log(z)/2)/LN2
def life(T, staged, least=.85):
    """log2 of the signatures that need no test, at a rate of combining of least or more."""
    best = 0
    for sa, sb, nb in ([(a, b, n) for a in range(30000, 44001, 2000) for b in range(12000, 22001, 1000) for n in (168, 204, 240, 300)] if staged else [(h, h, 0) for h in range(17000, 26001, 500)]):
        for s1 in range(112000, 140001, 4000):
            c = hints(sa, sb, nb/1536, log(65536))*RC.pz(s1)**1280; v = 1536/((1536 - nb)/sa**2 + nb/sb**2)
            if c >= least: best = max(best, c*max(min(s1*s1*(1/(RC.a1_of(x)*RC.widen(0))**2 - 1/64**2), v*(1/(x*RC.widen(0))**2 - 1/16**2)) for x in np.arange(1.4, 2, .01))/(49*T*1.05))
    return log2(best)
if __name__ == "__main__":
    S = json.loads(STORE.read_text()) if STORE.exists() else {}
    if "--all" in sys.argv:
        part = sys.argv[-1]; S[part] = {"rows": rows, "walk": walk, "rivals": rivals}[part]()
        STORE.write_text("{\n" + ",\n".join('"%s":{\n' % p + ",\n".join(json.dumps(k) + ":" + json.dumps(v, separators=(",", ":")) for k, v in S[p].items()) + "}" for p in S) + "\n}\n"); sys.exit(0)
    from _rime_capped_parts import level, scores
    from _capped_joint_glaze import RANGE
    from _rime_capped_rivals import TOKENS, coin, glaze, moulin
    import capped_local as CL
    seen = [[float(v) for v in re.split("[,:]", l)] for l in (STORE.parent/"rime_capped_rates.out").read_text().splitlines() if re.match(r"  \d+, \d+, \d+, \d+, \d+:", l)]
    x = [hints(a, b, n/1536, log(j)) - v for a, b, n, _, j, _, v, *_ in seen]
    check("control: the model of hints lies from %.3f to %.3f beside the %d rates of rime_capped_rates.out" % (min(x), max(x), len(x)), len(x) == 10 and -.045 < min(x) and max(x) < .02)
    r = CL.rime(17, 1, 17, 20, f=16, div=1, lone=True, hmin=1, helpers=0)["r8"]; check("control: Rime under a cap of 2^20 takes %.0f attempts and %.0f kB at 17 of 17 (12,700 and 32,400)" % (r["mean"], r["kB"]), abs(r["mean"]/12700 - 1) < .02 and abs(r["kB"]/32400 - 1) < .02)
    x = [hellinger(17, .020277*sqrt(17), 2.0**e) for e in (20, 24)]; check("control: the plain cut takes %.0f and %.0f attempts (51 and 142)" % tuple(x), abs(x[0] - 50.7) < .5 and abs(x[1] - 142) < 1)
    x = [glaze(*a, 64, bits=(10,), lim=l)[0] for a, l in (((8, 8), 5.4), ((16, 16), 6.3), ((7, 10), 5.6))]; check("control: Glaze sends %.0f, %.0f and %.0f kB (its note computes 128, 687 and 165)" % tuple(x), all(abs(u/v - 1) < .03 for u, v in zip(x, (128, 687, 165))))
    x = [[abs(coin(n) - links - v) for n, v in ((13, 1437.1), (16, 1583.8), (19, 1729.3), (21, 1834.5))] for links in (24, 0)]      # the benchmark rows of the engine at 8, 12, 16 and 20 signers
    check("control: the price of Glaze's coin, less 24 bytes of links, meets the measured bytes of its engine for an attempt at four sizes within %.0f bytes; with the links it misses each by %.0f or more (seen to fail)" % (max(x[0]), min(x[1])), max(x[0]) < 6.5 < min(x[1]))
    x = min(124000**2*(1/7.25**2 - 1/64**2), 24500**2*(1/1.42**2 - 1/8**2))/49; check("control: Whiteout's budget is %.2f million (5.9)" % (x/1e6), abs(x/5.9e6 - 1) < .01)
    R = S["rows"]; at = lambda f, T, lq: R["%s|%d" % (f, T)][CAPS.index(lq)]; some = (("rung 3", 9, 22), ("rung 3", 17, 21), ("rung 2", 11, 24), ("rung 3, 172 places on a coset", 13, 24))
    check("a sample of four stored rows is computed again", all(abs(row(*k)["kB"]/at(*k)[0] - 1) < .01 for k in some))
    check("control seen to fail: at a cap four times higher the sample is missed", all(row(f, T, lq + 2)["kB"]/at(f, T, lq)[0] > 1.1 for f, T, lq in some[:3]))
    s, x = S["rivals"]["Glaze on transfers|17 of 25"][RC_CAPS.index(24)], [glaze(17, 25, 24, eng="ot", passes=n) for n in (12, 2)]
    check("Glaze on transfers at 17 of 25 and 2^24: stored %.0f kB, computed again %.0f at a level that covers the attempts of the row within %.3f bit; after two passes on the count %.0f, %.2f bit short (seen to fail)" % (s, x[0][0], max(x[0][4], 0), x[1][0], x[1][4]), abs(x[0][0]/s - 1) < .002 < abs(x[1][0]/s - 1) and x[0][4] < .02 < x[1][4])
    x = [glaze(13, 19, lq)[3] for lq in (20, 24, 30)]; check("Glaze at 13 of 19 takes B = %.4f, %.4f and %.4f at 2^20, 2^24 and 2^30, past the 0.157 of its proof; a line at 0.16 misses two of them (seen to fail)" % tuple(x), min(x) > RANGE and sum(b > .16 for b in x) == 1)
    print("\nRows of the theorem, with J = 2^16, J p_ok = 4, eta = 1/4, peak 490, 16 open sessions, Z = 30 and 2^-130 for each level; widths of one party")
    print("T, cap | sqrt V_1, V_A, V_B | L, L', L'', m | sigma | upsilon | hat sigma | ln M, M, bits of the flip | K, n_s | log2 Q, Q_a | a, R, log2 Gamma_0/a | n_c | nu at the mean, chi nu^2, Omega_0, nu_Z | p_pass | bits lost | draws, chance to keep at V_A - eta V_B | log2 eps_1, eps_n | attempts | kB sent, received | rounds")
    worst, eps, more = [], [], []
    for f, T, lq in [("rung 3", 9, e) for e in (20, 24, 30, 0)] + [("rung 3", 13, e) for e in (20, 24, 30)] + [("rung 3", 17, e) for e in (19, 20, 24)] + [("rung 2", 7, 24), ("rung 2", 9, 24)]:
        s = at(f, T, lq); r = row(f, T, lq); more.append((f, T, lq, r)); g = r["grid"]; e = smooth(T, r); eps.append(e); worst.append(r["kB"]/s[0])
        print("%s%d, %s2^%d | %.0f, %.0f, %.0f | %d, %d, %d, %d | %.2f, %.3f | %.3f, %.3f | %.2f, %.3f | %.4f, %.3f, %.1f | %d, %d | %.2f, %.2f | %d, %d, %.2f | 10^%d | %.4f, %d, %.1f, %.4f | %.2f | %.1f | %.1f, %.2f | %.0f, %.0f | %.1f | %.1f, %.1f | %.1f" % (
            "stock, "*(f == "rung 2"), T, "attempts "*(not lq), lq or 44, *(r[k]/sqrt(T) for k in ("s1", "sa", "sb")), g[0], g[1]//g[0], g[2], r["nb"]//6, *r["prior"], *r["ups"], *r["post"], r["lnM"], exp(r["lnM"]), log2(1 + 1/(exp(r["lnM"]) - 1)), r["K"], r["ask"],
            log2(r["Q"]), log2(r["Qa"]), r["a"], r["R"], log2(r["g0"]), round(log(r["n"], 10)), r["nu"], r["chi"], r["om"], r["nu"]*sqrt(r["xz"]), r["ppass"], r["L"], r["draws"], r["held"], *e, r["attempts"], r["kB"], r["down"], r["rounds"]), flush=True)
    check("these rows are the stored ones, and the row for attempts has Q_a = 2^44", max(abs(w - 1) for w in worst) < .002 and abs(log2(more[3][3]["Qa"]) - 44) < .02)
    x = [(r["rounds"] + 3*(r["sessions"] - 1), r["rounds"] + 3*r["sessions"]) for T in (9, 13, 17) for lq in (20, 24, 30) for r in [row("rung 3", T, lq)]]
    print("rounds on rung 3 at 9, 13 and 17 signers and caps 2^20, 2^24 and 2^30, if each session that is not ready adds three: %.1f to %.1f with only the first session ready, %.1f to %.1f with none" % (*(f(y[0] for y in x) for f in (min, max)), *(f(y[1] for y in x) for f in (min, max))))
    print("\nThe same rows: log2 Pi_1, Pi_2; theta_b sigma_b^2; deviations of the test of norms; S_0; scores of the indices 0 to L/2 (0 is the centre of a cell); levels nu_z: count c_z, bound p_z")
    for f, T, lq, r in more:
        v = [r[k]**2/T for k in ("s1", "sa", "sb")]; m = r["nb"]//6; w = [(r["prior"][0]*(1 - r["ups"][0]))**2/v[0], (r["prior"][1]*(1 - r["ups"][1]))**2*(m/v[2] + (256 - m)/v[1])/256]; sc = scores(r["sa"], r["sb"], r["nb"], r["grid"][0])[0]
        print("%s%d, 2^%d%s | %s | %s | %.1f | %d | %s | %s %.4f" % ("stock, "*(f == "rung 2"), T, lq or 44, " attempts"*(not lq), ", ".join("%.2f" % log2(u/a**2) if u else "none" for u, a in zip(r["ups"], r["post"])),
              ", ".join("%.4f" % (49*r["chi"]*u/r["nu"]**2*(f != "rung 2")) for u in w), r["z"]*(f != "rung 2"), level(sc, 4/65536), " ".join(map(str, sc[:len(sc)//2 + 1])), " ".join("%.4f: %d, %.2g;" % (r["nu"]*sqrt(a), b, c) for a, b, c in zip(*r["lv"])), r["nu"]*sqrt(r["xz"])))
    check("at each row eps_1 is under 2^-1500 and eps_n under 2^-20", all(a < -1500 and b < -20 for a, b in eps))
    print("\nRows with under 1.2 attempts need no test (M = 1): they are flooding, as in Whiteout.\nlog2 of the cap: kB sent (attempts); A is a proof for 2^44 attempts")
    for k, v in R.items(): print(k, "|", " | ".join("%s: %.3g (%.3g)" % (c or "A", x[0], x[1]) for c, x in zip(CAPS, v) if x))
    print("signatures under 2^44 attempts, log2:", ", ".join("%s %.1f" % (k, 44 - log2(v[-1][1])) for k, v in R.items() if v[-1]))
    print("\nmean attempts and kB, lever by lever; any T of N at caps 2^16, 18, 20, 22, 24, 30")
    for k, v in S["walk"].items(): print(k, "|", " | ".join("%s: %.3g%s" % (x[0], x[1], ", %.3g" % x[2] if x[2] else "") if k[0] == "w" else "%.3g (%.3g)" % tuple(x[:2]) if x else "-" for x in v))
    print("\nrivals, kB sent in eight rounds with spare blocks committed ahead, at caps 2^%s, and for 2^44 attempts" % ", ".join(map(str, RC_CAPS[:-1])))
    for k, v in S["rivals"].items(): print(k, "|", " | ".join("%.3g" % x for x in v))
    for name in ("unaided Moulin", "block sessions", "block sessions, centred", "Graupel"): print(name, "| at 9 and 17 signers, 2^20, 2^24, 2^30:", [round(moulin(name, T, e)) for T in (9, 17) for e in (20, 24, 30)])
    print("Graupel with tokens, no cap |", TOKENS)
    print("\nthe largest cap, in whole doublings, up to which the form sends less, at 7, 9, 11, 13 and 17 signers")
    for name in [f for f in GZ if "five" not in f] + ["block sessions", "block sessions, centred", "Graupel with tokens"]:
        curve = lambda T: (lambda c: exp(np.interp(c, RC_CAPS[:-1], np.log(S["rivals"]["%s|%d of %d" % (name, T, T)][:-1])))) if name in GZ else (lambda c: TOKENS[T]) if "tokens" in name else (lambda c: moulin(name, T, c))
        for f in ("rung 2",) if "stock" in name else ("rung 3",) if name in GZ else ("rung 3", "rung 2"): print("  %s against %s:" % (f, name), ", ".join(crossing(R["%s|%d" % (f, T)], curve(T)) for T in (7, 9, 11, 13, 17)))
    print("log2 of the life with no test, one stage and two:", {T: (round(life(T, 0), 2), round(life(T, 1), 2)) for T in (7, 9, 13, 17)})
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
