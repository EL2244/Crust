"""What further levers save Rime under two counts, for one signer set and for any T of N, beside its rivals and the lower bounds.

Run: python3 rime_levers_costs.py [--all PART]
The wide tables are stored in _rime_levers_rows.json (--all fixed, any, single or rivals computes one part again, in about an hour of one core each), and a
sample is computed again. A cap is the number of signatures, and A is a proof for 2^44 attempts. Rows on rung 3 choose widths by the rule of rime_capped_costs.py, and the lattice estimator prices only the pairs of widths that security/margins.md lists.
Rounds count from the message on, with spare sessions ready for the repeats, or for Glaze spare blocks.
Small levers: one fixed coefficient of the challenge, a pick among challenges and an allowance of 6 sqrt Q. A third stage takes the factor C on the second term of Lambda (4 in the joint forms, 1 in a single form that names none).
Rows for the worst second set take Omega on all of the first set. Rows with wide places keep more budget in the ledger than the heaviest row needs, and a table gives the prices without that room.
Stored rows price the four best shapes of a rough order (eight in the two forms for the worst second set), and that table prices twelve. On its 79 cells twelve shapes alone lower a stored row by up to 4% under 2^21 and up to 0.6% from there on, and this gain is in its factors.
"""
import json
import os
import re
import sys
from math import comb, exp, hypot, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _rime_levers as RL
from _rime_capped import pz

HERE = Path(__file__).resolve().parent; STORE, checks = HERE/"_rime_levers_rows.json", []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
ROW = dict(wide=256, lnj=log(4096))
SMALL, STOCK = dict(fix=1, pick=True, allow=(5, 6)), dict(stock=True, L=.7, filt=.972)
HEAD, COND = "small, centred, 2^16 offsets", "third, centred, 2^16 offsets"
JOINT = {"base": {}, "small": SMALL, "small, 106": dict(SMALL, wide=106), "small, 180": dict(SMALL, wide=180), "small, centred": dict(SMALL, **ROW), "small, centred, two fixed": dict(SMALL, **ROW, fix=2), HEAD: dict(SMALL, wide=256),
         "two fixed, centred, 2^16 offsets": dict(SMALL, wide=256, fix=2), "third": dict(SMALL, third=True, C=4), "third, centred": dict(SMALL, third=True, C=4, **ROW), COND: dict(SMALL, third=True, C=4, wide=256)}
SINGLE = {"allowance": dict(allow=(5, 6)), "one fixed": dict(fix=1), "two fixed": dict(fix=2), "three fixed": dict(fix=3), "pick": dict(pick=True), "basis 106": dict(wide=106), "basis 180": dict(wide=180), "centred": ROW, "centred, 2^16 offsets": dict(wide=256),
          "third, C = 1": dict(third=True), "third, C = 2": dict(third=True, C=2), "third, C = 4": dict(third=True, C=4), "third, C = 16": dict(third=True, C=16), "third, worst after c": dict(third=True, worst=True, top=8), "third, bound ahead": dict(third=True, ahead=True),
          "small, centred, three fixed": dict(SMALL, **ROW, fix=3), "2^20 offsets": dict(lnj=log(2**20)), "third, spread 10% wider": dict(third=True, wider=1.1), "third, spread 20% wider": dict(third=True, wider=1.2),
          "third, centred, spread 10% wider": dict(SMALL, third=True, **ROW, wider=1.1), "third, centred, worst after c": dict(SMALL, third=True, **ROW, worst=True, top=8),
          "third, centred, C = 1": dict(SMALL, third=True, **ROW), "third, centred, C = 2": dict(SMALL, third=True, C=2, **ROW)}
MAIN, CAPS = (20, 24, 30, 0), (19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 33, 36, 40, 0)
SIZES = {3: ((3, 5), (4, 7), (5, 7), (5, 9), (7, 10), (7, 13), (9, 11), (9, 13), (11, 13)), 2: ((2, 3), (3, 5), (4, 7), (5, 7))}
ACAPS = (16, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 36, 40, 44, 0)
KEEP = ("kB", "attempts", "rounds", "down", "mean", "sa", "sb", "sc", "sr", "nb", "nc", "s1", "b", "eff", "lnM", "draws", "held", "flip", "L", "ph", "c")
def row(form, u, T, N, lq, lim=8.05, room=1.0, **more):
    k = dict(JOINT.get(form) or SINGLE.get(form, {}), **(STOCK if u == 2 else {}), **more)
    if T == N: return RL.price(T, lq or 44, attempts=not lq, **k)
    import rime_capped_any as RA
    old = json.loads(RA.STORE.read_text()); n = dict(old["rows"], **old["more"])["%d|%d of %d" % (u, T, N)][RA.CAPS.index(lq)][4]
    g, sets = N - T + 1, comb(N - 1, T - 1); m, piece = (RA.split(T, N, 2), 1) if u == 2 else RA.sharing(T, N)[:2]
    r = RL.price(T, lq or 44, attempts=not lq, m=m, div=g, resp=3200, n=n, any=dict(N=N, sets=sets, kurt=2 - 1.23*RA.split(T, N, 4)/m**2 if u == 2 else 2), lim=lim*room, **k)
    w = [7*x*sqrt(comb(N, T - 1)*piece) for x in r["prior"]]; h = lambda d: RL.fits(r["sa"], r["sb"], r["sc"], r["sr"], r["nb"], r["nc"], r["wide"], k.get("lnj", log(65536)), 0, d)
    r["key"] = (pz(hypot(r["s1"], w[0]))/pz(r["s1"]))**1280*h(w[1])/h(0)
    for x in ("kB", "down", "attempts", "rounds"): r[x] /= r["key"]
    if r["rounds"] > lim: return row(form, u, T, N, lq, lim, room*r["key"], **more)
    r["hours"] = r["n"]*(7*sets + 18)/3.6e9/r["ppass"]
    return r
GZ = {"Glaze": {}, "Glaze, shared proofs": dict(proof="shared"), "Glaze on modules, long pools": dict(eng="long"), "Glaze on transfers": dict(eng="ot"), "Glaze on transfers, stock": dict(eng="ot", stock=1)}
RCAPS = (18, 20, 22, 24, 26, 30, 36, 40, 44, 0)
def rival(name, u, T, N, lq):
    """A rival with a centred row, on the measured pass."""
    from _rime_capped_rivals import covered, glaze
    return covered(glaze(T, N, lq or 44, attempts=not lq, centred=2, **GZ[name]))
def one(job):
    if job[0] in GZ: return "%s|%d|%d|%d|%d" % job, [rival(*job), 0]
    r = row(*job); return "%s|%d|%d|%d|%d" % job, r and [float("%.4g" % r[x]) for x in KEEP] + [list(r["pick"]), list(r["grid"])]
def jobs(part):
    fixed = lambda fs, caps, ts=(17, 13, 11, 9, 7), u=3: [(f, u, T, T, c) for f in fs for c in caps for T in ts]
    if part == "fixed": return fixed((HEAD, COND), CAPS) + fixed([f for f in JOINT if f not in ("base", HEAD, COND)], MAIN) + fixed((HEAD, COND, "small", "small, centred"), MAIN[:3], u=2) + fixed((HEAD,), (22, 26, 28, 33, 36), (17, 13, 11), 2)
    if part == "any": return [(HEAD, 3, *z, c) for c in ACAPS[1:] for z in SIZES[3]] + [(f, u, *z, c) for f in (HEAD, COND, "small", "small, centred") for u in SIZES for z in SIZES[u] for c in MAIN if (f, u) != (HEAD, 3)]
    if part == "single": return fixed(SINGLE, MAIN[:3], (17, 13, 9))
    return [(f, 3, T, T, c) for f in GZ for T in (7, 9, 11, 13, 17) for c in RCAPS] + [(f, 3, T, N, c) for f in GZ if "stock" not in f for T, N in SIZES[3] if T > 4 for c in RCAPS[:-1]]
def _core(k): return RL.solve3(*k)
def warm(procs):
    keys = [(*(round(k*x) for x in (sa, sb, sc)), (5*round(nb/5) if n == 1280 else nb)/n, (5*round(nc/5) if n == 1280 else nc)/n, log(j), n) for n, k, j in [(1536 - w, RL.WIDER if w == 256 else 1, 65536) for w in (0, 256)] + [(1280, RL.WIDER, 4096)] for sa, sb, sc, nb, nc in RL.THREE]
    with Pool(procs) as p: RL.CORE.update(zip(keys, p.map(_core, keys, 50)))
PRINTED = ([(f, 3, T, T, c) for f in (HEAD, COND) for T, c in ((7, 24), (9, 20), (9, 24), (9, 30), (9, 0), (13, 20), (13, 24), (13, 30), (17, 20), (17, 24), (17, 30)) if (f, T, c) != (COND, 9, 20)] + [(HEAD, 2, T, T, 24) for T in (7, 9, 13)]
           + [(f, 3, T, T, 24) for f in ("small, centred", "small, 180") for T in (9, 13, 17)]
           + [(HEAD, u, T, N, c) for u, T, N, c in ((3, 3, 5, 24), (3, 5, 9, 24), (3, 7, 10, 20), (3, 7, 10, 24), (3, 7, 10, 30), (3, 7, 13, 24), (3, 9, 13, 24), (3, 11, 13, 24), (2, 3, 5, 24), (2, 4, 7, 24))] + [(COND, 3, T, 13, 24) for T in (9, 11)])
def printed(k):
    r = row(*k, losses=(1.0, 1.5)); d = k[3] - k[2] + 1; qa = r["Qa"]*(1 if k[4] else d); z = 2*qa*r["pool"]*2.0**(131 + r["lu"])*exp(r["om"] - r["chi"]*r["xz"])
    key = (32 if r["nc"] else 31)*2.0**-130      # a third stage takes the 2^-125 of its premise
    r["eps"] = (*RL.smooth(k[2], r), log2(key + z if d == 1 else key**(1 - 2**-14) + z**(1 - 2**-14)))
    r["low"] = low(k[2], k[4], (r["s1"], r["eff"]), sqrt(48/49)) if d == 1 and k[1] == 3 and k[4] else 0; return r
def low(T, c, w, k=1.0):
    """The bound of reject_capped.py on attempts, level with a stock key, at the widths w and with the shift times k."""
    src = (HERE/"reject_capped.py").read_text(); B = {"__name__": "bounds", "__file__": str(HERE/"reject_capped.py")}; exec(src[:src.index("\nCAPS = (18")], B)
    return min(B["bound"](T, c, ("R", b), w, k*B["level"](b), pairs=B["EVEN"]) for b in B["LOSSES"])
def sent(k): return row(*k)["kB"]
def tight(k, top=12): return row(*k, heavy=True, top=top)["kB"]      # the heaviest row changes the rough order of shapes, so more of them are priced
def narrow(k): return tight(k, 4)
def sampled(sa, sb, sc, nb, nc, keys=6, n=3000):
    """Mean weight of a place, and the relative deviation that the sets add to the second part of the squared shift at fixed norms of the rows, for the worst and for a uniform second set."""
    rng, idx, m, m2, out = np.random.default_rng(3), np.arange(256), nb//6, nc//6, []
    for key in range(keys):
        x = rng.normal(size=(6, 256)); x *= 16/np.linalg.norm(x, axis=1)[:, None]; X = np.concatenate([np.where(idx[None] <= idx[:, None], 1, -1)*r[(idx[:, None] - idx[None]) % 256] for r in x])
        c = np.zeros((n, 256)); np.put_along_axis(c, np.argsort(rng.random((n, 256)), axis=1)[:, :49], rng.choice([-1., 1.], (n, 49)), axis=1)
        g = rng.permuted(((c @ X.T)**2).reshape(n, 6, 256), axis=2); g /= g.mean(2, keepdims=True); I = g[:, :, :m]; base = g[:, :, m:].sum((1, 2))/sa**2 + I.sum((1, 2))/sb**2
        out.append([y for top in (np.sort(I, axis=2)[:, :, m - m2:], I[:, :, :m2]) for v in [base + (1/sc**2 - 1/sb**2)*top.sum((1, 2))] for y in (v.mean()/1536, v.std()/v.mean())])
    return np.mean(out, axis=0)
def graded(T, E, levels):
    """Bytes times attempts on the model of rime_capped_levers.py, if the first opening assigns each place one of several widths."""
    from scipy.stats import poisson
    from _rime_capped import _H, _blur, q
    out, lnj = [], log(65536)
    for lv in levels:
        hs = np.array([_H(lv[0])] + [_blur(_H(s), sqrt(lv[0]**2 - s*s)) for s in lv[1:]])
        for x in np.arange(-21, -16, .1):
            cost = np.array([1/s**2 for s in lv])[:, None] + exp(x)*hs; i, V = cost.argmin(0), cost.min(0); U = (V - V.min())/V.std(); t = lambda y: np.exp(-y*U)/np.exp(-y*U).mean()
            w = t(RL.brentq(lambda y: (t(y)*np.log(t(y))).mean()*1536 - (lnj - log(4*np.pi*lnj)/2 + .3), 0, 50)); R, h = (w/np.array(lv)[i]**2).mean(), 1536*(w*hs[i, np.arange(len(V))]).mean()
            b = log2(q*.604*sqrt(T)/lv[0]) + sum((w*(i == l)).mean()*log2(9*sqrt(T*(lv[0]**2 - s*s))/(.87*s)) for l, s in enumerate(lv) if l)
            out.append(192*b*exp(E*(R**-.5/30000)**-.643)/poisson.cdf(55, h))
    return min(out)
def last(mine, theirs):
    """The largest cap of the grid up to which the form sends less: a number, 'never', or the last cap with a plus."""
    top = None
    for c, x in mine:
        if x >= theirs(c): return "never" if top is None else str(top)
        top = c
    return "%d+" % top
if __name__ == "__main__":
    S = json.loads(STORE.read_text()) if STORE.exists() else {}
    if "--all" in sys.argv:
        part = sys.argv[-1]; part == "rivals" or warm(os.cpu_count())
        with Pool(os.cpu_count()) as p: S.update(p.map(one, jobs(part), 1))
        STORE.write_text("{\n" + ",\n".join(json.dumps(k) + ":" + json.dumps(S[k], separators=(",", ":")) for k in sorted(S)) + "\n}\n"); sys.exit(0)
    import rime_capped_any as RA
    import rime_capped_costs as RF
    from _rime_capped_rivals import TOKENS, moulin
    F, A = json.loads(RF.STORE.read_text()), json.loads(RA.STORE.read_text()); A["rows"].update(A["more"])
    def at(f, u, T, N, c):
        if f != "base": return S.get("%s|%d|%d|%d|%d" % (f, u, T, N, c))
        return F["rows"]["rung %d|%d" % (u, T)][RF.CAPS.index(c)] if T == N else A["rows"]["%d|%d of %d" % (u, T, N)][RA.CAPS.index(c)]
    kb = lambda *k: "%.3g" % at(*k)[0] if at(*k) and at(*k)[0] < 999.5 else "%.0f" % at(*k)[0] if at(*k) else "-"
    warm(os.cpu_count()); pool = Pool(os.cpu_count())
    x = pool.map(sent, [("base", 3, *k) for k in ((9, 9, 24), (13, 13, 20), (17, 17, 24), (7, 10, 24))])
    check("control: with no lever the model returns %.1f, %.1f, %.0f and %.1f kB (37.1, 53.0, 2,198 and 40.6)" % tuple(x), all(abs(u/v - 1) < .002 for u, v in zip(x, (37.1, 53.0, 2198, 40.6))))
    x = RL.hints(38000, 17000, 16800, 204, 60, log(65536), extra=.6 - RL.BIAS3), RL.hints(38000, 17000, 0, 204, 0, log(65536)), RL.hints(38000, 17000, 12000, 204, 60, log(65536), extra=.6 - RL.BIAS3)
    check("control: a third stage that narrows by 1%% returns the rate of two stages, %.3f and %.3f; one that narrows to 12,000 gives %.3f (seen to fail)" % x, abs(x[0] - x[1]) < .01 < abs(x[2] - x[1]))
    import _rime_capped as RC
    three = [((44000, 24000, 14000, 300, 102), .88), ((50000, 26000, 15000, 360, 120), .79), ((50000, 28000, 16000, 384, 120), .71), ((56000, 30000, 17000, 444, 150), .66), ((60000, 32000, 18000, 480, 168), .49), ((64000, 34000, 19000, 540, 180), .40)]
    x = [RL.hints(*w, log(65536)) - m for w, m in three]; check("control: three stages lie from %.3f to %.3f beside six rates of rime_levers_rates.py" % (min(x), max(x)), -.045 < min(x) and max(x) < .02)
    cen = re.findall(r"  \d+, (\d+), (\d+), (\d+), (\d+), \d+ and \d+, 8 x 512: \d+, ([\d.]+),", (HERE/"rime_levers_centred_toy.out").read_text())
    x = [RL.fits(int(a), int(b), 0, int(r), int(n), 0, 256, log(4096)) - float(m) for a, b, r, n, m in cen]; y = RL.hints(44000, 19000, 0, 204, 0, log(4096)) - float(cen[3][4])
    check("control: a centred row lies from %.3f to %.3f beside seven rates of rime_levers_centred_toy.py; with no file %.2f (seen to fail)" % (min(x), max(x), y), len(x) == 7 and y < -.06 < min(x) and max(x) < .02)
    x = [RL.picked(p, e) - m for p, e, m in ((.82, .343, .86), (.82, .457, .87), (.65, .343, .69), (.65, .457, .72), (.49, .343, .54), (.49, .457, .56))]
    check("control: the pick lies from %.3f to %.3f beside six rates of rime_levers_rates.py" % (min(x), max(x)), max(map(abs, x)) < .015)
    x = dict(RL._omega(.36, 4.0, 1, 1, 204, 0, 0, 1.0, 1000))[110], dict(RC._omega(.36, 4.0, 34, 1.0))[110], dict(RL._omega(.36, 4.0, 9.0, 1, 204, 60, 0, 1.0, 1000))[110]
    check("control: Omega on two widths is %.1f, and %.1f in the base model; on three widths %.1f (seen to fail)" % x, abs(x[0] - x[1]) < 1 < abs(x[2] - x[1]))
    w = (45000, 26000, 16500, 300, 78); x = sampled(*w); y = [v for worst in (1, 0) for R, _, _, sv in [RL.spread(*w[:3], 0, *w[3:], 0, worst)] for v in (R, sqrt(sv))]
    check("control: the worst second set has %.3f times the mean weight of the model and adds a deviation of %.4f (%.4f in the model); the model for a uniform set has %.3f and %.4f (seen to fail)" % (x[0]/y[0], x[1], y[1], x[0]/y[2], y[3]),
          abs(x[0]/y[0] - 1) < .01 < abs(x[0]/y[2] - 1) and abs(x[1] - y[1]) < .001 < abs(x[1] - y[3]))
    w = dict(sa=39000, sb=20000, sc=15000, sr=0, nb=228, nc=60, wide=0, s1=124000); w["R"], w["R0"] = RL.spread(39000, 20000, 15000, 0, 228, 60, 0, True)[:2]; RI = RL.spread(39000, 20000, 15000, 0, 228, 228, 0, False)[0]
    mean = lambda R: 1280*(5.28/124000)**2 + 1536*R*1.748**2; far = lambda y: (y[1] + 90)/y[0]; arg = ((5.28, 1.748), (0, 0), 0)
    x = far(RL.omega(False, dict(w, RI=RI), *arg)), far(RL.omega(False, dict(w, sb=15000, nc=0), *arg))*mean(RI)/mean(w["R"]), far(RL.omega(False, w, *arg))
    check("control: a check on the worst set has its far level at %.2f times its mean, and the base model at %.2f if all of I is narrowed; Omega at a uniform set gives %.2f (seen to fail)" % x, abs(x[0] - x[1]) < .04 < abs(x[2] - x[1]))
    some = ((HEAD, 3, 13, 13, 24), ("small, 106", 3, 9, 9, 30), ("third", 3, 17, 17, 20), (HEAD, 3, 7, 10, 24), ("third, worst after c", 3, 13, 13, 24))
    x = pool.map(sent, list(some) + [(*k[:4], k[4] + 2) for k in some[:2]])
    check("a sample of five stored rows is computed again", all(abs(v/at(*k)[0] - 1) < .002 for k, v in zip(some, x)))
    check("control seen to fail: at a cap four times higher the sample is missed", all(v/at(*k)[0] > 1.03 for k, v in zip(some, x[5:])))
    some = [(f, 3, 17, 17, c) for f in GZ for c in (20, 24)]; x = pool.starmap(rival, some + [(*k[:4], k[4] + 2) for k in some])
    check("the ten stored cells of Glaze among 17 at 2^20 and 2^24 are computed again", all(abs(v/at(*k)[0] - 1) < .002 for k, v in zip(some, x)))
    check("control seen to fail: at a cap four times higher they are missed", all(v/at(*k)[0] > 1.03 for k, v in zip(some, x[10:])))
    own = [v for k, v in S.items() if v and len(v) > 2]; i = KEEP.index
    check("all %d stored rows take at most 8.05 rounds and 16 draws, keep with 0.06 or more (2^-8 in the simulator on 180 places), meet G / k <= M and lose at most 7.7 bits with the flip" % len(own),
          all(v[2] <= 8.051 and v[i("draws")] <= 16 and v[i("held")] >= (2**-8 if v[i("sr")] == 85000 else .06) and exp(v[i("lnM")]) >= v[-2][1]/v[-2][0] and v[i("flip")] + v[i("L")] <= 7.7 for v in own))
    two, three = [(a, b) for a in (34000, 38000, 42000) for b in range(14000, 20001, 1500)], [(a, b, c) for a in (34000, 38000, 42000) for b in (18500, 21500, 26000) for c in (11000, 14000, 17000)]
    print("\ngraded widths from the first opening, three against two, at T = 9, 13, 17:", *("%.3f" % (graded(T, E, three)/graded(T, E, two)) for T, E in ((9, 2.55), (13, 4.4), (17, 6.5))))
    print("\nfactors on bytes of single levers at 2^20; 2^24; 2^30, for T = 9 | 13 | 17")
    for f in list(SINGLE) + [f for f in JOINT if f != "base"]: print("  %s: %s" % (f, " | ".join("; ".join("%.2f" % (at(f, 3, T, T, c)[0]/at("base", 3, T, T, c)[0]) for c in MAIN[:3]) for T in (9, 13, 17))))
    print("bytes that C = 2 and C = 4 add to C = 1 at 17 signers and 2^30, with no other lever | beside the small levers and a centred row:", " | ".join(", ".join("%.1f%%" % (100*(at(f, 3, 17, 17, 30)[0]/at(fs[0], 3, 17, 17, 30)[0] - 1)) for f in fs[1:]) for fs in (("third, C = 1", "third, C = 2", "third, C = 4"), ("third, centred, C = 1", "third, centred, C = 2", "third, centred"))))
    print("\nkB sent at 2^20; 2^24; 2^30; A, for T = 7 | 9 | 11 | 13 | 17")
    for u in (3, 2):
        for f in [f for f in JOINT if at(f, u, 9, 9, 24)]: print("  rung %d, %s: %s" % (u, f, " | ".join("; ".join(kb(f, u, T, T, c) for c in MAIN) for T in (7, 9, 11, 13, 17))))
    for f in GZ: print("  %s, centred: %s" % (f, " | ".join("; ".join(kb(f, 3, T, T, c) for c in MAIN) for T in (7, 9, 11, 13, 17))))
    print("signatures under 2^44 attempts, log2:", ", ".join("%s %s" % (f, " ".join("%.1f" % (44 - log2(at(f, 3, T, T, 0)[1])) for T in (7, 9, 11, 13, 17))) for f in JOINT))
    print("\nany T of N, kB sent at 2^20; 2^24; 2^30; A")
    for u in SIZES:
        for T, N in SIZES[u]: print("  rung %d, %d of %d | %s" % (u, T, N, " | ".join("%s: %s" % (f + ", centred"*(f in GZ), "; ".join(kb(f, u, T, N, c) for c in MAIN)) for f in list(JOINT) + list(GZ)*(u == 3 and T > 4) if at(f, u, T, N, 24))))
    print("\nall caps, kB sent (attempts)")
    for f in (HEAD, COND):
        for u, T, N in [(3, T, T) for T in (7, 9, 11, 13, 17)] + [(2, T, T) for T in (11, 13, 17)] + [(3, *z) for z in SIZES[3]]:
            v = [(c, at(f, u, T, N, c)) for c in sorted(set(CAPS + ACAPS)) if c and at(f, u, T, N, c)]
            if len(v) > 4: print("  %s, rung %d, %d of %d | %s" % (f, u, T, N, " | ".join("%d: %.3g (%.3g)" % (c, x[0], x[1]) for c, x in v)))
    print("\nthe largest cap of the grid up to which the form sends less; rivals plain, and with a centred row on the measured pass (block sessions on the plays of block_attempts.py)")
    def curve(name, T, N, cen):
        if name in GZ and cen: return lambda c: exp(np.interp(c, RCAPS[:-1], np.log([at(name, 3, T, N, e)[0] for e in RCAPS[:-1]])))
        if name in GZ: return (lambda c: exp(np.interp(c, RF.RC_CAPS[:-1], np.log(F["rivals"]["%s|%d of %d" % (name, T, N)][:-1])))) if T == N else lambda c: exp(np.interp(c, RA.RCAPS, np.log(A["rivals"]["%s|%d of %d" % (name, T, N)])))
        if name == "Graupel with tokens": return lambda c: {3: 8.8, 4: 9.3, 5: 9.4, **TOKENS}[T]
        return lambda c: moulin(name + ", centred"*cen, T, c)
    for f in ("base", HEAD, COND):
        for name in list(GZ) + ["block sessions", "Graupel with tokens"]:
            u = 2 if "stock" in name else 3; sizes = [(T, T) for T in ((11, 13, 17) if u == 2 else (7, 9, 11, 13, 17))] + [z for z in SIZES[3] if u == 3 and f != COND and (z[0] > 4 or name not in GZ) and name != "block sessions"]
            mine = lambda T, N: [(c, at(f, u, T, N, c)[0]) for c in sorted(set(CAPS + ACAPS)) if c > 16 and (f != "base" or c in (RF.CAPS if T == N else RA.CAPS)) and at(f, u, T, N, c)]
            if all(len(mine(*z)) > 2 for z in sizes): print("  %s against %s: %s" % (f, name, ", ".join("%d of %d %s" % (T, N, "; ".join(last(mine(T, N), curve(name, T, N, cen)) for cen in ((0,) if "tokens" in name else (0, 1)))) for T, N in sizes)))
    print("\nRows, at losses whose pairs are rated: form, T of N, cap | sqrt V_1; V_0; V_A; V_B; V_C | L, L', L'', m, (L2', L2'', m'); L_0 | sigma | upsilon | hat sigma | M; pick; hashes | K, n_s | log2 Q, Q_a | a; R; log2 Gamma_0/a | n_c | nu; nu_Z | chi nu^2, Omega_0 | p_pass | bits lost; flip | draws; chance to keep | log2 eps_1; eps_n; key check | bytes of an attempt | attempts | kB sent; received | rounds")
    got = pool.map(printed, PRINTED, 1)
    for (f, u, T, N, c), r in zip(PRINTED, got):
        g, d = r["grid"], N - T + 1; m, m2 = (x.max() for x in RL.layout(r["nb"], r["nc"], r["wide"])[1:])      # places refined in a full row
        print("%s, %s%d of %d, %s | %s | %d, %d, %d, %d%s; %d | %.2f, %.3f | %.3f, %.3f | %.2f, %.3f | %.3f; %d of %d; %.0f | %d, %d | %.2f, %.2f | %d; %d; %.1f | %.0e | %.4f; %.4f | %d, %.1f | %.2f | %.1f; %.1f | %.1f; %.2f | %.0f; %.0f; %.2f | %.0f | %.1f | %.1f; %.1f | %.1f" % (
            f, "stock, "*(u == 2), T, N, "2^%d" % c if c else "A", "; ".join("%.0f" % (r[k]/sqrt(T)) for k in ("s1", "sr", "sa", "sb", "sc")), g[0], g[1]//g[0], g[2], m, ", (%d, %d, %d)" % (g[3]//g[1], g[4], m2) if r["nc"] else "",
            RL.row_grid(T, r["sr"], r["eta"], r["sc"] or r["sb"]) if r["wide"] == 256 else 0, *r["prior"], *r["ups"], *r["post"], exp(r["lnM"]), *r["pick"], r["pick"][1]*RL.FIX[r["fix"]][2], r["K"], r["ask"], log2(r["Q"]/d), log2(r["Qa"]/(d if c else 1)),
            r["a"], r["Rs"], log2(r["g0"]), r["n"], r["nu"], r["nu"]*sqrt(r["xz"]), r["chi"], r["om"], r["ppass"], r["L"], r["flip"], r["draws"], r["held"], *r["eps"], r["b"], r["attempts"], r["kB"], r["down"], r["rounds"]))
    rated = lambda r: r["ups"] == (0, 0) and abs(r["post"][0] - 2.582) < .001 or any(abs(r["post"][0] - a) < .006 and abs(r["post"][1] - b) < .0006 for a, b in ((5.83, 1.640), (5.28, 1.748), (5.19, 1.721)))
    check("these rows take rated pairs and lie within 2% over the stored prices", all(rated(r) and -.002 < r["kB"]/at(*k)[0] - 1 < .02 for k, r in zip(PRINTED, got)))
    check("at each row eps_1 is under 2^-1500, eps_n under 2^-20 and the terms of the key check under 2^-123.9", all(a < -1500 and b < -20 and e < -123.9 for r in got for a, b, e in [r["eps"]]))
    x = [(r["R0"]*1536/(1536 - r["wide"])/r["top"], r["R0"]/r["top"]) for r in got if r["eta"]]
    check("the budget of the ledger lies %.3f to %.3f times over what the heaviest row needs; the mean over all places lies under it (seen to fail)" % (min(x)[0], max(x)[0]), all(a >= 1 > b for a, b in x))
    few = [(HEAD, 3, T, T, (19, 20, 21, 22, 24)) for T in (7, 9, 11, 13, 17)] + [(HEAD, 3, *z, (18, 19, 20, 24)) for z in SIZES[3]] + [(f, 3, T, T, (19, 20, 21, 24) if f == COND else (20, 24)) for f in (COND, "small, 180") for T in (9, 13, 17)]
    cells = [(*k[:4], c) for k in few for c in k[4]]; y = pool.map(tight, cells, 1); x = iter(y); print("\nwith the budget of the ledger at the heaviest row, cap: kB sent (factor over the stored row)")
    for k in few: print("  %s, %d of %d | %s" % (k[0], k[2], k[3], " | ".join("%d: %.3g (%.3f)" % (c, v, v/at(*k[:4], c)[0]) for c in k[4] for v in [next(x)])))
    some = ((HEAD, 3, 7, 7, 20), (HEAD, 3, 13, 13, 19)); x = [v/at(*k)[0] for k, v in zip(some, pool.map(narrow, some))]
    check("no factor lies over 1.001; on the four best shapes alone, 7 of 7 at 2^20 and 13 of 13 at 2^19 take %.3f and %.3f (seen to fail)" % tuple(x), all(v/at(*k)[0] <= 1.001 for k, v in zip(cells, y)) and min(x) > 1.001)
    print(); got = [(*k, r) for k, r in zip(PRINTED, got)]
    x = low(17, 24, (133000, 32133)); check("control: the bound on attempts returns %.1f at the widths of the row for 17 signers and 2^24 (227.6)" % x, abs(x - 227.6) < .5)
    print("\nbounds at the widths of each row: form, T, cap | first and harmonic second width | bound on attempts, with 48 terms; mean attempts of the row; ratio | least bytes with normal noise, for any opening; bytes of the row")
    ok = True
    for f, u, T, N, c, r in got:
        if not r["low"]: continue
        n = 1536 - r["wide"]*(r["wide"] < 256); w = [(1536 - r["wide"] - r["nb"], r["sa"]), (r["nb"] - r["nc"], r["sb"]), (r["nc"], r["sc"]), (256*(r["wide"] == 256), r["sr"])]
        lo, by = r["low"], sum(k*log2(RC.q*sqrt(T/(2*np.pi*np.e))/s) for k, s in w if k)/8; eps_ = 55/1536
        free = n*(log2(RC.q*sqrt(T)/(2*RC.G2 + 2000)) + eps_*log2(eps_) + (1 - eps_)*log2(1 - eps_) - eps_)/8; ok &= lo < r["mean"] and free < by < r["b"]
        print("  %s, %d, 2^%d | %d, %d | %.3g; %.3g; %.1f | %.0f, %.0f; %.0f" % (f, T, c, r["s1"], r["eff"], lo, r["mean"], r["mean"]/lo, by, free, r["b"]), flush=True)
    check("no row lies under a bound", ok)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
