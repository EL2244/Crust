"""Rates of honest attempts at a row in integers: the share of pairs that are admitted, and for rows with no centred row the share of attempts with an offset and the chance that 55 hints serve.

A trial draws uniform indices on the coarse grid, names the offset of least score among 2^16, refines the places nearest an edge, draws one challenge and a uniform t0, and computes the chance over
the hidden noise exactly. Ideal or rough: the summed noise and the summed refinement are normal, the refinement is not rounded to the fine grid, one matrix serves each run, and the search skips
offsets whose first two rows score over their mean less half a deviation. Admission is read in floating point, and compared with the integers on a slice.
"""
import json
import sys
from math import comb, log, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numba import njit

import _rime_capped as RC
import _rime_capped_mirror as FM
import _rime_levers_mirror as LM
from _rime_capped_parts import CELL, ML, Public, fits, times

ps, FRESH = ML.SETS[65], 20000
def read(name): d = json.loads((Path(__file__).resolve().parent/name).read_text()); return d["rows"], d["models"]
wide = lambda o, b: sqrt(o["t"]*2**40/o[b])      # the deviation of a sum over the signers
def key(o):
    """The deviations that the challenge times the whole key adds on both parts."""
    T, N, K = o["t"], o.get("n", o["t"]), 48 if "bw" in o else 49
    return [sqrt(K*T*o[x])/1024 for x in ("x1", "x2")] if N == T else [sqrt(K*comb(N, T - 1)*(o["gam"]/256*o[p]/2**20 if o["gam"] else 20/3)) for p in ("p1", "p2")]
# ---- admission ----
@njit
def products(P, I, K, w1, ww, wa, wb, t1, t2, COS):
    """The logarithm of the product that Admit compares, or -10^9 if a filter or a factor refuses."""
    n, R, m = I.shape; out, L = np.full(n, -1e9), np.empty((m, m))
    for x in range(n):
        p = P[x]; y1, y0, yw = 1 + t1 - w1*p, 1 + t2 - wa*p, 1 + t2 - ww*p
        if p.max() > 490 or ((p - K)**2).mean() > 4096.001 or y1.min() <= 0 or y0.min() <= 0: continue
        s, k, good = 5*np.log(y1).sum() + R*np.log(y0).sum() + (6 - R)*np.log(yw).sum(), (wb - wa)*(p/y0) @ COS/128, True
        for r in range(R):
            for i in range(m):
                for j in range(i + 1):
                    v = (1.0 if i == j else 0.0) - k[abs(I[x, r, i] - I[x, r, j])]
                    for l in range(j): v -= L[i, l]*L[j, l]
                    if i > j: L[i, j] = v/L[j, j]
                    elif v > 0: L[i, i] = sqrt(v); s += log(v)/2
                    else: L[i, i] = 1.0; good = False
        if good: out[x] = s
    return out
def pairs(o, count, seed):
    """Challenges, their spectra and sets. Beside a centred row the challenge has 48 terms off place 0, and only those that pass the filters are kept."""
    K, first, R = (48, 1, 5) if "bw" in o else (49, 0, 6); rng = np.random.default_rng(seed); c = np.zeros((count, 256))
    np.put_along_axis(c, first + np.argsort(rng.random((count, 256 - first)), axis=1)[:, :K], rng.choice([-1., 1.], (count, K)), axis=1); p = (c @ RC.COS.T)**2 + (c @ RC.SIN.T)**2
    I = np.concatenate([np.argsort(rng.random((min(4000, count - k), R, 256)), axis=2)[:, :, :o["m"]] for k in range(0, count, 4000)])
    on = (p.max(1) <= 489.9) & (((p - K)**2).mean(1) <= 4096) if first else np.ones(count, bool)
    return c[on], p[on], np.ascontiguousarray(I[on])
def room(o, p, I):
    w = lambda f, b, x: o["chi"]*o[f]**2*o.get(b, 0)*o[x]/2**79
    return products(p, I, 48 if "bw" in o else 49, w("f1", "b1", "x1"), w("f2", "bw", "x2"), w("f2", "ba", "x2"), w("f2", "bb", "x2"), o["a1"]/2**15, o["a2"]/2**15, RC.COS) - log(o["fm"]*2.0**-o["fe"])
def admitted(o):
    """The share on a small sample from the seed m, which the prices read, the share on a larger one, and whether the integers agree on the eight nearest pairs outside 0.01 of the bound."""
    a = room(o, *pairs(o, 4000 if "bw" in o else 3000, o["m"])[1:]); c, p, I = pairs(o, FRESH, (o["number"], 1)); b = room(o, p, I); M = LM if "bw" in o else FM
    near = [x for side in (np.where(b > .01, b, 9e9), np.where(b < -.01, -b, 9e9)) for x in np.argsort(side)[:4]]; ints = lambda x: list(map(int, c[x]))
    return (a >= 0).mean(), (b >= 0).mean(), len(b), all((b[x] > 0) == (FM.passes(ints(x)) and M.admit(o, np.sort(I[x]).tolist(), FM.spec(ints(x)))) for x in near)
# ---- hints ----
def rate(job):
    """The chance that the hints fit, for each trial with an offset. ahead: a trial with no offset draws its later values too. worst refines the places farthest from an edge."""
    o, seed, trials, ahead, worst = job; sa, sb, count, n = wide(o, "ba"), wide(o, "bb"), 6*o["m"], o["l"]; rng, out = np.random.default_rng(seed), []
    pub = Public(ML.expand_a(ps, rng.bytes(32)), sa, sb, count, n, 128); s = np.array(FM.score(o)); pub.score, pub.s0, pub.cut = np.tile(s, 2).astype(np.int32), o["s0"], int(512*s.mean() - .5*sqrt(512)*s.std())
    pub.far = (1 if worst else -1)*np.minimum(np.arange(n), n - np.arange(n)); later = lambda: (rng.normal(size=count), rng.bytes(48), rng.integers(-4095, 4097, 1536))
    for _ in range(trials):
        low, ties = rng.integers(0, n, 1536).astype(np.uint8), rng.integers(0, 2**32, 1536); more = later() if ahead else None; e = pub.steer(low); I = pub.places(low, e, ties)
        if I is None: continue
        g, c, t0 = more or later(); u, dev = low*float(pub.step) + pub.offset(e)[1], np.full(1536, sa); u[I] += g*sqrt(sa*sa - sb*sb); dev[I] = sb
        out.append(fits((u + CELL/2) % CELL - CELL/2 + times(ML.sample_in_ball(ps, c), t0), np.hypot(dev, key(o)[1])))
    return out
def admission(check, pool, rows, models):
    A = pool.map(admitted, rows, 1); print("row: admitted among %d pairs, in a larger sample (count, error) | the value that the check of the rows reads" % (4000 if "bw" in rows[0] else 3000))
    for o, a, m in zip(rows, A, models): print("  %d: %.3f, %.4f (%d, %.4f) | %.3f" % (o["number"], *a[:3], sqrt(a[1]*(1 - a[1])/a[2]), m["admitted"]))
    gap = lambda d: [abs(a[0] - a[1] + d)/sqrt(a[1]*(1 - a[1])*(1/a[2] + 1/3000)) for a in A]
    check("the check of the rows reads the first shares, and the integers of Admit agree on eight pairs of each row near the bound", all(round(a[0], 3) == m["admitted"] and a[3] for a, m in zip(A, models)))
    check("the two shares differ by at most %.1f errors; control seen to fail: a first share higher by 0.02" % max(gap(0)), max(gap(0)) < 3.5 < min(gap(.02)))
def main(rows, models, runs, ahead):
    """runs: for the first row of each shape, its seeds and the trials on each."""
    ok = []
    def check(text, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    shape = lambda o: [o.get(k) for k in "t n gam ba bb m l d0 cap s0".split() if k != "gam"] + [o.get("gam") == 0]; lead = {o["number"]: next(r for r in rows if shape(r) == shape(o))["number"] for o in rows}
    jobs = [(o, s, runs[o["number"]][1], ahead, False) for o in rows if lead[o["number"]] == o["number"] for s in runs[o["number"]][0]]
    with Pool() as pool:
        admission(check, pool, rows, models); *got, bad = pool.map(rate, jobs + [(rows[0], 0, 40, ahead, True)], 1)
    R = {n: [g for j, g in zip(jobs, got) if j[0]["number"] == n] for n in runs}; val = {n: np.mean([np.mean(g) for g in v]) for n, v in R.items()}
    print("row: run of row | trials, with an offset | hints fit, error | the value that the check of the rows reads")
    for o, m in zip(rows, models): n = lead[o["number"]]; x = np.concatenate(R[n]); print("  %d: %d | %d, %d | %.3f, %.3f | %.3f" % (o["number"], n, len(R[n])*runs[n][1], len(x), val[n], x.std()/sqrt(len(x)), m["fits"]))
    check("the check of the rows reads these values", all(round(val[lead[o["number"]]], 3) == m["fits"] for o, m in zip(rows, models)))
    check("control seen to fail: refining the places farthest from an edge fits with chance %.3f" % np.mean(bad), np.mean(bad) < .5*val[rows[0]["number"]])
    a, b = sum(map(len, got)), sum(j[2] for j in jobs); se = sqrt(a*(b - a)/b**3); low = max(m["named"] for m in models)
    check("%d of %d trials have an offset, a share of %.3f with an error of %.3f, and the check of the rows reads %.3f, within 0.005 of it; control seen to fail: 0.99" % (a, b, a/b, se, low), abs(low - a/b) < .005 < abs(.99 - a/b))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
