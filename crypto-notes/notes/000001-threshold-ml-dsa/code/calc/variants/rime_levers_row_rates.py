"""The rates of honest attempts on which the prices of capped Rime with its levers rest, under the file of Glaze's maker in specs/reference.

Run: python3 rime_levers_row_rates.py   (it needs a C compiler)
A trial draws uniform indices and a uniform t1, names the index of least score among 2^16 (_rime_levers_steer.c), and drops it if u_0 or Hints0 fails the tests of section 8. Three times over it draws
the summed refinement, a uniform t0 and the fit candidates, orders them by Tri, and computes the chance over the hidden noise exactly. Rows with the same coarse grid and score share their trials.
Ideal or rough: sums of noise and of refinements are normal, one matrix and file serve all trials, row 0 takes 16 steps at each row (beside a uniform t1 this only shifts a uniform point), a candidate
is fit with chance 0.9954 * 49 / 512 (0.9954 lies under the share 0.997 of c' that pass the filters) and its c' is not filtered, and a place crosses only its nearer edge. The 24 runs repeat the seeds of the later draws, so the
printed errors are taken over the 100 groups of trials with equal seeds. Combined is the mean of the product of both chances, less its error over single trials (under 0.001), and the prices read
the share named 0.005 lower, as a margin.
"""
import ctypes
import subprocess
import sys
import tempfile
from math import erfc, hypot, isqrt, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numba import njit

import _sized_steer as glaze
from _rime_capped_mirror import score
from _rime_capped_parts import ML, Q, turn
from _rime_capped_row_rates import admission, key, read, wide

G, RUNS, TRIALS, FIT = 523776, 24, 100, .9954*49/512
with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O3", "-march=native", "-shared", "-fPIC", "-o", folder + "/s.so", str(Path(__file__).resolve().parent/"_rime_levers_steer.c")], check=True); C = ctypes.CDLL(folder + "/s.so")
AH = ML.expand_a(ML.SETS[65], glaze.RHO); A1, V0 = ML.columns(AH)[1], glaze.ROWS[512].copy(); first = lambda y: ML.mat_vec(AH, np.concatenate([y % Q, np.zeros(1024, np.int64)]), ML.ZETAS); P = first(V0)
TABLES = (glaze.DU.astype(np.uint8), glaze.MU.astype(np.int16), glaze.ROWS[:512].astype(np.int32), V0, ML.ZETAS.copy(), np.ascontiguousarray(AH[:, 0]), A1, P, np.stack([(turn(P, r)[256:] % Q % G << 16)//G for r in range(512)]).astype(np.uint16))
place = lambda a: (a + G//2 - 1) % G - G//2 + 1
def trials(o, seed, n):
    """The points and -2^13 t1; then the least score, its index, b on the scored rows, the centred places and u_0."""
    rng, at = np.random.default_rng(seed), lambda x: x.ctypes.data_as(ctypes.c_void_p)
    for _ in range(n):
        base = np.concatenate([rng.integers(0, 16, 256)*(G//16), rng.integers(0, o["l"], 1280)*(G//o["l"])]); high = -(rng.integers(0, 1024, 1536) << 13) % Q
        e, b, a, u = np.zeros(1, np.int32), np.zeros(1280, np.uint8), np.zeros(1536, np.int32), np.zeros(256, np.int32)
        yield base, high, C.search(*map(at, TABLES), at(base), at(high), o["l"], o["d0"], o["cap"], at(e), at(b), at(a), at(u)), int(e[0]), b, place(a), u
def off(o, base, high, b):
    """u_0 and the scores of the 512 indices beside centre b, by the letter of Off and Places."""
    w = (base[:256] + turn(A1, b)[:256] + high[:256]) % Q; y = glaze.centre(((glaze.phase(w) + 128) >> 8) % 16, glaze.DU, glaze.MU, glaze.ROWS[:512]); x = first(y) + turn(A1, b) + high; d = G//o["l"]
    return y, [np.array(score(o))[(base[256:]//d + ((x + turn(P, e))[256:] % Q + d//2)//d) % o["l"]].sum() for e in range(512)]
@njit(fastmath=True)
def hints(x, dev, f):
    """The law of the number of hints up to 55, times the chance that no place moves by more than a cell."""
    f[:] = 0; f[0] = 1.0; far = 1.0; top = 0
    for i in range(len(x)):
        s = dev[i]*sqrt(2.0); v = abs(x[i]); a = (G//2 - v)/s
        if a > 3.6: continue
        p = erfc(a)/2
        if v > 300000 or dev[i] > 50000: far *= 1 - erfc((G - v)/s)/2
        top = min(top + 1, 55)
        for j in range(top, 0, -1): f[j] = f[j]*(1 - p) + f[j - 1]*p
        f[0] *= 1 - p
    f *= far
@njit
def tri(x, w):
    s = 0
    for i in range(len(x)):
        t = min(max(w[i] - (G//2 - abs(x[i])), 0), 2*w[i])*((1 << 40)//w[i]) >> 32; s += t*t if t <= 256 else 2**17 - (512 - t)**2
    return s
@njit
def product(t0, out):
    c = 1 + np.random.permutation(255)[:48]; out[:] = 0
    for e in c:
        s = 2*np.random.randint(2) - 1
        for p in range(0, 1536, 256):
            for j in range(e): out[p + j] -= s*t0[p + 256 - e + j]
            for j in range(e, 256): out[p + j] += s*t0[p + j - e]
@njit
def pick(seed, idx, a, L, sa, sb, sw, m, ng, nk, wide2):
    """The chance that the hints fit at the pick, at the first fit candidate and at a pick among the worst nk."""
    np.random.seed(seed); x = a.astype(np.int64); dev, w = np.full(1280, sqrt(sa*sa + wide2*wide2)), np.full(1280, int(sqrt(6.0)*sa)); I = np.empty(5*m, np.int64)
    g = np.random.normal(0, 1, 1280); tie = np.random.random(1280)
    for r in range(5):
        k = np.empty(256)
        for p in range(256): b = idx[256*r + p]; k[p] = -(min(b, L - b) + tie[256*r + p])
        I[m*r:m*r + m] = 256*r + np.argsort(k)[:m]
    for p in I:
        v = x[256 + p] + int(g[p]*sqrt(sa*sa - sb*sb)); x[256 + p] = (v + G//2 - 1) % G - G//2 + 1; dev[p] = sqrt(sb*sb + wide2*wide2); w[p] = int(sqrt(6.0)*sb)
    near = I[np.argsort(-np.abs(x[256 + I] - 0.5))[:8]] + 256
    t0 = np.random.randint(-4095, 4097, 1536); ct = np.empty(1536, np.int64); fr, f0, ok, pr, found = np.zeros(56), np.zeros(56), np.zeros(ng), np.zeros(ng, np.int64), 0
    for n in range(256):
        if np.random.random() >= FIT: continue
        product(t0, ct); v = x + ct
        for b in range(8):
            if n >> b & 1: v[near[b]] -= G if x[near[b]] > 0 else -G
        hints(v[256:], dev, fr); cum = np.cumsum(fr); hints(v[:256], np.full(256, sqrt(sw*sw + wide2*wide2)), f0); pr[found] = tri(v[256:], w) + tri(v[:256], np.full(256, int(sqrt(6.0)*sw)))
        for j in range(56): ok[found] += f0[j]*cum[55 - j]
        found += 1
        if found == ng: order = np.argsort(pr, kind="mergesort"); return np.array([ok[order[:nk]].mean(), ok[0], ok[order[ng - nk:]].mean()])
    return np.array([0.0, ok[0], 0.0])
@njit
def box(u, s1):
    s = s1*sqrt(2.0); p = (1 - erfc(524092/s))**1024
    for v in u: p *= 1 - (erfc((524092 - v)/s) + erfc((524092 + v)/s))/2
    return p
def run(job):
    """For each row of a group, the values of each named index, and the number of indices that the tests on row 0 drop."""
    rows, seed, n = job; out = {o["number"]: ([], [0]) for o in rows}
    for t, (_, _, s, _, b, a, u) in enumerate(trials(rows[0], seed, n)):
        for o in rows*(s <= rows[0]["s0"]):
            if abs(u).max() >= 2**18 or tri(a[:256].astype(np.int64), np.full(256, isqrt(6*(o["t"]*2**40//o["bw"] + 2**28)))) > 8*2**17: out[o["number"]][1][0] += 1; continue
            k = key(o); h = np.mean([pick(1000*t + r, b, a, o["l"], wide(o, "ba"), wide(o, "bb"), wide(o, "bw"), o["m"], o["ng"], o["nk"], k[1]) for r in range(3)], 0)
            out[o["number"]][0].append([*h, box(u, hypot(wide(o, "b1"), k[0])), (a[:256]**2.).mean(), (u**2.).mean(), t])
    return out

if __name__ == "__main__":
    (rows, models), ok = read("_rime_levers_integers.json"), []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    groups = [[o for o in rows if o["l"] == L] for L in dict.fromkeys(o["l"] for o in rows)]; assert all(len({(o["d0"], o["cap"], o["s0"]) for o in g}) == 1 for g in groups)
    same = lambda d: all((s, list(u - turn(V0, e % 512))) == (lambda y, v: (v[(e + d) % 512], list(y)))(*off(g[0], base, high, e//512)) for g in groups for base, high, s, e, b, a, u in trials(g[0], 1, 2))
    check("the named index has the score and u_0 of Off and Places in two trials of each group; control seen to fail: the next index", same(0) and not same(1))
    base, high, s, *_ = next(trials(rows[0], 2, 1)); x = min(min(off(rows[0], base, high, b)[1]) for b in range(128)); check("in one trial all 65,536 exact scores have the least value %d, and the search gives %d" % (x, s), x == s)
    run((rows[:1], 0, 2))      # compiled before the workers start
    with Pool() as pool: admission(check, pool, rows, models); got = pool.map(run, [(g, 100 + s, TRIALS) for g in groups for s in range(RUNS)], 1)
    print("row: trials, named, dropped on row 0 | share named (error), less the margin | hints fit at the pick (error), at the first candidate, among the worst nk | z fits (error) | combined (error) | rest on row 0, u_0")
    err, runs = lambda v: v.std()/sqrt(len(v)), lambda o: [g[o["number"]] for g in got if o["number"] in g]
    def values(o, n):
        x = np.array([v for g in runs(o)[:n] for v in g[0]]); c = x[:, 0]*x[:, 3]; m = x.mean(0)
        return x, dict(named=round(len(x)/n/TRIALS - .005, 3), hints=round(m[0], 3), first=round(m[1], 3), box=round(m[3], 3), combined=round(c.mean() - err(c), 3), rest=round(sqrt(m[4]), -2), offset=round(sqrt(m[5]), -2))
    new, worse = [], []
    for o in rows:
        x, v = values(o, RUNS); m = x.mean(0); new.append(v); worse.append(m[1] - m[2]); joint = lambda y: err(np.array([y[x[:, 6] == t].mean() for t in range(TRIALS)]))
        print("  %d: %d, %d, %d | %.3f (%.3f), %.3f | %.4f (%.4f), %.4f, %.4f | %.4f (%.5f) | %.3f (%.4f) | %d, %d" % (o["number"], RUNS*TRIALS, len(x), sum(g[1][0] for g in runs(o)), len(x)/RUNS/TRIALS, sqrt(len(x)*(RUNS*TRIALS - len(x))/(RUNS*TRIALS)**3), v["named"], m[0], joint(x[:, 0]), m[1], m[2], m[3], joint(x[:, 3]), v["combined"], joint(x[:, 0]*x[:, 3]), v["rest"], v["offset"]))
    read_ = lambda n: all(m[k] == y for o, m in zip(rows, models) for k, y in values(o, n)[1].items())
    check("the check of the rows reads these values, at three digits; control seen to fail: the values of half of the trials", read_(RUNS) and not read_(RUNS//2))
    check("the pick raises the rate over the first candidate; control seen to fail: a pick among the worst nk lowers it", all(v["hints"] > v["first"] and w > 0 for o, v, w in zip(rows, new, worse) if o["nk"] < o["ng"]))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
