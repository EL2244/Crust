"""The sweep of slopes behind _term_rivals_slopes.json, from which the searches of _term_signer.py and term_rivals.py read the error of a table (ideas/test-split/joint-term.md).

Run: python3 term_rivals_slopes.py [--write]   (about two minutes on four cores; it needs g++ and the 80-bit long double of x86; --write stores the file again)
For 8 shifts B and 14 dampings v, _term_rivals_sweep.cpp solves tables with a ratio capped at 1.2 and prints the damped second moment that each reaches at slopes a quarter apart. The file holds,
for each B and v, the slope at which the error falls to 2^-84, 2^-82, ..., 2^-8, in thousandths. It joins solved slopes by straight lines, and starts at the slope -B/2, where a table that
accepts all has the error exp(v B^2) - 1. Each solved point is the error of a true table, so it lies over the least error. Under the last solved point the file goes on at 0.075 for each bit, which is an assumption. A second solver in double precision checks errors down to 2^-50.
"""
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from math import log, log2
from multiprocessing import Pool

import numpy as np
from scipy.optimize import brentq

from _capped_noise import Table
from _term_signer import chi2, here, solve

BB, VV, LL = (.015, .04, .07, .1, .14, .19, .25, .32), (.035, .05, .07, .09, .115, .145, .18, .22, .27, .33, .4, .5, .65, .8), np.arange(-84, -7, 2.0)
STORE, ok = here/"_term_rivals_slopes.json", []
def check(name, x): ok.append(bool(x)); print("ok  " if x else "FAIL", name, flush=True)
def sweep(points):
    """For each (B, v, cap) the pairs (slope, log2 of the error), by rising slope."""
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(4) as pool:
        subprocess.run(["g++", "-O2", "-w", str(here/"_term_rivals_sweep.cpp"), "-o", d + "/sweep"], check=True)
        run = lambda x: subprocess.run([d + "/sweep"], input="%r %r %r\n" % x, capture_output=True, text=True, check=True).stdout
        return [sorted(tuple(map(float, y.split()[2:])) for y in t.splitlines()) for t in pool.map(run, points)]
def slopes(b, v, p):
    """The slope at each error of LL, and the least error that a solved table reaches."""
    k, l = np.array([-b/2] + [x[0] for x in p]), np.minimum.accumulate([log2(np.expm1(v*b*b))] + [x[1] for x in p])
    return np.where(LL < l[-1], k[-1] + (l[-1] - LL)*0.075, np.interp(LL, l[::-1], k[::-1])), l[-1]
def text(A): return '{"B":%s,"v":%s,"slope":[\n' % (json.dumps(BB), json.dumps(VV)) + ",\n".join("[" + ",".join(json.dumps([int(round(1e3*x)) for x in r], separators=(",", ":")) for r in a) + "]" for a in A) + "\n]}\n"

P = sweep([(b, v, 1.2) for b in BB for v in VV]); S = [slopes(b, v, P[i*len(VV) + j]) for i, b in enumerate(BB) for j, v in enumerate(VV)]; A = np.array([s[0] for s in S]).reshape(len(BB), len(VV), -1); low = np.array([s[1] for s in S]).reshape(len(BB), -1)
if "--write" in sys.argv: STORE.write_text(text(A))
old = np.array(json.loads(STORE.read_text())["slope"])
print("%d tables solved at %d pairs (B, v)" % (sum(map(len, P)), len(P)))
print("log2 of the least error that a solved table reaches; columns v = " + ", ".join("%g" % v for v in VV))
for b, r in zip(BB, low): print("  B = %g: " % b + ", ".join("%.0f" % x for x in r))
print("%d of the %d entries lie under the last solved point, and %d of them at errors over 2^-64" % ((LL < low[..., None]).sum(), A.size, ((LL < low[..., None]) & (LL > -64)).sum()))
check("the sweep gives the stored file, byte for byte", text(A) == STORE.read_text())
few = [(.1, .22), (.07, .4), (.19, .145)]; far = lambda cap, f: min(np.abs(1e3*slopes(b, v, p)[0] - old[BB.index(b), VV.index(v)])[10:30].mean() for (b, v), p in zip(few, sweep([(b, f*v, cap) for b, v in few])))
check("control seen to fail: at a damping a tenth higher, or at a cap of 1.01, three columns move by %.0f and %.0f thousandths or more in the mean" % (x := (far(1.2, 1.1), far(1.01, 1))), min(x) > 50)
def second(j):
    """At a drawn shift, damping and error: log2 of the error as the search reads it, there and at four fifths of the damping, less that of a table from a second solver (bounded least squares, the error by quadrature)."""
    b, v, e = j; lm = brentq(lambda x: chi2(b, v, x)[0] - e, 0, 9*b + b*b/2); y = log2(Table(solve(b, v, lm)[0], b).chi2(v)); return e - y, float(chi2(b, .8*v, lm)[0]) - y
rng = np.random.default_rng(1)
with Pool(4) as pool: gap, off = np.array(pool.map(second, zip(np.exp(rng.uniform(log(.02), log(.3), 40)), np.exp(rng.uniform(log(.05), log(.6), 40)), rng.uniform(-50, -22, 40)))).T
print("40 drawn points, with B from 0.02 to 0.3, v from 0.05 to 0.6 and errors from 2^-50 to 2^-22: the search reads errors from %.1f bits under to %.1f over a second solver, %.1f over in the median, and over a bit under at %d points" % (-gap.min(), gap.max(), np.median(gap), (gap < -1).sum()))
check("the median lies within a bit and no point two bits under; control seen to fail: read at four fifths of the damping the median lies %.1f bits under" % -np.median(off), abs(np.median(gap)) < 1 < -np.median(off) and gap.min() > -2)
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
