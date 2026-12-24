#!/usr/bin/env python3
"""The least count of signatures at which the polytope of one polynomial lies in the open cube of radius r about t0.
Radius 1 leaves t0 as the only integer point; radius 1/2 makes every feasible point round to t0.
It prints that count for both radii, in steps of STEP from START, from the rows of slack at most SLACK.
Input: the rows near their bound that the example measure of the crate t0-recovery writes, each turned so that <g, d> >= -slack.
For each coordinate k and sign e it solves the dual program min <slack, w> with sum w_i g_i = -e X^k, w >= 0.
Usage: cube.py FILE POLYNOMIAL [START STEP SLACK]"""
import sys, time
import numpy as np, highspy

rec = np.dtype([("poly", "u1"), ("slack", "u1"), ("n", "<u4"), ("at", "u1", 49), ("sign", "i1", 49)])
rows = np.fromfile(sys.argv[1], rec)
poly = int(sys.argv[2])
start, step, cap = (int(a) for a in sys.argv[3:6]) if len(sys.argv) > 3 else (65536, 4096, 24)
rows = rows[(rows["poly"] == poly) & (rows["slack"] <= cap)]
h = highspy.Highs()
h.setOptionValue("output_flag", False)
h.setOptionValue("threads", 1)
h.setOptionValue("presolve", "off")
for k in range(256):
    h.addRow(0.0, 0.0, 0, np.array([], np.int32), np.array([]))
done = 0


def grow(n):
    global done
    new = rows[done:np.searchsorted(rows["n"], n, "right")]
    m = len(new)
    if m:
        h.addCols(m, new["slack"].astype(float), np.zeros(m), np.full(m, highspy.kHighsInf), 49 * m,
                  np.arange(m, dtype=np.int32) * 49, new["at"].astype(np.int32).ravel(), new["sign"].astype(float).ravel())
    done += m


def reach(k, e):
    h.changeRowBounds(k, -e, -e)
    h.run()
    ok = h.getModelStatus() == highspy.HighsModelStatus.kOptimal
    value = h.getInfo().objective_function_value if ok else np.inf
    h.changeRowBounds(k, 0.0, 0.0)
    return value


n, clock, last = start, time.time(), int(rows["n"][-1])
grow(n)
for radius in (1.0, 0.5):
    for k in range(256):
        for e in (1.0, -1.0):
            while reach(k, e) >= radius - 1e-7:
                if n > last:
                    sys.exit(f"poly {poly} radius {radius}: not reached")
                n += step
                grow(n)
    print(f"poly {poly} radius {radius} signatures {n} rows {done} seconds {time.time() - clock:.0f}", flush=True)
