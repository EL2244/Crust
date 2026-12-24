"""Rime's key check on rests with one stage: the bound on the moment against sampled moments, the bounds that all rests pass, and the time of one rest.

Run: python3 corner_one_stage_check.py [--all [--new]]
Bounds are stored in _corner_one_stage_moment.json (--all computes them again, in about half an hour on two cores). Rests have normal coefficients, and the squared shift has mean 1 over keys and challenges.
"""
import json
import sys
from multiprocessing import Pool
from pathlib import Path
from time import process_time

import numpy as np

import _corner_one_stage_moment as M
import _rime_earned as RE

STORE, ok = Path(__file__).resolve().parent/"_corner_one_stage_moment.json", []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
JOBS = [(87, w, .2, c) for w in (.09, .115, .14) for c in (14, 16, 18, 20, 22, 24, 28)] + [(65, w, .2, c) for w in (.22, .31, .36) for c in (14, 16, 18, 20, 22, 24, 28)]
if __name__ == "__main__":
    if "--all" in sys.argv:
        old = json.loads(STORE.read_text()) if "--new" in sys.argv else {}; new = [j for j in JOBS if "|".join(map(str, j)) not in old]
        with Pool(2) as p: old.update(zip(("|".join(map(str, j)) for j in new), p.map(M.table, new, 1)))
        STORE.write_text(json.dumps({k: old[k] for k in ("|".join(map(str, j)) for j in JOBS)}).replace("], ", "],\n")); sys.exit(0)
    S = json.loads(STORE.read_text()); print("format, share of the first part, weight of row 0, tilt: bounds Omega_0 that a rest passes but with the chances 10^-1 to 10^-10 (- where some e_i passes 8 or a root passes the cap of 6)")
    for k, v in S.items(): print("  %s:" % k, *["%.2f" % x if x < 99 else "-" for x in v[::4]])
    rng = np.random.default_rng(1)
    for fm, w1 in ((87, .09), (65, .36)):
        w, t = M.weights(fm, w1, .2), RE.F[fm]["tau"] - 1; s = np.concatenate([M.form(rng.normal(size=(3000, len(w), 256)), w) for _ in range(4)])
        c = np.zeros((100000, 256)); np.put_along_axis(c, 1 + np.argsort(rng.random((100000, 255)), axis=1)[:, :t], rng.choice([-1., 1.], (100000, t)), axis=1); x = abs(np.fft.fft(c*M.TW))**2 @ s[:8].T/256
        t0 = process_time(); m = M.moment(s, t, 24)[0]; print("format %d: %.2f ms for the recursion on one rest" % (fm, 1e3*(process_time() - t0)/12000), file=sys.stderr)
        seen = np.log(np.exp(24*x).mean(0)); check("format %d, tilt 24: the bound lies %.2f to %.2f over the logarithm of the sampled moment on eight rests" % (fm, (m[:8] - seen).min(), (m[:8] - seen).max()), (m[:8] > seen).all())
        check("control seen to fail: with no Omega the bound lies under it", (24*t*s[:8].mean(-1) < seen).all())
        q, at = np.quantile(m, [.9, .99]), S["%d|%s|0.2|24" % (fm, w1)][:5:4]; check("control: plain sampling gives %.2f and %.2f for the first two bounds (%.2f, %.2f)" % (*q, *at), abs(q - at).max() < .1)
        check("each sampled shift lies under the number of terms times the highest root", (x <= t*s[:8].max(-1)).all())
    a, b = rng.random((4096, 128), np.float32), rng.random((128, 16384), np.float32); t0 = process_time(); [(a @ b > .3*128).sum() for _ in range(5)]; print("%.1f ns for a pair of a rest and a sample, as a product of matrices with one comparison" % (1e9*(process_time() - t0)/5/4096/16384), file=sys.stderr)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
