#!/usr/bin/env python3
# python3 calc/seeds/vote_redraw.py
# The share of short keys that pass test 1 of the redraw, at each rank
# that is a multiple of 256 from 2,048 to 11,264, and what follows for the rows of vote_costs.out.  About five minutes on four cores.
"""A key of rank n has n/d components in Z[X]/(X^d + 1).  S_k sums |sigma_k|^2 over them, and the test is
max_k S_k <= v n (1 + C/sqrt(n/d)), with C = 4 and v the variance of a coefficient.  The main form has d = 64 and uniform ternary keys.
Two side rows of vote_costs.py take d = 128, or coefficients that are nonzero with chance 1/4, here independently.
The rates are sampled on ideal coins.  A drawn key serves all ranks through its first n coefficients, so each rate is
unbiased and the rates of near ranks are correlated.  Ranks up to 4,096 lie near the levels that are tested, and take more keys.
The ranks of the rows are read from vote_costs.out and vote_keygen_costs.out.
The redraw allows test 2 a failure of 0.4 %, so p is the rate of test 1 less 0.004 (test 3 fails with 2^-135 at most)."""
import sys, os, re
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != HERE]  # numbers.py beside this file would hide the standard module
import numpy as np
from math import cos, isqrt, log2, pi, sqrt
from multiprocessing import Pool
sys.path.insert(0, HERE)
from vote_norms import flat_S
STEP, LOW, TOP, BATCH, CONSTS = 256, 2048, 11264, 256, (4.0, 3.3)
RANKS = range(LOW, TOP + 1, STEP)
FORMS = {"ternary": (64, 2/3, ((TOP, 2**20), (4096, 2**22))), "degree 128": (128, 2/3, ((TOP, 2**18),)), "a quarter nonzero": (64, 1/4, ((TOP, 2**18),))}  # degree, variance, (largest rank, keys)
def draw(rng, keys, n, v):
    if v == 2/3: return rng.integers(-1, 2, (keys, n), dtype=np.int8)
    x = rng.integers(0, 8, (keys, n), dtype=np.int8); return (x == 0).astype(np.int8) - (x == 1)
def sums(u, d):
    """S_k for the d/2 pairs of embeddings, on the first 256, 512, ... coefficients of each key."""
    a = pi*np.outer(np.arange(d), 2*np.arange(d//2) + 1)/d
    y = u.reshape(-1, d).astype(np.float64) @ np.hstack([np.cos(a), np.sin(a)])
    return (y*y).reshape(len(u), -1, 2*STEP//d, d//2).sum(axis=2).cumsum(axis=1)
bound = lambda n, d, v, c: v*n*(1 + c/np.sqrt(n/d))
def batch(job):
    form, last, i = job; d, v, _ = FORMS[form]
    top = sums(draw(np.random.default_rng([d, round(12*v), i] + [last]*(last < TOP)), BATCH, last, v), d).max(axis=2)
    n = STEP*np.arange(1, last//STEP + 1)
    return np.array([(top > bound(n, d, v, c)).sum(axis=0) for c in CONSTS])
def heights(u):
    """The test in integers."""
    a = u.reshape(len(u), -1, 64).astype(np.int64); ext = np.concatenate([a, -a], axis=2); n = u.shape[1]
    r = np.stack([(a*ext[:, :, s:s+64]).sum(axis=(1, 2)) for s in range(32)], axis=1)
    C = np.array([[2**40 + 31 if s == 0 else 2*round(2**40*cos(pi*(2*k+1)*s/64)) for k in range(32)] for s in range(32)])
    return (r @ C).max(axis=1) <= ((n << 41) + isqrt(n << 92))//3
def rows():
    out, title = {}, None
    for line in open(os.path.join(HERE, "vote_costs.out")):
        if line.startswith("block size"): title = ", ".join(x.strip() for x in line.split("|")[:2])
        elif m := re.search(r"'N': (\d+),.*'n_r': (\d+),", line): out.setdefault(title, []).append((int(m[1]), int(m[2])))
    for line in open(os.path.join(HERE, "vote_keygen_costs.out")):
        if line.startswith("== block size"): title = line.split("== ")[1].strip() + " plus the guessing loss, adaptive secrecy"
        elif m := re.match(r"(\d+) .*'adaptive_rank': \((\d+), (\d+)\)", line): out.setdefault(title, []).append((int(m[1]), min(int(m[2]), int(m[3]))))
    return out
if __name__ == "__main__":
    u = draw(np.random.default_rng(1), 4000, 2048, 2/3); top = sums(u, 64)[:, -1].max(axis=1)
    assert np.allclose(top, flat_S(u.reshape(4000, 32, 64).astype(np.float64)).max(axis=1), rtol=1e-12)
    real = top <= bound(2048, 64, 2/3, 4.0); whole = heights(u)
    print("control: of 4,000 keys of rank 2,048, %d pass in reals, %d in integers, and %d verdicts differ; against the bound of rank 1,792 %d would pass"
          % (real.sum(), whole.sum(), (real != whole).sum(), (top <= bound(1792, 64, 2/3, 4.0)).sum()))
    assert (real == whole).all() and not real.all()
    rate = {}
    with Pool(4) as pool:
        for form, (d, v, runs) in FORMS.items():
            done = [(last, keys, sum(pool.imap(batch, [(form, last, i) for i in range(keys//BATCH)], 8))) for last, keys in runs]
            print("%s, degree %d: rank, keys, keys that fail at C = 4, share that passes in percent with its standard error, the same at C = 3.3" % (form, d))
            for n in RANKS:
                keys = sum(k for last, k, _ in done if n <= last); bad = sum(b[:, n//STEP - 1] for last, _, b in done if n <= last)
                x, y = (bad/keys).tolist(); rate[form, n] = (1 - x, sqrt(x*(1 - x)/keys), 1 - y)
                print("  %6d %8d %6d %.3f +- %.3f %6d %.2f +- %.2f" % (n, keys, bad[0], 100*(1 - x), 100*rate[form, n][1], bad[1], 100*(1 - y), 100*sqrt(y*(1 - y)/keys)), flush=True)
    main = {n: rate["ternary", n] for n in RANKS}
    first = lambda level: min(n for n in RANKS if all(main[m][0] - 4*main[m][1] >= level for m in RANKS if m >= n))
    print("least rank from which the rate less four standard errors stays at 99.0 %%: %d; at 99.4 %%, which gives p >= 0.99: %d" % (first(0.99), first(0.994)))
    print("rows at 25, 37, 64, 100 parties: ranks; least and largest rate; least p; bits of p^-N (0.99^-N has %s)" % " ".join("%.2f" % (-N*log2(0.99)) for N in (25, 37, 64, 100)))
    for title, rs in rows().items():
        p = lambda n: main[n][0] - 0.004
        print("  %s: %s; %.2f to %.2f %%; %.4f; %s" % (title, " ".join(str(n) for _, n in rs), 100*min(main[n][0] for _, n in rs), 100*max(main[n][0] for _, n in rs),
              min(p(n) for _, n in rs), " ".join("%.2f" % (-N*log2(p(n))) for N, n in rs)))
    assert first(0.994) <= 4096                                     # the least rank of the main sets, block size 430 at 2^-40 a label
    assert all(main[n][2] < 0.99 for n in RANKS)                    # control: the constant 3.3 is seen to miss 99 %
