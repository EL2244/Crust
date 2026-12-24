"""The rates at which hints fit in the cost model of _ramp.py, against the steering that the ramp and the all-live signer run.

Run: python3 ramp_hints.py   (needs numba; about two minutes on four cores)

The seven rates PLAIN of _ramp.py, which capped_joint.py also holds, come from a model of the steering (steered_hints.py), on 480 attempts each and at Rime's
bound 2,048 for the filter on challenges. The ramp and the all-live signer steer by section 7 of specs/rime.md with the bound 1,250. Section 1 runs that steering
(rime/_steer.py) on the same 128 keys and 2,048 attempts at both bounds, and gives the rates NARROW on which _ramp.py prices.
Keys and sums are uniform, and the hidden noise is normal. Section 2 holds the rates
against the shares that the crate all-live measures, and section 3 prices rows of Table 2 of proofs/rime-wider.md on them.
"""
import importlib
import re
import sys
from math import log, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _ramp

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "rime"), str(HERE.parent / "all-live")]
steer, PS = importlib.import_module("_steer"), importlib.import_module("_mldsa").SETS[65]
PARTS, KEYS = 16, 8
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def part(job):
    """The mean rate for each key, over its 16 attempts."""
    width, bound, seed = job
    steer.FILTER[65] = bound
    return steer.hint_rate(PS, width, 16 * KEYS, seed).reshape(KEYS, 16).mean(1)


def fitted(rates): return np.polyfit([s / 1e4 for s in rates], [log(p / (1 - p)) for p in rates.values()], 3)
def at(fit, width): return 1 / (1 + np.exp(-np.polyval(fit, width / 1e4)))
def error(x): return x.std(ddof=1) / sqrt(len(x))


if __name__ == "__main__":
    jobs = [(w, b, 1000 * s + w // 500) for w in _ramp.PLAIN for b in (2048, 1250) for s in range(PARTS)] + [(22000, 900, s) for s in range(2)]
    with Pool(4) as pool:
        done = dict(zip(jobs, pool.map(part, jobs, 1)))
    runs = {(w, b): np.concatenate([x for j, x in done.items() if j[:2] == (w, b)]) for w, b, _ in jobs}
    print("1. width | rate of the model | steering at 2,048, error | at 1,250, error | the model over the rate at 1,250")
    for w, p in _ramp.PLAIN.items():
        a, b = runs[w, 2048], runs[w, 1250]
        print("%d | %.4f | %.4f, %.4f | %.4f, %.4f | %.3f" % (w, p, a.mean(), error(a), b.mean(), error(b), p / b.mean()))
    apart = lambda w, b: (_ramp.PLAIN[w] - runs[w, b].mean()) / (error(runs[w, b]) * sqrt(1 + 16 * KEYS * PARTS / 480))      # the error of the model is scaled from its 480 attempts
    check("the model lies %.1f to %.1f joint errors from the steering at 2,048, and under it from 22,000 on" % tuple(f(apart(w, 2048) for w in _ramp.PLAIN) for f in (min, max)),
          all(abs(apart(w, 2048)) < 3 for w in _ramp.PLAIN) and all(apart(w, 2048) < 0 for w in _ramp.PLAIN if w >= 22000))
    check("control: from 22,000 on it lies over the steering at 1,250 by more than three joint errors", all(apart(w, 1250) > 3 for w in _ramp.PLAIN if w >= 22000))
    check("control: at a bound of 900 many attempts have no challenge, and the rate at 22,000 falls to %.2f" % runs[22000, 900].mean(), runs[22000, 900].mean() < 0.7)
    check("the table NARROW of _ramp.py holds the rates at 1,250", all(round(runs[w, 1250].mean(), 4) == p for w, p in _ramp.NARROW.items()))
    model, wide, run = _ramp.WIDE, *(fitted({w: runs[w, b].mean() for w in _ramp.PLAIN}) for b in (2048, 1250))

    print("2. row of the all-live signer | hid | share of 4,000 sums that fit the format in the crate, error | the model | the steering at 2,048 | at 1,250")
    off = []
    for r in importlib.import_module("_rows").rows():
        seen, box = r["fit"] / 4000, steer.z_rate(PS, sqrt(32 * r["V"] * r["n"]))
        off.append([at(f, r["hidden"]) * box / seen - 1 for f in (model, wide, run)])
        print("%s %d of %d | %d | %.3f, %.3f | %.3f | %.3f | %.3f" % (r["kind"], r["t"], r["n"], r["hidden"], seen, sqrt(seen * (1 - seen) / 4000), *(at(f, r["hidden"]) * box for f in (model, wide, run))))
    mean = 100 * np.mean(off, 0)
    check("in the mean of the nine rows the model reads %.1f%% high, the steering at 2,048 %.1f%% and at 1,250 %.1f%%" % tuple(mean), abs(mean[2]) < 1 < min(mean[:2]))

    print("3. row | attempts on the model; on the steering at 2,048; at 1,250 | change to 1,250 from the model; from 2,048, %")
    energy = {(int(t), int(n)): float(e) for t, n, e in re.findall(r"(\d+) of (\d+), f = \d+, sizes \[2, 3\]: e ([\d.]+)", (HERE / "rime_wider_ramp.out").read_text())}
    for t, n, B, slope in ((7, 10, .0414, 6.0), (9, 13, .0415, 5.625), (13, 19, .0419, 5.1875), (17, 25, .0427, 4.9375)):      # Table 2
        x = []
        for f in (model, wide, run):
            _ramp.FIT = f
            x.append(_ramp.price(n, t, energy[t, n], slope, table=B, one_piece=False)[0])
        print("ramp, %d of %d | %.1f; %.1f; %.1f | %+.1f; %+.1f" % (t, n, *x, *(100 * x[2] / y - 100 for y in x[:2])))
    sys.exit(1 if bad else 0)
