"""Fits one row of parameters for a group size, and prices it."""
import json
import os
import sys
from math import ceil, comb, exp, isqrt, log
from multiprocessing import Pool

import numpy as np
from scipy.stats import binom

from _keycheck import energy, key_statistics, nominal, weights
from _mldsa import SETS
from _renyi import Row, cost
from _steer import z_rate

ROUNDING = 5592406  # variance of dropping 13 bits
BUDGET = 1640  # bound on Lambda at order 4,096, so that exp(Lambda / a) < 2^0.58
MARGIN = 0.005  # taken off each fitted rate of combining


def hint_curve(name):
    """A smooth fit, on the logit scale, of the measured chance that hints fit."""
    pts = [(h, p, e) for s, h, p, e in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "_curves.json"))) if s == name and 0.02 < p < 0.995]
    h, p, e = map(np.array, zip(*pts))
    f = np.polynomial.Polynomial.fit(h, np.log(p / (1 - p)), 4, w=p * (1 - p) / e)
    return (lambda x: 1 / (1 + exp(-f(x)))), int(h.min()), int(h.max())


def up4(x):
    """x rounded up to four significant digits."""
    unit = 10 ** (len(str(int(x))) - 4)
    return ceil(x / unit) * unit


def attempts(form, p, t=1):
    """K for a chance p that one attempt signs: failure 1/256, twice the mean, or failure 1/2. The proof asks K > t."""
    k = round(2 / p) if form == "flags" else ceil((8 if form == "masked" else 1) * log(2) / -np.log1p(-p))
    return max(k, t + 1)


def price(form, row, k, c, bits=None):
    """Mean bytes and rounds for one signature at one honest party, with no framing and no message."""
    ps, t, m = row.ps, row.signers, exp(row.ln_m)
    z, all_flag = ps.n1 * 23 // 8, m**-t
    commit = ps.n2 * (bits or (10 if form == "flags" else (1023 * t).bit_length())) // 8 * k
    down = 96 + 67 + 64 * t + commit + 64 + 48 * t
    if form != "flags":
        fail = (1 - c * all_flag) ** k
        s = 1 / (1 - fail)
        return dict(k=k, fail=fail, offline=128 + commit, up=s * (128 + commit + 48 + ceil(k / 8) + z * k / m),
                    down=s * down, rounds=3 * s - 1)
    j = np.arange(min(k, 60) + 1)
    pmf, asked = binom.pmf(j, k, all_flag), np.minimum(j, 4)
    fail = float(pmf @ (1 - c) ** asked)
    s, reach = 1 / (1 - fail), 1 - pmf[0]
    return dict(k=k, fail=fail, offline=128 + commit, up=s * (128 + commit + 48 + ceil(k / 8) + z * float(pmf @ asked)),
                down=s * (down + reach * (64 + ceil(k / 8))), rounds=s * (3 + reach) - 1)


def least_m(form, row, c, log_qs):
    """Sets ell to the least value, and k with it, at which Lambda keeps the budget."""
    lo, hi = 0.05, 4.0
    for _ in range(24):
        mid = (lo + hi) / 2
        row.ell, row.k = mid * row.z, attempts(form, c * exp(-row.signers * mid), row.signers)
        lo, hi = (lo, mid) if cost(row, log_qs=log_qs, cells=512)["lam"] <= BUDGET else (mid, hi)
    for step in range(40):
        row.ell = up4(hi * (1 - 0.0003 * (20 - step)) * row.z)
        row.k = attempts(form, c * exp(-row.signers * row.ln_m), row.signers)
        if cost(row, log_qs=log_qs)["lam"] <= BUDGET:
            return row


def range_bits(ps, dist, t, n, signers=None):
    """nb: every coefficient of a scaled share of stock pieces lies in [-2^nb, 2^nb)."""
    if dist is not None:
        return 12
    return (4 * ps.eta * int(weights(t, n, signers)[0].sum())).bit_length()


def checks(ps, dist, t, n, keys, seed, rate, redraw, ratio, signers=None):
    """For each nu, nom and the bound o that whole keys (or single pieces, at a redraw) pass at this rate."""
    base, out = nominal(ps, dist, t, n, ratio, signers), []
    for scale in np.arange(1, 1.8, 0.05):
        s = key_statistics(ps, dist, t, n, base * scale, [16], min(keys, 500), seed, ratio, signers)[16]
        if np.isinf(s.max(axis=1)).mean() <= 0.002:
            break
    nom = up4(base * (scale + 0.05))
    nus = range(2 * round(10 * scale), 2 * round(16 * scale) + 1, 2)
    for nu, s in key_statistics(ps, dist, t, n, nom, nus, keys, seed + 1, ratio, signers).items():
        o = np.quantile(s.ravel() if redraw else s.max(axis=1), rate, method="higher")
        if np.isfinite(o):
            out.append((nom, nu, float(o)))
    return out


def best_row(ps, dist, t, n, ratio, found, form, log_qs, signers=None):
    """The row with the fewest attempts a signature, and its chance c that an accepted attempt combines."""
    (curve, lo, hi), best, s = hint_curve(ps.name), None, signers or t
    for hidden in range(lo, hi + 1, 125):
        v = (hidden**2 // s - ROUNDING) // 10**5 * 10**5
        hidden = isqrt(s * (v + ROUNDING))
        c = curve(hidden) * z_rate(ps, (ratio * v * s) ** 0.5) - MARGIN
        if not 0.4 < c < 0.98:
            continue
        for nom, nu, o in found:
            row = Row(ps, t, n, dist, 1, v, hidden, 1, nom, nu, -ceil(o * 1000) * 2**30 // 1000,
                      range_bits(ps, dist, t, n, signers), ratio, signers)
            if least_m(form, row, c, log_qs) and (best is None or s * row.ln_m - log(c) < best[0]):
                best = (s * row.ln_m - log(c), row, c)
    return best[1:]


def fit_row(name, t, n, signers=None, dist=None, keys=1000, form="flags", rate=0.987, ratio=None):
    """One row: set name, T of N, the size of signer sets (T unless given), and the piece's distribution (None for
    FIPS 204's, or the two variances of a Gaussian). Returns M, the rate c of combining, K and the row."""
    ps, ratio = SETS[name], ratio or (4 if name == 44 else 32)
    found = checks(ps, dist, t, n, keys, 1000 * name + 10 * t + n, rate, False, ratio, signers)
    row, c = best_row(ps, dist, t, n, ratio, found, form, 64, signers)
    return dict(signers=signers or t, m=exp(row.ln_m), c=float(c), line=row.line(), lam=cost(row)["lam"],
                **price(form, row, row.k, float(c)))


def fit(job, quiet=False):
    """One row, with the rates and prices that _rows.json holds for it."""
    name, dist, t, n, keys, rate, redraw, ratio, form = job
    ps, seed = SETS[name], 1000 * name + 10 * t + n
    found = checks(ps, dist, t, n, keys, seed, rate, redraw, ratio)
    row, c = best_row(ps, dist, t, n, ratio, found, form, 64)
    fresh = key_statistics(ps, dist, t, n, row.nom, [row.nu], keys, seed + 10**6, ratio)[row.nu]
    small = attempts("flags", c * exp(-t * row.ln_m), t)
    out = dict(set=name, dist=dist, t=t, n=n, form=form, redraw=redraw, ratio=ratio, line=row.line(), c=c,
               keys=keys, passed=int((fresh.max(axis=1) <= row.o).sum()), share_pass=float((fresh <= row.o).mean()),
               b0=row.b0, ln_m=row.ln_m, energy=energy(t, n) / row.d**2, **cost(row),
               flags=price("flags", row, small, c))
    if form == "masked":
        out.update(masked=price(form, row, row.k, c), masked10=price(form, row, row.k, c, 10))
        for log_qs, f in ((50, "half"), (50, "masked"), (32, "masked")):
            r, x = best_row(ps, dist, t, n, ratio, found, f, log_qs)
            out["%s%d" % (f, log_qs)] = dict(price(f, r, r.k, x), line=r.line(), ln_m=r.ln_m, c=x)
    if not quiet:
        print(json.dumps(out), flush=True)
    return out

