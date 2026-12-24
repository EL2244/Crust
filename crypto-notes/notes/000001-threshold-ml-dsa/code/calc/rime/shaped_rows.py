"""The rows of shaped Rime: Lambda by a second program, the proof's conditions, the samplers and the costs.

Run: python3 shaped_rows.py   (about five minutes on eight cores). _shaped.py fits the rows.
"""
import json
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from mpmath import mp, mpf, e, exp, log, sqrt

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "rime/reference"))
import core
import sampler
import shaped
from _fit import price
from _shaped import Shaped, cost, statistics
from _table import control, row as plain
from suites import BOUND, SUITES, params, suite_of

mp.prec = 200
ROWS = json.load(open(HERE / "_rows_shaped.json"))


def lam(P, spoil=0):
    """The loss Lambda from the parameters of the reference, in 200-bit arithmetic."""
    k, b2, lnm, mean, worst = P.shape
    V, Z, nom, tau, n, T, a = P.places[0].V, P.places[0].Z, P.places[0].nom, P.dsa.tau, P.n1 + P.n2, P.T, 4096
    es, d0, p, top = (1 + mpf(2)**-110) / (1 - mpf(2)**-110) * (1 + mpf(2)**-300), mpf(2)**-57.5, 1 + mpf(1) / 256, mpf(1) / 32
    lnM = mpf(lnm) / 2**30 - spoil
    M, h0, k1 = exp(lnM), mpf(2 * nom) / Z, k / p
    kh = (1 + k * (1 - mpf(2)**-10)) * b2 * h0
    fix = tau * mpf(k * (k + 1)) / 2 * (1 + mpf(2)**-15) * h0 / (1 + kh) + 128 * ((k + 1) * b2 * h0 - log(1 + kh)) + mpf("0.01")
    eta, w0 = 257 * k1**2 / (4 * V), (1 + top) * sqrt(tau * top / b2) + mpf("0.01")
    D = exp(k1 * n / (2 * V)) * ((1 - 17 * (1 + top)**2 * eta / 16)**(-n // 2) * exp(17 * eta * w0**2) * (1 - 34 * eta * top)**-128)**(mpf(1) / 257)
    D = D if P.L > 1 else 1
    assert k <= 400 and b2 >= 12 and k * (k + 1) <= 8000 * b2 and D <= exp(0.3) and 2**62 <= Z << shaped.shift(P) < 2**63
    assert 1 + k * top <= mpf(V) / {65: 1183, 87: 941}[P.suite.level]**2
    b = lambda budget: es**2 * D * exp((fix + mpf(budget) / 2**30 + mpf("1e-5") - k * lnM) / p)
    clip = b(worst) / (e * k1) + es * M * d0
    flag = 3 * mpf(2)**-110 + es * clip
    g_flag = a**2 * flag**2 / (2 * (M - 1)) * exp(a * flag * max(1, 1 / (M - 1)))
    rel = lambda x: exp(2 * a * clip) * (a * x * (1 / (e * k1) + d0) + 8 * a**2 * d0**2 * M**2)
    total = (1 + mpf(2)**-74)**8 * 2**64 * P.K * (max(h * M**-h for h in range(1, T + 1)) * exp(256 * T * rel(b(worst))) * rel(8 * b(mean)) + T * (g_flag + a * (es - 1)))
    return float(total), float(M), float(log(clip, 2)), float(log(g_flag, 2)), float(log(D))


def agree(job):
    """On fresh shares the integer check and the check in floating point give the same answer."""
    r, seed = job
    row, rng = Shaped(r["set"], r["line"]), np.random.default_rng(seed)
    P = params(suite_of(SUITES["shaped-%d" % r["set"]].byte + BOUND), row.t, row.n)
    theta, same, kept = np.pi * (2 * np.arange(128) + 1) / 256, 0, 0
    for scale in (0, 0, 1, 2):  # a few coefficients are pushed to the bound, so that both answers occur
        pieces = {U: rng.integers(-P.dsa.eta, P.dsa.eta + 1, P.n1 + P.n2) for U in core.held(P, 1)}
        for x in pieces.values():
            x[P.n1:P.n1 + 40 * scale] = P.dsa.eta
        s = core.share(P, pieces, 1, list(range(1, row.t + 1)))
        g = shaped.gram_of(P, s).astype(float)
        a, w = statistics(row, (g[0] + 2 * g[1:128] @ np.cos(np.outer(np.arange(1, 128), theta)))[None])
        exact = shaped.key_check(P, P.places[0], s)
        same, kept = same + (exact == bool(a[0] <= row.mean / 2**30 and w[0] <= row.worst / 2**30)), kept + exact
    return same, kept


if __name__ == "__main__":
    print("set T N | K, K flags | M (base form) | order, b2 | log2 clip, flag | ln D | Lambda | keys passing | kB masked (base form) | kB flags (base form)")
    worst = {65: 0, 87: 0}
    for r in ROWS:
        row = Shaped(r["set"], r["line"])
        P, old = params(suite_of(SUITES["shaped-%d" % r["set"]].byte + BOUND), row.t, row.n), plain("STOCK_%d" % r["set"], row.t, row.n)
        total, M, clip, flag, lnD = lam(P)
        assert total <= 1635 and abs(total / cost(row, row.k)["lam"] - 1) < 1e-6
        extra, worst[r["set"]] = 80 * (row.t - 1), max(worst[r["set"]], 1.51 * M / (M - 1))
        up = [price(f, row, k, r["c"], 10) for f, k in (("masked", row.k), ("flags", row.kf))]
        up = [(x["up"] + extra / (1 - x["fail"])) / 1000 for x in up]
        print(f"{r['set']} {row.t} {row.n} | {row.k}, {row.kf} | {M:.3f} ({old.M:.3f}) | {row.order}, {row.b2} | {clip:.1f}, {flag:.1f} | {lnD:.2f} | {total:.0f} | "
              f"{r['passed']}/{r['keys']} | {up[0]:.0f} ({old.session('masked')[2] / 1000:.0f}) | {up[1]:.0f} ({old.session('flags')[2] / 1000:.0f})")
    print("factor of the released win on SelfTargetMSIS:", {k: round(v, 2) for k, v in worst.items()})
    control("a rejection constant 1% lower breaks the budget", lam(P, 0.01)[0] > 1635)
    with Pool(8) as pool:
        same, kept = np.sum(pool.map(agree, [(r, i) for i, r in enumerate(ROWS)]), axis=0)
        print(f"integer and floating key checks agree on {same} of {4 * len(ROWS)} shares, of which {kept} pass")
        assert same == 4 * len(ROWS) and 0 < kept < same
        variances = sorted({v for r in ROWS for v in (r["line"][4], 32 * r["line"][4], r["line"][9])})
        found = pool.starmap(sampler.divergence, [(v, 1) for v in variances])
    top = max(float(log(d, 2)) for d, _ in found)
    print(f"largest divergence of order 2^14 over {len(variances)} variances: 2^{top:.2f}")
    assert top < -92.43
