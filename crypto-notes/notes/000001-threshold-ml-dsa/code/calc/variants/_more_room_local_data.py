"""Makes _more_room_local.json, the slow inputs of more_room_local.py (about twenty minutes on one core).

Run: python3 _more_room_local_data.py PART ...   with PART among widths, curve, keys, live, steer, tables
"""
import importlib.util
import json
import os
import sys
from math import ceil, comb, exp, isqrt, log, log2, sqrt

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_more_room_local.json")
RATIOS = [2 / 3, 1, 4 / 3, 3 / 2, 2, 3, 24, 32]
NUS = [30, 34, 38]


def module(family, name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, "..", family, name + ".py"))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


mldsa, keycheck, steer, renyi = (module("rime", n) for n in ("_mldsa", "_keycheck", "_steer", "_renyi"))
PS = mldsa.SETS[65]
tag = lambda r: "%.4f" % r


def widths():
    """The least smoothing width at each ratio whose bound is that of Rime's proof at ratio 32."""
    goal, out = renyi.log2_dual_mean(PS, 1183, 32), {}
    for r in RATIOS:
        guess = 1183 * (32 / r) ** (5 / 22)
        lo, hi = 0.97 * guess, 1.05 * guess
        while hi - lo > 2:
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if renyi.log2_dual_mean(PS, mid, r) <= goal else (mid, hi)
        out[tag(r)] = ceil(hi) if r != 32 else 1183
        print(r, out[tag(r)], goal, flush=True)
    return out


def curve():
    """Pairs (rho2, rho1) at the core-SVP price of a stock key, and the prices of the keys that the designs use."""
    cs, lq = module("margins", "_coresvp"), log2(8380417)
    price = lambda r1, r2: min(v["bits"] for v in cs.lwe(1280, lq, [(r1, 1280), (r2, 1536)], "classical").values())
    goal, out = price(sqrt(20 / 3), sqrt(20 / 3)), []
    for r2 in (1.2, 1.41, 1.7, 2.0, 2.3, sqrt(20 / 3), 2.9, 3.3, 4.0):
        lo, hi = 1.0, 10.0
        for _ in range(11):
            mid = sqrt(lo * hi)
            lo, hi = (lo, mid) if price(mid, r2) >= goal - 1e-9 else (mid, hi)
        out.append([r2, hi])
        print(out[-1], goal, flush=True)
    return dict(goal=goal, points=out, prices=[[a, b, price(a, b)] for a, b in ((7.2, 1.475), (7.04, 1.403), (7.04, 1.452))])


def second_test(xi, nom):
    x = xi / nom
    m = x.mean(axis=1)
    e0, cap = keycheck.E0_CAP[65]
    return (e0 * ((x - m[:, None]) ** 2).mean(axis=1) < (cap - 49 * m) ** 2) & (49 * m < cap)


def keys():
    """nom, and for each tilt the bound o that whole keys pass at the rate 0.987, as Rime's fitter finds them."""
    out = {}
    for r in RATIOS:
        for t, n, count in ((2, 3, 400), (3, 5, 150), (1, 1, 6000)):
            rng = np.random.default_rng(100 * t + n)
            w = keycheck.weights(t, n) if n > 1 else np.array([[1]])
            pieces = comb(n, t - 1) if n > 1 else 1
            xi = np.concatenate([keycheck.spectra(PS, keycheck.draw(PS, None, pieces, rng), w, r) for _ in range(count)])
            base = 49 * int((w[0] ** 2).sum()) * (20 / 3) * (1280 + r * 1536)
            most = 0.002 if n > 1 else 0.002 / 8
            scale = next(s for s in np.arange(0.9, 1.8, 0.05) if 1 - second_test(xi, base * s).reshape(count, -1).all(axis=1).mean() <= most)
            nom = base * (scale + 0.05)
            for nu in NUS:
                s = np.concatenate([keycheck.statistic(PS, xi[i:i + 1000] / nom, nu) for i in range(0, len(xi), 1000)]).reshape(count, -1).max(axis=1)
                for size in ([t] if n > 1 else [5, 8, 10, 13, 17, 21, 25]):
                    level = 0.987 if n > 1 else 0.987 ** (1 / size)
                    o = float(np.quantile(s, level, method="higher"))
                    out.setdefault("%d %d %s" % (size, n if n > 1 else size, tag(r)), []).append([nom, nu, o])
            print(r, t, n, scale, flush=True)
    return out


def live():
    """The bound of the all-live signer's test that 99.8% of stock pieces meet, over the variance of the first part."""
    tw, place, out = np.exp(1j * np.pi * np.arange(256) / 256), np.arange(2816).reshape(11, 256), {}
    for t, n in ((3, 5), (5, 9), (7, 10), (13, 19), (17, 25)):
        rng = np.random.default_rng(t)
        i = rng.integers(1, n + 1, 5000)[:, None, None]
        x = rng.integers(-4, 5, (5000, 11, 256)) * ((place[None] + i) % n < t)
        s = np.abs(np.fft.fft(x * tw, axis=2)) ** 2
        for r in RATIOS:
            a = (np.fft.ifft(s[:, :5].sum(1) + r * s[:, 5:].sum(1), axis=1) * np.conj(tw)).real
            out["%d %d %s" % (t, n, tag(r))] = float(np.quantile(49 * a[:, 0] + 2 * np.sqrt(1250 * (a[:, 1:128] ** 2).sum(1)), 0.998))
        print(t, n, flush=True)
    return out


def steered():
    """The chance that 55 hints suffice after Rime's steering, for a key that drops 10 bits (and 13, as a control)."""
    from scipy.special import ndtr
    out = []
    for d, grid in ((10, range(24000, 35001, 1000)), (13, (21500, 24000, 26500))):
        for hidden in grid:
            rng, seen = np.random.default_rng(hidden), []
            for k in range(96):
                if k % 16 == 0:
                    ahat = rng.integers(0, mldsa.Q, (6, 5, 256))
                    key = steer.Key(PS, ahat, rng.integers(1 - 2 ** (d - 1), 2 ** (d - 1) + 1, 1536), hidden)
                    key.r1 = (isqrt(hidden ** 2 + 49 * 4 ** d // 12) * 24 // 10 * 4096 + mldsa.Q // 2) // mldsa.Q
                w = rng.integers(0, mldsa.Q, 1536)
                pick = steer.steer(key, rng.bytes(64), w)
                if pick is None:
                    seen.append(0.0)
                    continue
                shift, w1, _, c = pick
                u = mldsa.centred(w + mldsa.mat_vec(ahat, shift, mldsa.ZETAS) + mldsa.times(c, key.t0) - 2 * PS.gamma2 * w1).astype(float)
                g = PS.gamma2
                p = ndtr((u - g) / hidden) + ndtr((-g - u) / hidden)
                far = ndtr((u - 2 * g) / hidden) + ndtr((-2 * g - u) / hidden)
                seen.append(steer.at_most(p, 55) * np.prod(1 - far))
            out.append([d, hidden, float(np.mean(seen)), float(np.std(seen) / sqrt(len(seen)))])
            print(out[-1], flush=True)
    return out


def tables():
    """A matched table for nine honest parties at a shorter shift and the slope of the row at 17 of 25 (all-live/solve.py)."""
    import subprocess
    args = ["0.018", "10", "9", "0.975", "4.8125", "1e-21", "0.018"]
    text = subprocess.run([sys.executable, "solve.py", *args], cwd=os.path.join(HERE, "..", "all-live"), capture_output=True, text=True, check=True).stdout
    return [[0.018, 10, 9, 0.975, 4.8125, [int(x.strip(","), 16) for x in text.split()]]]


if __name__ == "__main__":
    for part in sys.argv[1:]:
        value = dict(widths=widths, curve=curve, keys=keys, live=live, steer=steered, tables=tables)[part]()
        data = json.load(open(OUT)) if os.path.exists(OUT) else {}
        data[part] = value
        json.dump(data, open(OUT, "w"), indent=0, sort_keys=True)
