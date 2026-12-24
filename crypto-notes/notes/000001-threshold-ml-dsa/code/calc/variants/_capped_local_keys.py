"""Statistics of Rime's key check (rime/_keycheck.py) on single shares of several laws, for capped_local.py.

Run: python3 _capped_local_keys.py   (writes _capped_local_keys.json)
"""
import importlib
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
KC = importlib.import_module("_keycheck")
TILTS = [5, 7, 9, 11, 13, 15, 18, 21, 24, 27, 30, 34]
def stat(xi, nu):
    xi0 = xi.mean(axis=1); f = nu*(xi - xi0[:, None]); ok = np.ones(len(xi), bool); out = 49*nu*xi0
    for k in range(49, 1, -1):
        a = abs(f @ KC.COS.T)/128; sq = (f**2).mean(axis=1)
        cut = 2*np.sqrt(sq/255)*KC.CUT[k-2]/256
        u = (k-1)*cut + 2*np.maximum(2*a - cut[:, None], 0).sum(axis=1)
        ok &= (a.max(axis=1) <= 1/8) & (u <= 8); u = np.clip(u, 1e-9, 8)
        r = np.where(ok, 4*(np.cosh(u) - 1)/(u**2*(257 - k)), 0)
        out = out + (k-1)*r*sq; f = f + r[:, None]*(f**2 - sq[:, None])
    return np.where(ok, out, np.inf)
def spectra(kind, w1, weights, n, rng):
    """n shares; w1 is the part of the mean energy in block 1. Scaled so that tau times the mean of Xi_0 is 1."""
    if kind == "gauss": s = rng.standard_normal((n, 11, 256))
    else:
        w = np.array(weights, float); w /= np.sqrt((w**2).sum()*20/3); s = np.zeros((n, 11, 256))
        for x in w: s += x*rng.integers(-4, 5, (n, 11, 256))
    f = np.fft.ifft(s*KC.TWIST, axis=2)[:, :, :128]*256; p = f.real**2 + f.imag**2
    return (w1*p[:, :5].sum(axis=1)/1280 + (1 - w1)*p[:, 5:].sum(axis=1)/1536)/49
def moments(x):
    x = x[np.isfinite(x)]; m, s = x.mean(), x.std(); return [float(m), float(s), float((((x - m)/s)**3).mean())]
def table(name, kind, w1, weights=None, n=1500):
    rng = np.random.default_rng(sum(map(ord, name)))
    xi = spectra(kind, w1, weights, n, rng); x0 = xi.mean(axis=1); dev = np.sqrt(((xi - x0[:, None])**2).mean(axis=1))
    out = dict(y336=moments(49*x0 + 336*dev), y64=moments(49*x0 + 64*dev), y55=moments(49*x0 + 55*dev), o={}, bad={})
    for t in TILTS:
        s = stat(xi, t); out["o"][t] = moments(s); out["bad"][t] = float(np.isinf(s).mean())
    return out
W1S = 1280/32/(1280/32 + 1536)
JOBS = {"g0.00": ("gauss", 0.0), "g0.03": ("gauss", W1S), "g0.20": ("gauss", .2), "g0.40": ("gauss", .4), "g0.60": ("gauss", .6), "g0.80": ("gauss", .8), "g1.00": ("gauss", 1.0),
        "u1": ("unif", W1S, [1]), "u1z": ("unif", 1.0, [1])}
for t, n, s in ((2, 3, 2), (3, 5, 3), (4, 7, 4), (3, 7, 3), (2, 3, 3), (3, 5, 5), (3, 7, 5)):
    w = KC.weights(t, n, s)[0]; JOBS["u%d_%d_%d" % (t, n, s)] = ("unif", W1S, [int(x) for x in w if x])
JOBS["u3_5_3z"] = ("unif", 1.0, JOBS["u3_5_3"][2])
if __name__ == "__main__":
    rows = [json.dumps(k) + ": " + json.dumps(table(k, *JOBS[k]), separators=(",", ":")) for k in sorted(JOBS)]
    (HERE / "_capped_local_keys.json").write_text("{\n" + ",\n".join(rows) + "\n}\n")
