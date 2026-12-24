"""The cap of Glaze's key check: the quantile of mean + (44.76 / 49) sd of a rest's spectrum, in units of its mean.

Run: python3 pingo_cap.py   (about two minutes)

A rest with Gaussian coefficients has independent complex Gaussians at the 128 pairs of roots. The first part has five
polynomials and carries the share 'load' of the weighed energy, the second has six. Deep quantiles come from multilevel
splitting. Control: the fit printed for Glaze's rows (code/calc/atlas/joint-test-majority.py), and a plain sample.
"""
import numpy as np
from scipy.special import ndtri

from _pingo import CAPS

TAILS = [10.0**-k for k in range(1, 11)]


def statistic(x, load):
    p = (x**2).sum(axis=3) / 2
    gamma = load * p[:, :, :5].mean(axis=2) + (1 - load) * p[:, :, 5:].mean(axis=2)
    return gamma.mean(axis=1) + 44.76 / 49 * gamma.std(axis=1)


def split(load, seed, count=1200, moves=10):
    rng = np.random.default_rng(seed)
    x = rng.standard_normal((count, 128, 11, 2), dtype=np.float32)
    s, out, step = statistic(x, load), [], 0.25
    for _ in TAILS:
        level = np.quantile(s, 0.9)
        out.append(level)
        keep = rng.choice(np.flatnonzero(s >= level), count)
        x, s = x[keep], s[keep]
        for _ in range(moves):
            y = np.float32(np.sqrt(1 - step**2)) * x + np.float32(step) * rng.standard_normal(x.shape, dtype=np.float32)
            t = statistic(y, load)
            ok = t >= level
            x[ok], s[ok] = y[ok], t[ok]
            step *= 1.1 if ok.mean() > 0.4 else 0.9
    return np.array(out)


if __name__ == "__main__":
    print("load | cap at the tails 10^-1 to 10^-10")
    found = {}
    for load in (0.03, 0.30, 0.40, 0.50):
        found[load] = (split(load, 1) + split(load, 2)) / 2
        print(load, "|", " ".join(f"{v:.3f}" for v in found[load]), flush=True)
        assert np.abs(found[load] - CAPS[load]).max() < 0.015  # the table that the cost model reads
    fit = np.polyval((0.00088877, 0.0376128, 1.2740586), -ndtri(np.array(TAILS)))
    print("fit  |", " ".join(f"{v:.3f}" for v in fit))
    assert np.abs(found[0.40] - fit).max() < 0.03
    plain = statistic(np.random.default_rng(9).standard_normal((20000, 128, 11, 2), dtype=np.float32), 0.03)
    assert abs(np.quantile(plain, 0.999) - found[0.03][2]) < 0.01
    print("the printed fit is met within 0.03 at load 0.4, and a plain sample within 0.01 at 10^-3")
    assert np.abs(found[0.03] - fit).min() > 0.03
    print("control seen: with the load of stock pieces the cap leaves the fit")
