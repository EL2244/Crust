"""The table, the coin and the loss of Serac with its constants as arguments (after moulin_cores_table.py, whose functions it takes)."""
import contextlib
import io
from math import exp, expm1, log, log2
from pathlib import Path

import numpy as np
from mpmath import mp, mpf
from mpmath import exp as mexp

HERE = Path(__file__).resolve().parent
T = {"__file__": str(HERE / "moulin_cores_table.py"), "__name__": "table"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_cores_table.py").read_text().split('print("1. The key test')[0], T)
q, alias, coin, prime = T["q"], T["alias"], T["coin"], T["prime"]
SEEDS, P = 5200300, 330 * 2 ** 17 * q + 1      # sets of 12 among 25
TABLES = {"long": dict(m=5, t=60, var=mpf(9), s=mpf("1.7")), "short": dict(m=4, t=52, var=mpf("3.2"), s=mpf("2.4"))}
SETS = {  # rows: table, bits of the ring, scales
    44: dict(l=4, eta=2, tau=39, nu=385, limit=1300, admit=0.999, caps=(2200, 749400), ratio=4, w=930, v2=940, levels=(128, 150), rows=(("long", 16, (40, 48, 55, 64)), ("short", 16, (80, 88)))),
    65: dict(l=5, eta=4, tau=49, nu=843, limit=1700, admit=0.985, caps=(9125, 10212485), ratio=32, w=1183, v2=1200, levels=(128, 192), rows=(("long", 17, (320,)), ("short", 17, (640, 660)))),
    87: dict(l=7, eta=2, tau=60, nu=592, limit=3000, admit=0.998, caps=(3780, 1274398), ratio=32, w=941, v2=950, levels=(192, 256), rows=(("short", 16, (220, 264, 320)), ("long", 17, (320, 480)))),
}


def table(m, t, var):
    """Masses of the 2^m magnitudes in units of 2^-(t + m), rounded down, with the remainder at 0."""
    norm = sum(mexp(-mpf(x * x) / (2 * var)) for x in range(-200, 201))
    w = [int((1 + (x > 0)) * mexp(-mpf(x * x) / (2 * var)) / norm * 2 ** (t + m)) for x in range(2 ** m)]
    rest = 2 ** (t + m) - sum(w)
    w[0] += rest
    return w, rest / 2 ** (t + m)


def moments(m, t, var, s, shifts, orders, drawn=None):
    """For each shift: E l - 1 and psi at each order. drawn: the variance of the table, if it is not that of the test."""
    w = table(m, t, drawn or var)[0]
    T["SIG2"] = var
    return T["moments"]([x << (5 - m) for x in w] + [0] * (32 - len(w)), t, s, shifts, orders)


def lack(B, level, cell, edge=2.0 ** -16):
    return T["lack"](B, level, cell, edge)


def sums(nu, step, res, shifts):
    size = (nu / step) ** 2
    off = size * max(abs(r[0]) / float(x) ** 2 for r, x in zip(res, shifts))
    return {o: expm1(min(size * max(r[1][o] / float(x) ** 2 for r, x in zip(res, shifts)), 50)) * (1 + 2 * o * off) + (o * off) ** 2 for o in res[0][1]}, off


def row(nu, tau, n, k, var, level, P, bits=47):
    """The numbers of a row that read no table: step, B, circle, lack, far end, error of the test, known offset."""
    step, sd = k * q / 2 ** n, float(var) ** 0.5
    B, L = nu / (sd * step), 2 ** n / (float(var) * step)
    parts, far, wrap = lack(B, level * B, L / 64)
    tail = coin(mpf(2 ** n) / (mpf(var) * mpf(k) * q / 2 ** n) / 2 ** 41, bits)
    return dict(step=step, B=B, L=L, parts=parts, lack=sum(parts), far=far / B, wrap=wrap, top=exp(-level * B + 2.0 ** -16), mean=exp(-level * B) * -expm1(-L / 64) / (L / 64),
                tail=tail, eps=tail + L / 2 ** 42 + tau / 2 * L / P, known=SEEDS * L / 2 ** 41 + tau * (SEEDS + 1) * L / (2 * P))


def loss(r, xi, off, level, tests=2.0 ** 65):
    e, p = r["eps"] + off + 2 * r["lack"] + 2.0 ** -100, r["top"]
    return min((tests * 1.01 * (2 * xi[o] / o + r["lack"] + o * e * e * (1 + p / (2 - 2 * p))) / log(2) + level / o, o) for o in xi)


def keys(l, eta, count, seed):
    """Gamma_0 and the sum of Gamma_i^2 for drawn keys."""
    rng, tw = np.random.default_rng(seed), np.exp(1j * np.pi * np.arange(256) / 256)
    G = np.concatenate([(np.fft.ifft((abs(np.fft.fft(rng.integers(-eta, eta + 1, (count // 8, l, 256)) * tw)) ** 2).sum(1)) * tw.conj()).real for _ in range(8)])
    return G[:, 0], (G[:, 1:128] ** 2).sum(1)


def challenges(tau, count, seed):
    """The sum of (c c*)_i^2 over i = 1 to 127 for drawn challenges."""
    rng, tw = np.random.default_rng(seed), np.exp(1j * np.pi * np.arange(256) / 256)
    c = np.zeros((count, 256))
    at = np.argsort(rng.random((count, 256)), axis=1)[:, :tau]
    np.put_along_axis(c, at, rng.choice([-1.0, 1.0], (count, tau)), axis=1)
    return np.concatenate([(np.rint((np.fft.ifft(abs(np.fft.fft(x * tw)) ** 2) * tw.conj()).real)[:, 1:128] ** 2).sum(1) for x in np.split(c, 40)])
