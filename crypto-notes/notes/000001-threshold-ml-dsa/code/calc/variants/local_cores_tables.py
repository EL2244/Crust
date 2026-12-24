"""The tests of proofs/local-cores.md and ideas/test-split/masked-images.md: filter, test of a piece, matched tables and the price of the key.

Run:  python3 local_cores_tables.py   (about two minutes)

Section 1 samples challenges and pieces on five polynomials. Section 2 judges the stored tables by the program of the all-live
signer, in double precision, at 2^65 releases and with a score within 2^-57. It gives the largest log2 Xi over the counts of honest signers and the bits
that samplers, tables and accept bits lose at an advantage of 2^-128. Section 3 prices the key by the method of code/calc/margins.
"""
import importlib
import sys
from math import log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtri

from _local_cores import CAP, FILTER, RHO1
from _local_tables import TABLES

CALC = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(CALC / "all-live"), str(CALC / "margins")]
exec((CALC / "all-live" / "tables.py").read_text().split("for row in rows():")[0])      # Rule and xi
_coresvp = importlib.import_module("_coresvp")

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


print("1. Filter and test of a piece")
rng, twist = np.random.default_rng(5), np.exp(1j * np.pi * np.arange(256) / 256)
auto = lambda x: (np.fft.ifft((np.abs(np.fft.fft(x * twist)) ** 2).sum(-2)) * np.conj(twist)).real
c = np.zeros((40000, 1, 256))
np.put_along_axis(c[:, 0], np.argsort(rng.random((40000, 256)))[:, :49], rng.choice([-1., 1.], (40000, 49)), axis=1)
G = (auto(c)[:, 1:128] ** 2).sum(1)
check("control: the sum of squares has mean %.0f and deviation %.0f (exact: 1,171 and 201); %.3f and %.4f of the challenges pass at 1,700 and 2,048" % (G.mean(), G.std(), (G < 1700.5).mean(), (G < 2048.5).mean()),
      abs(G.mean() - 1171.4) < 4 and abs(G.std() - 201.1) < 4 and all(abs((G < g + .5).mean() - p) < 0.002 for g, p in FILTER.items()))


def bound(draw, variance, limit):
    a = np.concatenate([auto(draw((2000, 5, 256))) for _ in range(10)]) / (1280 * variance)
    return a[:, 0] + 2 * sqrt(limit) / 49 * np.sqrt((a[:, 1:128] ** 2).sum(1))


signs = lambda k: lambda shape: (rng.integers(0, 128, shape) < k) * rng.choice([-1., 1.], shape)
gamma = lambda T, h: 1 - 64 * 1183 ** 2 * T / (h * 124000 ** 2)
room = gamma(25, 13) * 0.011 ** 2 * 124000 ** 2 / 25 / (49 * 1280 * 90 / 128)
x = bound(signs(90), 90 / 128, 1700)
check("25 sign: the table leaves %.3f times the mean energy, and a piece passes with %.4f" % (room, (x <= room).mean()), room >= CAP["signs 90/128", 1700] and (x <= room).mean() > 0.997)
for name, draw, variance, limit in (("signs 66/128", signs(66), 66 / 128, 1700), ("normal", lambda s: rng.normal(size=s), 1, 1700), ("normal", lambda s: rng.normal(size=s), 1, 2048)):
    x = bound(draw, variance, limit)
    check("%s, filter %d: one piece passes %.2f with %.4f" % (name, limit, CAP[name, limit], (x <= CAP[name, limit]).mean()), (x <= CAP[name, limit]).mean() > 0.9965)
    if (name, limit) == ("normal", 1700):
        at = [.5, .9, .99, .998]
        union = np.polyval(np.polyfit(ndtri(at), np.quantile(x, at), 2), -ndtri(0.01 / (25 * 735471)))
        check("all rests of a ramp, by a fit that is extrapolated: %.2f" % union, abs(union - CAP["rests", 1700]) < 0.05)

print("\n2. Tables: B, gamma, slope, pass rate, order, largest log2 Xi, bits lost")
GAMMA = {"cores, 25 sign": gamma(25, 13), "cores, ramp": gamma(17, 9), "all-live": .880, "all-live, masked": .991, "all-live, centred": .908, "all-live, both": .993,
         "ramp": .915, "ramp, masked": .991, "ramp, centred": .933, "ramp, both": .993}
for name, t in TABLES.items():
    psi, h, n, a = [v / 2.0 ** 63 for v in t["table"]], t["h"], t["n"], t["order"]
    R = Rule(t["B"], 10, psi, 2.0 ** -57)
    worst = max(xi(R, g, GAMMA[name], [a])[0][0] for g in (range(h, n + 1) if name.startswith("cores") else (h, h + 1, (h + n) // 2, n - 1, n)))
    y, M = 2.1 * n * R.D0 * max(1, 1 / (1 / R.p - 1)) + 2.0 ** -108, 1 / R.p - 1      # a bit given the summed image and earlier bits
    lost = 128 / a + (2.0 ** (t["releases"] + worst) + n * 128 * 2.0 ** 64 * a * a * y * y / (2 * M)) / a / log(2) + log2(1.03) + 0.08 / log(2) + 128 / 2 ** 14
    slope = (-log(R.p) - R.B ** 2 / 2) / R.B
    check("%s, %d to %d honest: %.4f, %.4f, %.4f, %.6f, %d, %.1f, %.2f" % (name, h, n, t["B"], GAMMA[name], slope, R.p, a, worst, lost), abs(slope - t["slope"]) < 1e-3 and lost < 1.3)
    if name.startswith("cores"):
        moved = [v + 2.0 ** -30 * (i == 100) for i, v in enumerate(psi)]
        fewer, off = xi(R, h - 1, GAMMA[name], [a])[0][0], xi(Rule(t["B"], 10, moved, 2.0 ** -57), h, GAMMA[name], [a])[0][0]
        check("   controls: one honest signer fewer %.1f, an entry moved by 2^-30 %.1f; one response alone lies at chi-square 2^%.0f" % (fewer, off, 2 * log2(R.norm(GAMMA[name]))), fewer > worst + 1 and off > worst + 3)

print("\n3. Core-SVP price of the key, classical and quantum")
price = lambda r1, r2: tuple(round(min(v["bits"] for v in _coresvp.lwe(1280, log2(8380417), [(r1, 1280), (r2, 1536)], m).values()), 1) for m in ("classical", "quantum"))
second = lambda eta: sqrt(((2 * eta + 1) ** 2 - 1) / 12)
check("control: ML-DSA-65 %s, and the all-live key at 17 of 25 %s (printed 181.0 and 182.8)" % (price(second(4), second(4)), price(7.15, 1.452)), price(second(4), second(4))[0] == 181.0 and abs(price(7.15, 1.452)[0] - 182.8) < 0.4)
print("   13 pieces of signs beside s2 on eight values:", price(sqrt(13 * 90 / 128), second(3.5)), "| width 3.39:", price(3.39, second(3.5)), "| the ramp's key (7.04, 1.403):", price(7.04, 1.403), "| both widths less 3%:", price(6.83, 1.361))
check("each pair of widths in the model prices at 181.0 or within one block size of it", all(price(r, second(eta))[0] >= 180.7 for eta, r in RHO1.items()))
sys.exit(1 if bad else 0)
