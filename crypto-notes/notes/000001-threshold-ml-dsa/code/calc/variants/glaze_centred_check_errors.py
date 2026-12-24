#!/usr/bin/env python3
"""Run: python3 glaze_centred_check_errors.py   (needs cc, numpy and mpmath; about three core-minutes)

KeyCheck of specs/glaze-centred.md, section 3, against the key check over the reals at 50 digits, for Lemma N6 (b) of
proofs/glaze-centred.md. The program under test is code/glaze/core/reference/key_check.c, and the reference in Python must
give the same integers. Each of the 50 rows takes eight rests. Six are normal at the widths of the row's key, scaled so
that (K4) lies near its bound. Two have few entries and lie far inside (K4), where the floor and the cut can act. The error
of target is read on the rests that pass (K4). The margin is the least value of kappa less the real target over the roots,
on the rests that pass all tests. Two controls change the program. The last lines take the rest tie of
section 9, and form kappa_5 at 50 digits and by two programs in double precision, which round it to 22 and 21.
"""
import subprocess
import sys
import tempfile
from functools import reduce
from importlib import import_module
from math import lcm, log2, sqrt
from multiprocessing import Pool
from operator import add
from pathlib import Path

import mpmath as mp
import numpy as np

NOTE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(NOTE / "specs/reference"))
C = import_module("glaze_centred")
SOURCE = (NOTE / "code/glaze/core/reference/key_check.c").read_text()
BUILDS = {
    "the program": ("", ""),
    "control, a table of 24 bits": ("C[i] = cos48((int64_t)i << 39);", "C[i] = cos48((int64_t)i << 39) & -(1LL << 24);"),
    "control, a lift that is 2 short": ("kap[0] += 1 -", "kap[0] += -1 -"),
}
mp.mp.dps = 50
COS = [mp.cos(mp.pi * i / 256) for i in range(512)]
FOLDER = tempfile.TemporaryDirectory()
for at, (old, new) in enumerate(BUILDS.values()):
    assert not old or SOURCE.count(old) == 1
    subprocess.run(["cc", "-O2", "-o", f"{FOLDER.name}/{at}", "-x", "c", "-"], input=SOURCE.replace(old, new), text=True, check=True)


def run(build, no, scale, x):
    """The verdict and all printed integers."""
    done = subprocess.run([f"{FOLDER.name}/{build}", str(no), str(scale)], input=np.array(x, dtype="<i4").tobytes(), capture_output=True, check=True)
    verdict, *v = done.stdout.decode().split()
    return verdict, [int(a) for a in v if a != "-"]


def divisors(row):
    k, l = C.FM[row[0]][:2]
    v1, v2, v0 = map(C.less, C.variances(row))
    return [v1] * l + [v0] + [v2] * (k - 1)


def at_roots(p):
    return [p[0] + 2 * mp.fdot(p[1:128], [COS[t * (2 * z + 1) % 512] for t in range(1, 128)]) for z in range(128)]


def real(row, scale, x):
    """Gamma's coefficients, the real target at the roots and the scale S."""
    v, smooth = divisors(row), C.FM[row[0]][7]
    sums = [C.mul(p, C.adjoint(p)) for p in x]
    gamma = [mp.fsum(mp.mpf(a[t]) * d / n for a, (n, d) in zip(sums, v)) / scale**2 for t in range(128)]
    reserve = max(mp.mpf(1200**2) * v[-1][1] / v[-1][0], mp.mpf(32 * smooth**2) * v[0][1] / v[0][0])
    s = C.scale(row)
    return gamma, [s * max(mp.sqrt(max(g, 0) / (1 - reserve)), mp.mpf(2) ** -10) for g in at_roots(gamma)], s, reserve


def one(job):
    no, seed = job
    row, table = C.ROW[no], C.TABLES[no]
    k, l, tau, _, _, _, spread, _ = C.FM[row[0]]
    scale, rng, v = lcm(*range(1, table[5] - table[4] + 2)), np.random.default_rng(1000 * no + seed), divisors(row)
    x = rng.normal(size=(l + k, 256)) * np.array([table[2] / 1000] * l + [table[3] / 1000] * k)[:, None]
    if seed % 4 == 3:
        x[:] = 0
        x[0, 0], x[0, 1 + seed % 7], x[l, 0] = 1, 1, 0.01
    b = C.record(table)[1][1]
    level = rng.uniform(*((0.55, 0.8) if seed % 4 != 3 else (0.02, 0.2))) * float((b / C.scale(row)) ** 2) / tau
    size = sum((p**2).sum() * d / n for p, (n, d) in zip(x, v))
    x = np.rint(x * sqrt(level / size) * scale).astype(int).tolist()
    gamma, target, s, _ = real(row, scale, x)
    upper = (b / s) ** 2 - mp.mpf("0.016") ** 2 - tau * gamma[0] - mp.mpf(spread) / 100 * mp.sqrt(2 * mp.fsum(g * g for g in gamma[1:]))
    out = []
    for build in range(len(BUILDS)):
        verdict, printed = run(build, no, scale, x)
        if verdict == "K4":
            out.append((verdict, None, None))
            continue
        error = max(abs(t - mp.mpf(a) / 2**32) for t, a in zip(target, printed[3:131]))
        out.append((verdict, float(error), float(min(a - t for a, t in zip(at_roots(printed[131:]), target)))))
    show = {}
    kappa, verdict = C.key_check(row, x, True, scale, show)
    formed = [show["G0"], show["room"], show["sd"], *show.get("target", []), *(kappa or [])[:128]]
    printed = run(0, no, scale, x)
    return out, upper >= 0, printed[0] == verdict and printed[1] == formed[: len(printed[1])]


def total(terms):
    """The sum from left to right, with one rounding for each term."""
    return reduce(add, terms, 0.0)


def fourier(a, root):
    """The sums over j of a_j w^(j k), on pairs of reals, for the root of unity w whose powers the table root holds."""
    if len(a) == 1:
        return a
    even, odd = fourier(a[0::2], root[0::2]), fourier(a[1::2], root[0::2])
    odd = [(c * x - s * y, c * y + s * x) for (c, s), (x, y) in zip(root, odd)]
    return [(e + x, f + y) for (e, f), (x, y) in zip(even, odd)] + [(e - x, f - y) for (e, f), (x, y) in zip(even, odd)]


def tie():
    row, scale = C.ROW[12], 2520
    x = C.test_rest(65, (47000, 9500))
    for j, i, less in ((0, 37, 1), (1, 205, 3), (6, 234, 1500)):
        x[j][i] -= less
    v = divisors(row)
    _, target, s, reserve = real(row, scale, x)
    exact = mp.fdot(target, [COS[5 * (2 * z + 1) % 512] for z in range(128)]) / 128
    cos, sin = [float(c) for c in COS], [float(COS[(i - 128) % 512]) for i in range(512)]
    cover = lambda g: float(s) * sqrt(g / (1 - float(reserve)))
    values = [fourier([(a / scale * c, a / scale * t) for a, c, t in zip(p, cos, sin)], list(zip(cos, sin))[0::2]) for p in x]
    gamma = [total((p[z][0] * p[z][0] + p[z][1] * p[z][1]) / (n / d) for p, (n, d) in zip(values, v)) for z in range(256)]
    re, im = fourier([(cover(g), 0.0) for g in gamma], [(c, -t) for c, t in zip(cos, sin)][0::2])[5]
    by_fourier = (re * cos[5] + im * sin[5]) / 256
    sums = [C.mul(p, C.adjoint(p)) for p in x]
    g = [total(a[t] / (scale * scale * n / d) for a, (n, d) in zip(sums, v)) for t in range(128)]
    roots = [cover(2 * total(g[t] * cos[t * (2 * z + 1) % 512] for t in range(128)) - g[0]) for z in range(128)]
    by_sums = total(r * cos[5 * (2 * z + 1) % 512] for z, r in enumerate(roots)) / 128
    print(f"the rest tie: kappa_5 less 21.5 is {float(exact - 21.5):.2e} at 50 digits, and the program gives {run(0, 12, scale, x)[1][131 + 5]}")
    print(f"in double precision: {by_fourier:.14f} by a Fourier transform, {by_sums:.14f} by sums of cosines")


if __name__ == "__main__":
    with Pool() as pool:
        done = pool.map(one, [(no, seed) for no in C.ROW for seed in range(8)])
    print(f"{len(done)} rests on {len(C.ROW)} rows; the program and the reference give the same integers on {sum(d[2] for d in done)}")
    print("verdicts: " + ", ".join(f"{name} {sum(d[0][0][0] == name for d in done)}" for name in ("pass", "K3", "K4")))
    print(f"rests past (K4) in the program {sum(d[0][0][0] != 'K4' for d in done)}, of which past it over the reals "
          f"{sum(d[0][0][0] != 'K4' and d[1] for d in done)}; past it over the reals alone {sum(d[0][0][0] == 'K4' and d[1] for d in done)}")
    for build, name in enumerate(BUILDS):
        past, passes = [d[0][build] for d in done if d[0][build][0] != "K4"], [d[0][build] for d in done if d[0][build][0] == "pass"]
        print(f"{name}: largest error of target 2^{log2(max(r[1] for r in past)):.2f}; {len(passes)} passes, least margin "
              f"{min(r[2] for r in passes):.5f}, margins under 1 - 2^-23: {sum(r[2] < 1 - 2**-23 for r in passes)}")
    tie()
