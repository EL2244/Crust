"""Nunatak with unsent bits (ideas/test-opened/nunatak-unsent-bits.md): log2 of a bound on the mean, over a uniform A,
of the distance between the real and the simulated view of one attempt.

Run:  python3 unsent_bits_distance.py      (numpy; about four minutes on four cores)

A signer's view follows Lemma 3 of proofs/band-opening.md with four changes for unsent bits. Each number of slots takes the smaller of
two bounds: moduli, by runs and by subrings, or squares under product weights. The weights run over a grid from 2^-4 to 2^-24.5, apart
on both sides. As in the sharper sums, subrings serve up to 24 slots, and the cap enters by a
majorant that rises with both counts. Stopped views take the mean over the lengths of cells too. The dealer's view is the sum of moduli
on the dealer's classes, once on fixed subrings with the split of security/ladder-t0-fourier.py and once on the best ones.
Moduli, envelopes and the capped mean are those of security/ladder-band-distance.py, and its step on boxes is not used. A power sum
is bounded on each short range of values by the chord of the power. All sums are in double precision.
"""
import importlib.util
import math
import re
import sys
from math import log2
from multiprocessing import Pool
from pathlib import Path

import numpy as np

SECURITY = Path(__file__).resolve().parents[1] / "security"
spec = importlib.util.spec_from_file_location("band", SECURITY / "ladder-band-distance.py")
B = importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
q, n, BETA, SLOTS, STEP = B.q, B.n, 196, range(1, 257), 2.0 ** -8
WEIGHTS, THIRD = [2 ** (-e / 2) for e in range(8, 50)], (2.0 ** -5, 2.0 ** -6, 2.0 ** -7)
BASE = np.array([B.lC(n, s) - 5 * s * log2(q) for s in SLOTS])
FIXED = {1: 2, 2: 4, 3: 8, 4: 8}      # the subrings of proofs/exact-tests.md, section 5
add = lambda *v: float(np.logaddexp2.reduce(np.array(v)))


class Sums:
    """Power sums of an even function phi on Z_q with phi(0) = 1, given on 1 .. (q - 1)/2. cap bounds the sum of the first power."""

    def __init__(s, phi, cap=math.inf):
        k = np.floor(-np.log2(phi) / STEP).astype(np.int64)
        count, total = np.bincount(k), np.bincount(k, phi)
        i = np.nonzero(count)[0]
        high, low = 2 ** (-i * STEP), 2 ** (-(i + 1) * STEP)
        up = np.clip((total[i] - count[i] * low) / (high - low), 0, count[i])
        weight, s.at = np.concatenate([up, count[i] - up]), np.concatenate([-i * STEP, -(i + 1) * STEP])
        s.at, s.weight, s.phi, s.cap = s.at[weight > 0], np.log2(weight[weight > 0]), phi, cap

    def excess(s, m):
        """log2 of the sum of phi^m over x other than 0, for m of 1 or more."""
        v = s.weight + m * s.at
        return min(1 + v.max() + log2(np.sum(2 ** (v - v.max()))) + 1e-9, log2(s.cap - 1))

    def ideal(s, k, rings):
        """log2 of a bound on the sum of the products of phi over the nonzero elements of an ideal on k slots."""
        best = B.grow(k, s.excess(n / k))
        for D, splits in rings(k):
            blocks, R = -(-(n // D) // k), math.ceil(q ** (1 - k / D) / math.sqrt(D) * (1 - 1e-12))
            far = log2(s.phi[R - 1:].max())
            best = min([best] + [a * blocks * far + k * B.ladd(0, s.excess(n * (1 - a) / k)) for a in splits if n * (1 - a) >= k])
        return best


def rings(top):
    return lambda k: [(D, np.arange(1, 32) / 32) for D in (2, 4, 8, 16, 32, 64, 128) if k < D and k <= top]


fixed = lambda k: [(FIXED[k], [7 / 8])] if k in FIXED else []
on_y = lambda S, r: np.array([5 * B.ladd(0, S.ideal(s, r)) for s in SLOTS])
on_w = lambda S, r: np.array([B.grow(6, S.ideal(s, r)) for s in SLOTS])
moduli = lambda y, w, r: BASE + on_y(Sums(y), r) + on_w(Sums(w), r)


def lengths(cell, step):
    """Values left to the mask, with their chances: a full cell, or the last cell by the low bits of the place."""
    last = q % cell
    return ((cell // step, 1 - last / q), (last // step + 1, last % step * (last // step + 1) / q), (last // step, (step - last % step) * (last // step) / q))


MEAN = {}


def mean(mix, power):
    if (mix, power) not in MEAN:
        MEAN[mix, power] = sum(p * B.dirich(W) ** power for W, p in mix)
    return MEAN[mix, power]


def square(job):
    side, mix, fine, a, a3 = job
    phi = (1 - a) * mean(mix, 2) + a * ((1 - a3) * mean(((fine, 1),), 2) + a3 if fine > 1 else 1)
    return (on_y, on_w)[side](Sums(phi), rings(0))


def capped(job):
    return B.first(*job)[0]


def signer(j, j2, k, k2, K0, K1=160, kappa=64, kappa2=128):
    """Rates and types of the signer. k = 3 and k2 = 4 leave one value, a whole opening."""
    L, L2 = 2 ** (23 - j), 2 ** (23 - j2)
    y, w = lengths(L, 8), lengths(L2, 16)
    least = 2 * (q % L) - 2 + 2 * kappa + 16 * BETA, 2 * (q % L2) - 2 + 2 * kappa2 + 32 * BETA
    third = max(2 ** k / least[0] + 1 / y[2][0], 2 ** k2 / least[1] + 1 / w[2][0])
    return dict(y=y, w=w, fine=(2 ** k // 8, 2 ** k2 // 16), third=third, K0=K0, K1=K1,
                chi=((2 * L + 16 * BETA + 2 * kappa + 1) / q, (4 * L2 + 32 * BETA + 2 * kappa2 + 65) / q))


def band(a, b, K0, K1):
    W, W2 = 2 ** a, 2 ** b
    return dict(y=((W, 1),), w=((W2, 1),), fine=(1, 1), third=0, K0=K0, K1=K1, chi=((8 * (W - 1) + 16 * BETA) / q, (32 * (W2 - 1) + 6416) / q))


thirds = lambda c: THIRD if max(c["fine"]) > 1 else (0,)
wraps = lambda c: (8 * (c["y"][0][0] - 1) / q, 16 * (c["w"][0][0] - 1) / q)


def jobs(c):
    squares = [(i, c["yw"[i]], c["fine"][i], a, a3) for i in (0, 1) for a in WEIGHTS for a3 in thirds(c)] + [(1, c["w"], 1, a, 0) for a in WEIGHTS]
    return squares, [(*c["chi"], a, b, c["K0"]) for a in WEIGHTS for b in WEIGHTS] + [(0.0, wraps(c)[1], .5, b, c["K1"]) for b in WEIGHTS]


def bound(c, S, C, top=24):
    """The bound, with the terms of opened views, the sum on stopped views and the tail."""
    (chi, chi2), (two, cross), many = c["chi"], wraps(c), np.full(n, math.inf)
    for a3 in thirds(c):
        gain = c["K0"] * log2((1 + c["third"] / a3) / (1 - a3)) if a3 else 0
        for a in WEIGHTS:
            for b in WEIGHTS:
                many = np.minimum(many, (C[chi, chi2, a, b, c["K0"]] + gain + BASE + S[0, c["y"], c["fine"][0], a, a3] + S[1, c["w"], c["fine"][1], b, a3]) / 2)
    opened = np.minimum(many, moduli((1 - chi) * mean(c["y"], 1) + chi, (1 - chi2) * mean(c["w"], 1) + chi2, rings(top)))
    pair = B.env(c["y"][-1][0], 2)      # two intervals, at the shortest length
    y = on_y(Sums((1 - two) * mean(c["y"], 2) + two * pair ** 2, sum(p * q / W for W, p in c["y"])), rings(0))
    many = np.min([(C[0.0, cross, .5, b, c["K1"]] + BASE + y + S[1, c["w"], 1, b, 0]) / 2 for b in WEIGHTS], axis=0)
    stopped = add(*np.minimum(many, moduli((1 - two) * mean(c["y"], 1) + two * pair, (1 - cross) * mean(c["w"], 1) + cross, rings(top))))
    tail = B.first(0.0, cross, .5, cross, c["K1"])[1]
    return add(add(*opened) - 1, stopped, tail), opened, stopped, tail


def pieces(whole, *parts):
    """The envelope of intervals, given as (values in all, intervals), over a set of 'whole' values."""
    return np.minimum(1, sum(W * B.env(W, j) for W, j in parts) / whole)


if __name__ == "__main__":
    good, up = True, lambda x: math.ceil(10 * x) / 10

    def check(name, holds):
        global good
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        good &= bool(holds)

    rows = {"signer; 5, 6; 6, 6; cap 190": signer(5, 6, 6, 6, 190), "signer; 5, 6; 7, 6; cap 195": signer(5, 6, 7, 6, 195),
            "whole openings, cap 190": signer(5, 6, 3, 4, 190), "cap 240": signer(5, 6, 6, 6, 240),
            "band opening 15, 13, 120": band(15, 13, 120, 145), "band opening 15, 12, 90": band(15, 12, 90, 105)}
    squares, caps = (sorted({x for c in rows.values() for x in jobs(c)[i]}) for i in (0, 1))
    for job in squares:
        mean(job[1], 2), mean(((job[2], 1),), 2)
    with Pool(4) as pool:
        S, C = dict(zip(squares, pool.map(square, squares, 4))), dict(zip(caps, pool.map(capped, caps, 64)))
    c = rows["signer; 5, 6; 6, 6; cap 190"]
    print("lengths of masks", [W for W, _ in c["y"]], [W for W, _ in c["w"]], "; mean band at most %.1f + %.1f; third type at most 2^%.1f" % (1280 * c["chi"][0], 1536 * c["chi"][1], log2(c["third"])))
    got = {name: bound(c, S, C) for name, c in rows.items()}
    for name, (total, opened, stopped, tail) in got.items():
        print("%-28s %6.1f; opened views %.1f before the half (%d slots decide, 256 slots give %.1f); stopped views %.1f (sum %.1f, tail %.1f)"
              % (name + ":", up(total), up(add(*opened)), 1 + np.argmax(opened), up(opened[-1]), up(add(stopped, tail)), up(stopped), up(tail)))
    check("both rows of the signer lie under 2^-200", max(got[k][0] for k in rows if k.startswith("signer")) < -200)
    check("control, whole openings miss 2^-200, and a cap of 240 leaves no bound", -200 < got["whole openings, cap 190"][0] < 0 < got["cap 240"][0])
    six, none = bound(c, S, C, 6)[0], bound(c, S, C, 0)[0]
    check("the first row with subrings up to six slots: %.1f; control, with none it misses 2^-200: %.1f" % (up(six), up(none)), none > -200)
    there = [int(x) for x in re.findall(r"eta (-?\d+)", (SECURITY / "ladder-band-distance.out").read_text())[:2]]
    check("control, the rows of band opening lie within 1.5 bits of ladder-band-distance.out, %d and %d" % tuple(there),
          all(abs(got[k][0] - x) < 1.5 for k, x in zip(("band opening 15, 13, 120", "band opening 15, 12, 90"), there)))
    ends = (2 * 64 + 16 * BETA + 126) // 8 + 2, (2 * 128 + 32 * BETA + 126) // 16 + 2      # arcs on fine cells that are not inside
    dealer = pieces(q // 8, (q // 8 + 1, 1), (2 ** 16 + 2, 2), (ends[0], 2)), pieces(q // 16, (q // 16 + 2, 2), (2 ** 15 + 6, 6), (ends[1], 2))
    secret = pieces(2 ** 20, (1048183, 1), (393, 2)), pieces(523776, (523383, 2), (394, 2))
    for name, envelopes in (("dealer; 5, 6; 6, 6", dealer), ("secret tests", secret)):
        got[name] = [moduli(*envelopes, r) for r in (fixed, rings(24))]
        print("%s, before the half: %.2f on the subrings of secret tests at a split of 7/8 (%d slots decide), %.1f on the best subring and split (%d slots)"
              % (name, add(*got[name][0]), 1 + np.argmax(got[name][0]), up(add(*got[name][1])), 1 + np.argmax(got[name][1])))
    check("the dealer's view lies under 2^-348", add(*got["dealer; 5, 6; 6, 6"][0]) - 1 < -348)
    there = float(re.findall(r"dropped: (-[\d.]+)", (SECURITY / "ladder-t0-fourier.out").read_text())[1])
    check("control, secret tests meet ladder-t0-fourier.out, %.2f" % there, abs(add(*got["secret tests"][0]) - there) < .02)
    narrow = moduli(B.dirich(16), secret[1], fixed)
    check("control, nonces on 16 values leave no bound: %+.0f" % add(*narrow), add(*narrow) > 0)
    eta, eps = max(got["signer; 5, 6; 6, 6; cap 190"][0], add(*got["dealer; 5, 6; 6, 6"][0]) - 1), add(*got["secret tests"][0])
    check("the statistical term at 2^64 attempts: 2^%.1f" % up(64 + add(eta, eps + 1280 * log2(2 ** 23 / q) - 1)), 64 + add(eta, eps + 1) < -136)
    sys.exit(0 if good else 1)
