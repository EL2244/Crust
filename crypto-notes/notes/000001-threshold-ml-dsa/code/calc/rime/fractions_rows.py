"""Rows, costs and rates of identification for clear Rime (clear responses on stock pieces that are split in halves).

A row keeps V, hid and the key check of the masked row, but at 3 of 5, where the split differs (_halves.py). It refits
lnMZ and K, since each of up to two carriers of the hidden piece pays for its own releases, and adds Qb and Phi.
The rates are given for both parameter sets and this split.
Run: python3 fractions_rows.py
"""
import json
import os
from functools import cache
from itertools import combinations, permutations
from math import ceil, comb, exp, floor, isqrt, log, log2, sqrt

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import ndtr

import _halves
from _fit import BUDGET, attempts, hint_curve, up4
from _renyi import EPS, cost, x_max
from _simulate import parse
from _steer import FILTER

_halves.use()
A, D0, ETA = 4096, 2.0**-52, 2.0**-59  # the order, the shortfall of the rule, the error in the rate of abstentions
CELLS = 0.075  # a bound on searched(row)
binomial = lambda n, p: [comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(n + 1)]


def put(level, m, width):
    """E (level - exp(-width N - width^2 / 2) / m)^+ for a standard normal N."""
    d = (log(level * m) + width**2 / 2) / width
    return level * ndtr(d) - ndtr(d - width) / m


def lam(row, k, spoil=1):
    """Lambda at Q_s = 2^64, and the cost of one outcome."""
    row.ell *= spoil
    x, m, carriers = cost(row), exp(row.ln_m), row.d
    row.ell /= spoil
    clip = x["clip"] + m * D0
    flag, abstain = 3 * EPS + clip, 2**-4.1 / k
    excuse = 1 - 1 / m - 2**-4 / k
    most = max(flag, ETA / abstain, (flag / m + ETA) / excuse)
    outcome = A * A / 2 * exp(A * most) * (flag**2 / m + ETA**2 / abstain + (flag / m + ETA) ** 2 / excuse)
    one = x["f_rel"] + exp(2 * A * clip) * A * A * D0 * (clip + 3 * D0 * m)
    release = exp(256 * carriers * one + 2 * A * clip) * (x["g_bar"] + 3 * A * A * D0 * D0 + A * A * D0 * clip)
    return 2.0**64 * k * carriers * (release + outcome + 2 * A * EPS), outcome


def refit(row, c):
    for step in range(600):
        row.ell = up4(row.ell * (1 + 0.0003 * (step > 0)))
        k = attempts("masked", c * exp(-row.t * row.ln_m))
        if lam(row, k)[0] <= BUDGET:
            return k


def rule(row, k):
    """Qb and Phi (in units of 2^48) with K times the chance to abstain at 2^-4."""
    qb = up4(x_max(row) * row.nom / (1 - cost(row)["theta"]) * 1.0001)
    b, m = sqrt(2 * qb / row.z), exp(row.ln_m)
    phi = int(2**16 * brentq(lambda p: k * put(p, m, b) - 2**-4, 0.01, 0.99))
    assert put(phi / 2**16, 1, b) + ETA < D0 and 2**63 * qb * row.z < 2**127 and k * put(phi / 2**16, m, b) > 2**-4.1
    return qb, phi, b


def price(row, k, c, first):
    """Mean bytes sent and received and rounds after the message, for one signature among honest parties. Each reply has a frame."""
    ps, t, m = row.ps, row.t, exp(row.ln_m)
    z, cells = ps.n1 * (2 * row.d * isqrt(1058 * row.v)).bit_length() // 8, ps.n2 * 10 // 8
    ahead = 64 + 128 + (cells + 128) * (k + 4)
    up = ahead + 2 * 64 + 240 + 192 * (t - 1) * (row.d > 1) + 32 * (t - 1) + 1 + ceil(k / 4) + 48 * k * (1 - 1 / m)
    down = 99 + 64 * t + 97 + 64 * t + cells * k + 64 + 48 * t + 32 * (t - 1)
    pmf = binomial(k, m**-t)
    fail = sum(p * (1 - c) ** j for j, p in enumerate(pmf))
    if not first:
        return dict(ahead=ahead, up=(up + z * k / m) / (1 - fail), down=down / (1 - fail), rounds=3 / (1 - fail) - 1)
    sent = sum(p * (min(j, 4) + (1 - c) ** 4 * max(j - 4, 0)) for j, p in enumerate(pmf))
    calls = sum(p * ((j > 0) + (j > 4) * (1 - c) ** 4) for j, p in enumerate(pmf))
    return dict(ahead=ahead, up=(up + z * sent + 64 * calls) / (1 - fail), down=(down + calls * (64 + ceil(k / 8))) / (1 - fail),
                rounds=(3 + calls) / (1 - fail) - 1)


def short_miss(row):
    """The two tests on lengths, which Chernoff's bound covers."""
    zeta, ps = cost(row)["theta"], row.ps
    tails = 2 * (ps.n1 + ps.n2) * min(ndtr(a * sqrt(zeta) - 5.75 * sqrt(1 - zeta)) / ndtr(a) for a in np.arange(1, 200) / 50)
    return tails + sum(1.01 * exp(-n / 2 * (0.2 - log(1.2))) for n in (ps.n1, ps.n2))


def long_bound(row, energy, v, x=64):
    """The squared length of c times a vector of this energy, in pieces, at the variances (32 v, v)."""
    ps, f = row.ps, 2 * FILTER[row.ps.name]
    l2 = energy * ps.eta * (ps.eta + 1) / 3 / v
    l1 = l2 / 32
    return (ps.tau * (ps.n1 * l1 + ps.n2 * l2) + 2 * sqrt(x * (ps.tau**2 + f) * (ps.n1 * l1**2 + ps.n2 * l2**2))
            + 2 * x * (ps.tau + sqrt(255 * f)) * l2)


def lengthened(ps, v):
    """The variance that two corrupt signers add by searching 2^128 common seeds for rounding errors rho that lengthen y + rho,
    where they know the sum y of their nonces. Units of half a cell; y is taken 5% longer than its mean."""
    ys, ws = np.polynomial.hermite_e.hermegauss(40)
    ys, ws = ys * 1.05 * sqrt(2 * v) / 4092, ws / ws.sum()
    u = np.linspace(-2, 2, 801)
    mass = (2 - abs(u)) / (2 - abs(u)).sum()  # the sum of two uniforms on [-1, 1]
    moment = lambda t: float(ws @ np.log(np.exp(t * (2 * np.outer(ys, u) + u * u)) @ mass))
    rate = lambda x: -minimize_scalar(lambda t: moment(t) - t * x, bounds=(0, 1), method="bounded").fun
    return (brentq(lambda x: ps.n2 * rate(x) - 128 * log(2), 2 / 3 + 1e-6, 12) - 2 / 3) * 4092**2


def searched(row):
    """What this search takes from the rate of combining, on the fitted curve."""
    curve = hint_curve(row.ps.name)[0]
    return curve(row.hidden) - curve(sqrt(row.hidden**2 + lengthened(row.ps, row.v)))


def usable(row, f, c):
    """The mean chance that a well-formed attempt combines beside f raw corrupt nonces."""
    w, t, miss = _halves.weights(row.t, row.n)[:row.t] / row.d, row.t, short_miss(row)
    out = c - (t - f) * miss - 2.0**-36
    if f:
        joint = max(float(np.sum(w[list(x)].sum(axis=0) ** 2)) for x in combinations(range(t), f))
        own = long_bound(row, float(np.max(np.sum(w**2, axis=1))), row.v)
        out -= sqrt((1 - c) * (exp(long_bound(row, joint, t * row.v)) - 1)) + 2.0**-9 + CELLS * (f > 1)
        out -= f * min(exp((o - 1) * own / 2) * miss ** (1 - 1 / o) for o in range(2, 200))
    return out


def batch(row, k, delta, phi, f, chance, allowed):
    """Audits miss, and the good attempts number at most allowed(most abstentions of an honest signer)."""
    good, joint = phi**f * exp(-row.ln_m * (row.t - f)), {(0, 0): 1.0}
    for _ in range(row.t - f):
        one, new = binomial(k, delta), {}
        for (top, total), p in joint.items():
            for a, pa in enumerate(one[:9] + [sum(one[9:])]):
                key = (max(top, a), total + a) if a < 9 else (k, k)
                new[key] = new.get(key, 0) + p * pa
        joint = new
    few = [sum(p * sum(binomial(max(j - total, 0), good)[:allowed(top) + 1]) for (top, total), p in joint.items()) for j in range(k + 5)]
    out = sum(py * max(sum(comb(v, i) * comb(k + 4 - y, 4 - i) * few[v - i] for i in range(min(v, 4) + 1)) for v in (range(y + 1) if f else [y]))
              for y, py in enumerate(binomial(k + 4, chance)))
    return (1 + 2**-22) * out / comb(k + 4, 4) + (row.t - f) * 2**-20


def rates(row, k, c, b, phi):
    """-log2 of p_un and p_mix, the bound on mean batches, and -log2 of the chance that an honest signer is a suspect."""
    t, n, delta = row.t, row.n, put(phi, exp(row.ln_m), b) + ETA + short_miss(row) / exp(row.ln_m)
    worst = lambda cap: max(batch(row, k, delta, phi, f, usable(row, f, c), cap(f)) for f in range(min(n - t, t - 1) + 1))
    un, mix = worst(lambda f: lambda x: f * max(x - 1, 0)), worst(lambda f: lambda x: f * x)
    honest = k * delta * (1 - usable(row, 0, c) * exp(-t * row.ln_m)) ** (k - 1) + 2**-20
    down = lambda p: floor(-10 * log2(p)) / 10
    return down(un), down(mix), ceil(100 * ((1 - mix) ** -(n - t + 1) - 1) / mix) / 100, down(honest)


@cache
def disputes(t, n, named=frozenset()):
    """If pair keys are never opened: the most sessions that N - T absent or corrupt parties can spoil, each time naming
    one of them or a pair with a corrupt one, against the best choice of a signer set with no named party or pair."""
    fits = lambda g: any(all(x & set(bad if len(x) == 1 else few) for x in g) for bad in combinations(range(n), n - t)
                         for few in combinations(bad, min(n - t, t - 1)))
    best = None
    for s in combinations(range(n), t):
        if not any(x <= set(s) for x in named):
            moves = [named | {frozenset(x)} for size in (1, 2) for x in combinations(s, size)]
            worst = max((1 + disputes(t, n, canonical(g, n)) for g in moves if fits(g)), default=0)
            best = worst if best is None else min(best, worst)
    return best


def canonical(g, n):
    """One representative of the named sets under renaming of parties."""
    return frozenset(map(frozenset, min(sorted(tuple(sorted(p[v] for v in x)) for x in g) for p in permutations(range(n)))))


def whole(masked, c):
    """First-order K for whole pieces at the least holder, with the best width for each rank, from the masked row."""
    t, n = masked["t"], masked["n"]
    ranks = [comb(n - 1 - r, t - 1 - r) if n > t else 1 for r in range(t)]
    return attempts("masked", c * exp(-t * masked["ln_m"] * (sum(x ** (1 / 3) for x in ranks) / (t * masked["energy"] ** (1 / 3))) ** 1.5))


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    found = [r for r in json.load(open(os.path.join(here, "_rows.json"))) if r["set"] in (65, 87)]
    halves = {(r["set"], 3, 5): r for r in json.load(open(os.path.join(here, "_rows_halves.json")))}
    lines, table, named, ok = [], [], [], True
    for r in sorted(found, key=lambda r: (r["set"], r["t"], r["n"])):
        base = halves.get((r["set"], r["t"], r["n"]), r)
        row, c = parse(r["set"], base["line"], 32), base["c"]
        k = refit(row, c)
        small, (budget, outcome), (qb, phi, b) = attempts("flags", c * exp(-row.t * row.ln_m)), lam(row, k), rule(row, k)
        two, three = price(row, k, c, False), price(row, small, c, True)
        assert base is r or searched(row) < CELLS
        ok &= lam(row, k, 0.97)[0] > BUDGET  # control: a smaller M breaks the budget
        lines.append(f"{r['set']} | {row.t} {row.n} {k} {small} {row.v} {row.hidden} {round(row.ell)} {row.nom} {row.nu} {row.off} {row.nb} {qb} {phi} | "
                     f"{budget:.0f} | {log2(put(phi / 2**16, 1, b)):.1f} | {log2(outcome):.1f} | {log2(short_miss(row)):.2f}" + f" | searched {searched(row):.4f}" * (base is not r))
        table.append(f"{r['set']}, {row.t} of {row.n} | {r['m']:.3f}, {exp(row.ln_m):.3f} | {r['masked10']['k']}, {k}, {whole(r, r['c'])} | "
                     f"{r['masked10']['up'] / 1e3:.0f} | {two['up'] / 1e3:.0f}, {two['ahead'] / 1e3:.0f}, {two['down'] / 1e3:.0f} | "
                     f"{r['flags']['up'] / 1e3:.0f} | {three['up'] / 1e3:.0f}, {three['down'] / 1e3:.0f}, {three['rounds']:.2f}")
        named.append(f"{r['set']}, {row.t} of {row.n} | {c:.3f} | {phi / 2**16 * exp(row.ln_m):.3f} | " + "%.1f, %.1f, %.2f, %.1f | " % rates(row, k, c, b, phi / 2**16)
                     + "%.1f, %.1f, %.2f, %.1f" % rates(row, small, c, b, phi / 2**16) + f" | {disputes(row.t, row.n)}, {comb(row.n, row.t) - 1}")
    print("set | T N K0 K1 V hid lnMZ nom tilt off nb Qb Phi | Lambda | log2 of the shortfall, an outcome's cost, a miss of Short", *lines, sep="\n")
    print("set, T of N | M masked, clear | K masked, clear, whole pieces (first order) | masked kB up | clear kB up, ahead, down | "
          "bits first, masked kB up | clear kB up, down, rounds", *table, sep="\n")
    print("set, T of N | p_c | p_F M | mode 0: -log2 p_un, -log2 p_mix, mean batches, -log2 honest suspect | mode 1: the same | "
          "most spoiled sessions if only pairs are named, and if all signer sets are tried", *named, sep="\n")
    print("control seen" if ok else "control NOT seen")
