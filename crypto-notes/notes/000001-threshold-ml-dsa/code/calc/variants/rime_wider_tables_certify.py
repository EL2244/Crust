"""Certifies the five accept tables of code/rime-wider, and the other constants of proofs/rime-wider-tables.md.

Run: python3 rime_wider_tables_certify.py   (under a minute)

Rows and tables are read from the crate's source. Each logarithm is to the base 2 and is an upper bound, rounded up.
The orders are 181.02 and 256.001, so the bounds also serve 181, 2^7.5 and 256.
"""
import random
import re
import sys
from math import lcm, log
from pathlib import Path

from _table_certificate import *

SRC = Path(__file__).resolve().parents[2] / "rime-wider" / "src"
params, tables = ((SRC / f).read_text() for f in ("params.rs", "tables.rs"))
ROWS = [[int(x.replace("_", "")) for x in r.split(",")] for r in re.findall(r"\[([\d_,\s]+)\]", params.split("const RAMP:")[1].split("= [")[1].split("];")[0])]
NAMES = re.findall(r"=> \(tables::(\w+)\.to_vec\(\), (\d+)\)", params)
LAST = (10, 9, 13, 17, 17)       # the last count of honest signers of each table
ORDERS = (Fr(9051, 50), Fr(256001, 1000))
PV, V0, HARD = 2**31 + 2**59 + 2**87 + 2**115, 2 * 1183**2, (Fr(704, 100) ** 2 * 2**20, Fr(1403, 1000) ** 2 * 2**20)
rng, bad = random.Random(1), 0


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text, flush=True)


def label(row):
    return "%d of %d%s" % (row[0], row[1], ", family" if row[3] else "")


def theta(w):
    """An upper bound on 2 (exp(-2 pi^2 w) + exp(-8 pi^2 w) + ...)."""
    x = exp(-2 * PI * PI * w)
    return 2 * x / (1 - x)


def exact(T, w, x, s):
    """E delta(x + s zeta) as an interval, for fractions x and s."""
    c = 1 - s * s
    mean_w = Fr(w[0], 2**64) + sum(cdf((x - T.B * c + 10 - Fr(k, T.m)) / s) * Fr(b - a, 2**64) for k, (a, b) in enumerate(zip(w, w[1:])))
    return exp(T.B * x - T.B**2 * c / 2) / T.p * mean_w - 1


def least(T, h, gamma=1):
    """An interval whose lower end lies under L."""
    low = [(T.d2 if c == 1 else sum(s * c**j for j, s in enumerate(T.sq) if j)).sqrt() for c in (Fr(r, h) * gamma for r in range(1, h + 1))]
    return sum(comb(h, r) * v**r for r, v in enumerate(low, 1))


def misses(T, h):
    """Whether alpha^2 L^2 / 2, which each bracket of the bound reaches, lies above 2^-59 at order 256."""
    return (2**15 * least(T, h) ** 2).lo > ONE >> 59


print("1. Tables")
for row, last in zip(ROWS, LAST, strict=True):
    (t, n, f), (name, m), K = row[:3], NAMES[row[18]], row[17]
    w = [int(x, 16) for x in re.findall(r"0x([0-9a-f]+)", tables.split("const %s:" % name)[1].split("];")[0])]
    B, m = Fr(row[13], row[14]), int(m)
    T = Table(B, m, w)
    x = {h: T.xi(h, ORDERS) for h in range(t - f, last + 1)}
    top = [max(log2_up(v[0][k]) for v in x.values()) for k in (0, 1)]
    flag = [log2_up(T.flag(a)) for a in ORDERS]
    nats = [(2 ** (66 + v) + t * K * 2**64 * (2**g + 257 * 2.0**-108.99)) / a for a, v, g in zip((181, 256), top, flag)]
    print("%s, f = %d, %s: B %s, %d cells a unit, p %.6f, slope %.4f, variation %.2f, largest R under %.4f" % (
        label(row), f, name, B, m, T.p.near(), (-log(T.p.near()) - float(B) ** 2 / 2) / float(B), T.vary, 1.00005 + T.over[-1]))
    print("  log2 Xi(h) at both orders: " + ", ".join("%d: %.2f/%.2f" % (h, *map(log2_up, v[0])) for h, v in x.items()))
    print("  log2 Xi* %.2f/%.2f; log2 f_F %.2f/%.2f; at 2^64 sessions Lambda / alpha is under %.3f/%.3f nat at orders 181/256, and Game 9 loses under %.3f bits at 2^-192"
          % (*top, *flag, *(v + 0.0005 for v in nats), 0.0005 + min(192 / a + v / log(2) for a, v in zip((181, 256), nats))))
    check("log2 D_0 %.2f, log2 (L + L_D / 2) %.2f at most, log2 of the mean of an accepted score plus B %.2f" % (
        log2_up(T.D0), max(log2_up(v[1]) for v in x.values()), log2_up(T.sq[1].sqrt())),
        T.D0.hi * 5 <= 2 * ONE and all(v[1].hi <= ONE for v in x.values()) and log2_up(T.sq[1].sqrt()) <= -45 and t <= last and max(nats) < 0.48)
    fewer = log2_up(T.xi(t - f - 1, ORDERS[1:])[0][0])
    M = Table(B, m, [v + 2**34 * (k == len(w) // 2) for k, v in enumerate(w)])
    moved = log2_up(M.xi(t - f, ORDERS[1:])[0][0])
    check("the table meets 2^-59 at the second order; controls: one honest signer fewer gives %.2f, the entry above 0 moved by 2^-30 gives %.2f, and both main terms pass 2^-59"
          % (fewer, moved), top[1] <= -59 < min(fewer, moved) and misses(T, t - f - 1) and misses(M, t - f))
    if t - f == 4:
        check("the squared norm of delta is above 2^-20.99, so three honest signers give Lambda / alpha above 4 alpha at 2^64 sessions", T.d2.lo ** 100 >= ONE**100 >> 2099 and T.d2.lo ** 3 << 65 > 4 * ONE**3)
        gamma = 1 - Fr(V0, row[12])
        low = least(T, 3, gamma).lo
        check("with the sharper damping at the row's gamma, log2 Xi(4) is %.2f/%.2f; L at three is above 2^-35.51, which gives Lambda / alpha above alpha / 65"
              % tuple(map(log2_up, T.xi(4, ORDERS, gamma)[0])), low**100 >= ONE**100 >> 3551 and 65 * low**2 << 65 > ONE**2)
    s = Fr(1, 2) if t - f == 4 else Fr(2, 3)
    near, U = T.smoothed(1 - s * s), T.envelope(1 - s * s)
    on = max(abs(exact(T, w, Fr(i, G), s).near() - near[N + i]) for i in rng.sample(range(-N, N), 3))
    off = [Fr(rng.randrange(-70000, 70000), 9973) for _ in range(3)]
    check("at s = %s the smoothed values on the grid err by under 2^-40 at three points, and three points off the grid lie under the envelope" % s,
          on < 2.0**-40 and all(exact(T, w, y, s).size().up() <= U[(abs(y) * G).__floor__()] for y in off))

tops = [rng.randrange(-14 * 10**6, 14 * 10**6) for _ in range(300)]
check("fast_cdf lies within 2^-41 of the series at 300 points",
      max(abs(a - cdf(Fr(3 * b, 2 * 10**6)).near()) for a, b in zip(fast_cdf(np.array(tops), 10**6, Fr(4, 9)), tops)) < E_PHI)

print("2. The rule on integers")
ratio = (1 + theta(Fr(2**31, 1 + 2**28))) ** 3 / (1 - Fr(1, 24 * PV)) - 1
check("the pad: its masses are under 1 + 2^%.2f times those of the rounded normal, and the score moves by under 2^%.2f" % (log2_up(ratio), log2_up(1 / (2 * I(PV).sqrt()))),
      log2_up(ratio) <= -118 and 4 * PV >= 2**116)
pad_most = 13 * (isqrt(2**31) + 1) * (1 + 2**14 + 2**28 + 2**42)
for row in ROWS:
    (t, n), V, b, d, m = row[:2], row[12], row[13], row[14], int(NAMES[row[18]][1])
    D, Z = 1024 * lcm(*range(1, min(n - t + 1, t) + 1)), 32 * V
    left, right = (pad_most * m * b * D * Z) ** 2, PV * (700 * m * b * D * Z) ** 2
    same = True
    for trial in range(300):
        E = rng.randrange(32 * b * b * (V - V0) * D * D // (d * d) + 1)
        pad = rng.choice((0, 1, -1)) if trial < 30 else rng.randrange(-12 * isqrt(PV), 12 * isqrt(PV))
        Pw = rng.randrange(-11, 12) * b * D * Z // d if trial < 30 else rng.randrange(-6 * isqrt(E * Z) - 1, 6 * isqrt(E * Z) + 1)
        side = pad * abs(pad) * m * m * Z * (b * b * D * D * Z - d * d * E)
        cell = sum(side >= PV * g * abs(g) for g in ((j - 10 * m) * b * D * Z - m * d * Pw for j in range(20 * m + 1)))
        score = (Fr(Pw, D * Z) + (I(Fr(b * b, d * d) - Fr(E, D * D * Z)) / PV).sqrt() * pad) * Fr(d * m, b) + 10 * m
        same &= min(max((score.lo >> P) + 1, 0), 20 * m + 1) <= cell <= min(max((score.hi >> P) + 1, 0), 20 * m + 1)
    check("%s: the sides of step 3 of Accept have at most %d and %d bits; its count is the cell of the score on 300 inputs" % (label(row), left.bit_length(), right.bit_length()),
          max(left, right) < 2**384 and same)

print("3. The hidden sum on the grid, in squared steps of the grid")
check("theta(4) is under 2^%.2f, and ln 2 lies between 0.69314 and 0.69315" % log2_up(theta(4)),
      log2_up(theta(4)) <= -112.9 and exp(Fr(69314, 10**5)).hi <= 2 * ONE <= exp(Fr(69315, 10**5)).lo)
for row in ROWS:
    t, n, f, family, size = row[:5]
    g, H = n - t + 1, family or comb(n - f, t - 1 - f)
    k2 = [1 / (Fr(1, v) + Fr(comb(g, size), s)) for v, s in zip(row[5:7], row[7:9])]
    lt = (2 - PI * PI * min(k2) / Fr(69315, 10**5)).hi // ONE + 1
    emb = log2_up(2816 * (3 * H * I(Fr(1, 2**700)) + exp(-Fr(1128, 10) * Fr(69314, 10**5))))
    wide = family or all(Fr(1, H * v) + Fr(comb(g, size) ** 2, comb(n - f, size) * s) <= 1 / r for v, s, r in zip(row[5:7], row[7:9], HARD))
    check("%s: kappa at least %d and %d; log2 theta(kappa^2 / 2) under %d; log2 Lambda_emb under %.2f%s" % (
        label(row), *(isqrt(int(v)) for v in k2), lt, emb, "" if family else "; the hidden sum keeps variance 1 in both parts, in fractions"),
        lt <= -16000 and emb <= -101 and bool(wide))
sys.exit(bad > 0)
