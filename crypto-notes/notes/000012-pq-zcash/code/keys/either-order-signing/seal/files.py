#!/usr/bin/env python3
"""files.py SLOT IMAGE [slots ..] : the circuit file of a seal whose slots hold the odd half SLOT alone, with SLOT.lane as its section 14.

The first code has at most the rate's inverse of the masked seal's format for as many slots. Folds, later code lengths and grinding
are borrowed from any of its formats. Each level then gets the fewest columns that pass the tests of that page's Lemma 3, and the shortest such format is kept."""
import os
import sys
from functools import cache
from math import isqrt

SEAL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../recursion/masked-wallet-aggregation")
sys.path[:0] = [SEAL + "/circuit", SEAL]
import build
from build import FORMATS, X, last, points_ok, sampled
from files import *
from formats import Z


def least(test, lo, hi):
    while hi - lo > 1:
        m = lo + hi >> 1
        lo, hi = (lo, m) if test(m) else (m, hi)
    return hi


@cache
def solve(l, R, nu, N, k, gq, gf, final):
    """(columns, seed pairs, advice), or None."""
    if final:
        tries = [(least(lambda A: last(R, N, k, 10**3, gq, gf, r, A), k + 3 * r, N), r) for r in range(2, min(63, 512 - k), 3)] if 2 <= k < 500 else []
    else:
        tries = []
        for j in {(N >> gf) * s // 16 for s in range(17, 50, 4)}:
            for D in 64, 128, 256, 448, 768, 1280, 2048:
                a = least(lambda a: sampled(l == 0, R, nu, N, k, 10**3, gq, gf, a, j, D), isqrt(N * (k - 1)), N // 2)
                tries += [(a + (R - 1) * j, a, j, D)] if a < N // 2 else []
    if not tries:
        return None
    best = min(tries)
    t = least(lambda t: points_ok(best[0], N, t, gq, not final), 1, 128)
    return (t, best[1] + 1, (best[0], 0, 0, 0, 0)) if final else (t, 0, sampled(l == 0, R, nu, N, k, t, gq, gf, *best[1:]))


def format_for(n, z):
    found = []
    _, _, N0, k0 = next(levels(n, 3, lv, Z)[0] for m, _, lv in FORMATS if m == n)
    for _, _, lv in FORMATS:
        _, nu, _, k = levels(n, 3, lv[:1], z)[0]
        lv = [(1, (N0 * k // k0 >> nu) << 4) + lv[0][2:]] + lv[1:]
        if sum(x[0] for x in lv[1:]) > nu - 5:
            continue
        shape = levels(n, 3, lv, z)
        if sum(s[0] for s in shape) < 17 or any(N <= 4 * k for _, _, N, k in shape):
            continue
        s = [solve(l, *x, y[3], y[4], l == len(lv) - 1) for l, (x, y) in enumerate(zip(shape, lv))]
        if all(s):
            size = sum(t * ((528 if l == 0 else 16 << R) + 32 * (lg(N) - lg(t))) for l, ((R, _, N, _), (t, _, _)) in enumerate(zip(shape, s))) + 32 * shape[-1][3]
            found.append((size, [y[:2] + (t,) + y[3:6] + (r,) for y, (t, r, _) in zip(lv, s)], [a for _, _, a in s], shape))
    return min(found)


def main(slot, out, *slots):
    program, lane = open(slot, "rb").read(), open(slot + ".lane", "rb").read()
    U = Program(program)
    z, build.LC, build.NRB = positions(U)[2], lg(-(-(U.ncall + -(-U.nhint // 12)) // 64)), lg(len(U.az) + len(U.fx))
    print(f"calls {U.ncall} hints {U.nhint} constraints {len(U.az) + len(U.fx)} positions {z}")
    records = advice = b""
    for n in map(int, slots or (128, 1024)):
        _, lv, a, shape = format_for(n, z)
        for (R, _, N, k), x in zip(shape, lv):
            print(f"slots {n}: folds {R} N {N} k {k} columns {x[2]} grinding {x[3]}, {x[4] + X} samples {x[5]} seed pairs {x[6]}")
        u = [0x6c616573, 1, X, n, 3, len(lv), 130, z, 1, 0, 1, 0] + [y for l, x in enumerate(lv) for y in list(x) + [15 * (l == 0)]]
        records += np.array(u + [0] * (60 - len(u)), "<u4").tobytes()
        advice += np.array(sum(map(list, a), []) + [0] * (30 - 5 * len(a)), "<u8").tobytes()
    sec = [b""] * 19
    sec[0], sec[4], sec[5], sec[9], sec[14] = records, program, build.schedule(U), advice, lane[:8] + bytes(8) + lane[16:]
    h = [0] * 128
    h[0], h[3], h[12], h[24:43] = 0x6567616d692d7170, 19, len(records) // 240, map(len, sec)
    open(out, "wb").write(np.array(h, "<u8").tobytes() + b"".join(s + bytes(-len(s) % 64) for s in sec))


if __name__ == "__main__":
    main(*sys.argv[1:])
