"""Yedoma on ML-DSA-44 and ML-DSA-87: the circuits of a batch against FIPS 204, and their counts.

Run:  python3 sets_yedoma_gates.py              (about ten minutes)
Each circuit runs in the clear on bits. Dealers' numbers include the largest and the second names of residues. Planted faults must fail.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

import exact_seeds_gates as XG
from _sets_yedoma import *
from exact_seeds_gates import check, enter, number, wires

rng = XG.rng


def offsets(mat, width, extra=None):
    c = Circuit(1); ex = [[([(0, 0)] * len(b), h) for b, h in extra]] * mat["k"] if extra else None
    return [o for _, _, o in lines(c, mat, fresh(mat, width), 2**width - 1, ex)]
def made(mat, targets, m, width, n, extra=None): return enter(mat, [0] * mat["k"], offsets(mat, width, extra), targets, m, width, n)


def truth(P, s):
    """High bits, signed distance, the flag and the lone point, from Decompose."""
    C = P.S.CELLS; w = ((Q - 1) // 2 - s) * pow(C, -1, Q) % Q; r1, r0 = P.S.decompose(w); kap, lone = P.S.G2 - r0, s == Q - 1
    lo, hi = (4096, 4096) if P.name == 87 else (16384, 8192)
    near = (s < hi) | (s >= Q - 1 - lo)
    return np.where(lone & (P.name == 44), 43, r1), np.where(s < hi, kap, kap - P.G), near, lone


def run_rounding(P, mat, s_all, fault=None, spread=False):
    plus, wrong = mat["dealers"] == 2 and mat.get("set"), 0
    for at in range(0, len(s_all), 1 << 20):
        s0 = s_all[at:at + (1 << 20)]; n = len(s0); S = [(s0 * (2 * i + 1) + 7919 * i) % Q if len(s_all) == Q else np.roll(s0, 17 * i) for i in range(mat["k"])]
        V = made(mat, S, Q, 23, n); V[-1] += 8191 * bool(plus); c = Circuit(n, fault)
        for s, (T, _, _) in zip(S, lines(c, mat, [wires(v, 23) for v in V], 2**23 - 1)):
            w1, near, pay = rounding(c, pad(T, 24), P, plus, spread); r1, a, isnear, lone = truth(P, s); num = lambda ws: number(c, ws, n)
            if P.name == 87:
                got, A = num(w1), 256 * (1 - num(pay[9:])) + num(pay[:8]) + num(pay[8:9])
                good = np.where(lone, (num(pay[:8]) == 255) & (num(pay[8:]) == 3), (A - 256 == a) & ~((num(pay[:8]) == 255) & (num(pay[8:9]) == 1)))
            else:
                got, side = num(w1[:2]) + 4 * np.array(c.names)[num(w1[2:])], num(pay[13:])
                A = num(pay[:11]) - num(pay[11:12]) + 2048 * np.where(side == 1, 1 - num(pay[12:13]), 2); mark = (num(pay[:11]) == 0) & (num(pay[11:12]) == 1)
                good = np.where(lone, mark & (side == 0), (A == 11 * a + (r1 >> 2) + 4096) & ~mark & ((side == 0) | (num(pay[11:12]) == 0)))
            wrong += int(((got != r1) | (num([near]) != isnear) | (isnear & ~good)).sum())
    return wrong


def run_nonce(P, mat, s_all, first, fault=None):
    wrong, h0 = 0, P.near[0] // 2
    for at in range(0, len(s_all), 1 << 20):
        s0 = s_all[at:at + (1 << 20)]; n = len(s0); S = [(s0 * (2 * i + 1) + 7919 * i) % Q if len(s_all) == Q else np.roll(s0, 17 * i) for i in range(mat["k"])]
        V = made(mat, S, Q, 23, n); c = Circuit(n, fault)
        for s, x in zip(S, lines(c, mat, [wires(v, 23) for v in V], 2**23 - 1, raw=first)):
            U, h, near, k0 = nonce_first(c, x, P) if first else nonce(c, pad(x[0], 24), P)
            hh, u = (s + k0) >> P.nb & 2**(23 - P.nb) - 1, (s + k0) % P.Y
            wrong += int(((number(c, h, n) != hh) | ((hh > 0) & ((number(c, U, n) != u) | (number(c, [near], n) != ((u < h0) | (u >= P.Y - h0)))))).sum())
    return wrong


def run_digit(P, mat, bits, win=None):
    n = P.p * 300; S = [(np.arange(n) * (2 * i + 1) + i) % P.p for i in range(mat["k"])]
    V = made(mat, S, P.p, P.n, n); c, wrong = Circuit(n), 0
    for s, (T, hi, _) in zip(S, lines(c, mat, [wires(v, P.n) for v in V], 2**P.n - 1)):
        w = win or window(P, bits, hi >> P.n); d, h = digit(c, pad(T, P.n), bits, P, w); top = number(c, h[w - P.n:], n)
        wrong += int(((top != (s + 3) >> w) | ((top > 0) & (number(c, d + h, n) != s + 3))).sum())
    return wrong


def run_slot(P, mat, kind, fault=None):
    """All payloads under both names, with shifts: the mark is the verdict of FIPS 204 on a flagged place, and 0 in an empty slot. The live values of a cell are p in a row."""
    B, eleven = P.S.BETA, P.name == 44 and kind == "w"
    if eleven:
        X = np.arange(-16384, 8192); a, w1 = X // 44, X % 44; A = (X + 16384) >> 2
        up, two = X >= 0, (X >= 0) & (X < 8191); first, second = (A & 2047) | np.where(A < 2048, 3, np.where(A < 4096, 2, 0)) << 12, ((X + 1 >> 2) & 2047 | ((X + 1) % 4 == 0) << 11)[two]
        pay = np.concatenate([first, first[up] | 1 << 12, second, second | 1 << 12, [3 << 11, 0]])      # side 0 under both parities, and the lone point as the rounding gives it
        a, w1 = (np.concatenate([v, v[up], v[two], v[two], [0, 0]]) for v in (a, w1)); live = np.concatenate([X >= 2180 - 16384, np.ones(8192 + 2 * 8191, bool), [False, False]])
    else:
        A = np.arange(512); a = A - (256 if kind == "w" else 255); pay = A & 255 | (A < 256) << P.width[kind == "w"] - 1; live = A <= 508
        if kind == "w": two = np.arange(250, 256); pay, a, live = np.concatenate([pay, two - 1 | 3 << 8]), np.concatenate([a, two - 256]), np.concatenate([live, two > 0])
        pay, a, live = np.concatenate([pay, [255 | 3 << 8 if kind == "w" else 0, 0]]), np.concatenate([a, [0, 0]]), np.concatenate([live, [False, False]]); w1 = 0 * a
    m = len(a); lone = (np.arange(m) == m - 2) & (kind == "w"); nu = (np.arange(m) < m - 2) | lone
    row = all(np.ptp(v) == P.p - 1 and len(v) == P.p for v in (np.unique(a[live & (w1 == x)]) for x in np.unique(w1)))
    e = np.concatenate([[-B, B, 0], rng.integers(-B, B + 1, 5 if eleven else 60)]); i, e = (x.ravel() for x in np.meshgrid(np.arange(m), e)); n = len(i)
    c = Circuit(n, fault); root, lam, ex = trim(c, wires(nu[i] * 1, 1)[0], wires(pay[i], P.width[kind == "w"]), ONE, kind, P)
    zeta = [rng.integers(0, P.p, n) for _ in range(mat["k"])]; V = made(mat, [(absorb(P, kind) - z) % P.p for z in zeta], P.p, P.n, n, ex); wrong = int(not row)
    fail = nu[i] & (lone[i] | (np.abs(a[i] + e) <= B))
    for z, (T, _, _) in zip(zeta, lines(c, mat, [wires(v, P.n) for v in V], 2**P.n - 1, [ex] * mat["k"])):
        lo, hi = tables(c, fold(c, pad(T, P.n), P.n, P.n + 1), root, P); LO, HI = (np.array([number(c, [x], n) for x in v]) for v in (lo, hi))
        v = z + (11 * e - (w1[i] >> 2) if eleven else e); X = (HI.argmax(0) * 32 + LO.argmax(0) + v) * (pow(11, -1, P.p) if eleven else 1)
        F = (HI.sum(0) * LO.sum(0) * ((X + B) % P.p < P.fail) + number(c, [lam], n)) % 2
        wrong += int(((F != fail) | (HI.sum(0) != live[i]) | (LO.sum(0) != 1)).sum())
    return wrong


def run_key(P, mat):
    n = 1 << 16; W = [rng.integers(0, 2**21, n) for _ in range(mat["k"])]; W[0][:2] = 0, 2**21 - 1
    V = made(mat, [w + 2**21 - 8191 for w in W], Q, 23, n); c = Circuit(n)
    wrong = sum(int((number(c, fold(c, pad(T, 24), 23, 21), n) != w).sum()) for w, (T, _, _) in zip(W, lines(c, mat, [wires(v, 23) for v in V], 2**23 - 1)))
    z, x = [rng.integers(0, P.p, n) for _ in range(mat["k"])], rng.integers(0, 8, n); ex = [(wires(x, 3), 7)]; V = made(mat, [-a % P.p for a in z], P.p, P.n, n, ex)
    for a, (T, hi, _) in zip(z, lines(c, mat, [wires(v, P.n) for v in V], 2**P.n - 1, [ex] * mat["k"])):
        assert hi >> P.n <= 19; h = digit(c, pad(T, P.n), 0, P, 6)[1]; s = (x - a) % P.p + 3
        wrong += int(((number(c, h[6:], n) != s >> 6) | ((s >= 64) & (number(c, h, n) != s))).sum())
    return wrong


def hints_rule(P):
    """The rule for hints against MakeHint, on all cells, at the edges of the passing range and of each hint."""
    S, wrong = P.S, 0
    for e in np.concatenate([[-S.G2 + 1, S.G2 - 1, -S.BETA - 1, S.BETA + 1, 1, -1, 0], rng.integers(-S.G2 + 1, S.G2, 40)]):
        u = np.unique(np.clip(np.concatenate([x + np.arange(-3, 4) for x in (S.BETA + 1, P.G - S.BETA - 1, e, P.G + e)]), S.BETA + 1, P.G - S.BETA - 1))
        for w1 in range(S.CELLS):
            r = (P.G * w1 + S.G2 - u) % Q; want = S.high_bits(r + e) != S.high_bits(r)
            wrong += int((want != np.where(e > 0, u < e, (e < 0) & (u >= P.G + e + (w1 == 0)))).sum()) + int((S.high_bits(r) != w1).sum())
    return wrong


if __name__ == "__main__":
    if "--counts" not in sys.argv:
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(["cc", "-O2", "-o", d + "/codes", str(Path(__file__).resolve().parent / "_exact_codes.c")], check=True); XG.Q = XG.P = 509
            for k, m in CODES.items():
                if "circ" in m: r = XG.ranks(m, d + "/codes")[1]; check(f"code {k}: rank is full off each of {r[0]} sets, modulo 509", r[1] == 0)
                elif m["k"] > 1: check(f"code {k}: distance f + 1 modulo 509", XG.distance(m, 509) == k[1] + 1)
            r = XG.ranks(circulant(11, 5, 5, [], [(1, 1), (1, 1), (7, 1)]), d + "/codes")[1]; check(f"the code for (11, 5) of the robust form, {r[0]} sets", r[1] == 0)
            r = XG.ranks(circulant(13, 6, 2, [], [(1, 1), (1, 1), (3, 1)]), d + "/codes")[1]; check(f"the code for (13, 6) of the specification, {r[0]} sets", r[1] == 0)
            check("control: the code for (17, 8) with one term less loses rank", XG.ranks(CODES[17, 8], d + "/codes", True)[1][1] > 0); XG.Q, XG.P = Q, 1021
        every = np.arange(Q); edge = np.unique(np.concatenate([np.arange(280000), np.arange(Q - 30000, Q), np.arange(2**20 - 9000, 2**20 + 600), np.arange(31 * 2**18 - 9000, 31 * 2**18 - 7000), rng.integers(0, Q, 50000)]))
        for P in (Par(87), Par(44)):
            for k, m in CODES.items():
                s = every if k in ((3, 1), (5, 2), (9, 4)) else edge; name = "all residues" if s is every else "edges"
                check(f"{P.name}, rounding {k}, {name}: w1, flag and distance are those of Decompose", run_rounding(P, m, s) + (run_rounding(P, m, edge, None, True) if k == (3, 1) else 0) == 0)
                check(f"{P.name}, nonce {k}, {name if P.name == 44 else 'edges'}", run_nonce(P, m, s if P.name == 44 else edge, place_counts(P, k)["nonce"]["first"]) == 0)
                check(f"{P.name}, digits, slots and key {k}", sum(run_digit(P, m, b) for b in (4, 5, 6)) + run_slot(P, m, "w") + run_slot(P, m, "y") + run_key(P, m) == 0)
            for x in "wKF":
                o = sort_counts(P, x); w, good, _ = XG.run_sort(*P.parts[x][:2], o["g"], list(o["fan"]), o["caps"], o["late"], P.width[x == "w"])
                check(f"{P.name}, sorting part {x}: 1500 cases, {good} within all caps", w == 0 and 300 < good < 1450)
            check(f"{P.name}, the rule for hints is MakeHint", hints_rule(P) == 0)
            m, one = CODES[9, 4], CODES[3, 1]
            faults = [(f, run_rounding(P, m, edge, f)) for f in (("once more", "t0", "wrap") if P.name == 87 else ("t0", "wrap", "borrow"))] + [("once more, f = 1", run_rounding(P, one, edge, "once more"))] * (P.name == 87)
            if P.name == 44: faults.append(("the lone point reads parity 0", run_slot(P, m, "w", "parity")))
            for name, w in faults + [("flag", run_nonce(P, m, edge, False, "flag")), ("trim", run_slot(P, m, "w", "trim")), ("lone", run_slot(P, m, "w", "lone")), ("five digits first at a top of 16", run_digit(P, CODES[25, 12], 5, 5))]:
                check(f"control, {P.name}: the fault '{name}' gives {w} wrong outputs", w > 0)
    for P in (Par(65), Par(87), Par(44)):
        print(f"\nML-DSA-{P.name}: kept bits (entered bits) for a place of a nonce, a rounding, digits of 5 and 6 bits, masks for w and y; key: bits, residues; rounds to the top and to the flag")
        for k in ((3, 1), (5, 2), (7, 3), (9, 4), (17, 8), (25, 8), (25, 12)):
            x, y = place_counts(P, k), key_counts(P, k); a, b = x["nonce"], x["rounding"]
            print(f"{k}: {a['kept']:.0f} ({a['in_q']:.0f}); {b['kept']:.0f} ({b['in_q']:.0f}); {x['digit', 5]['kept']:.0f}, {x['digit', 6]['kept']:.0f} ({x['digit', 5]['in_p']:.0f}); {x['mask', 'w']['kept']:.0f}, {x['mask', 'y']['kept']:.0f}"
                  f" | {y['kept'] + y['open1']:.0f}, {y['prod_q'] + y['open_q']:.1f} | {a['top']}, {b['flag']}")
        for x in "wKF": o = sort_counts(P, x); print(x, P.parts[x], ": kept", int(o["kept"]), "rounds", o["last"], "blocks of", o["g"], "fan", o["fan"], "caps", o["caps"], "prefixes", o["late"])
    sys.exit(1 if XG.bad else 0)
