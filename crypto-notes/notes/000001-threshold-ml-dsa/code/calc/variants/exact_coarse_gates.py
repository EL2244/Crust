"""Coarse lines with an exact mend: checks on bits against FIPS 204.

Run:  python3 exact_coarse_gates.py              (about ten minutes)
Pools run in the clear, on many cases at once. Dealers enter the largest numbers, zeros, extreme low digits and second names, as cheaters may. Planted faults must fail.
"""
import sys

import numpy as np

from _exact_coarse import *
from _exact_gates import CODES_P, P as PRIME
from exact_coarse_costs import POOLS
from exact_seeds_gates import enter, number, shape as pshape, solve, true_rounding, wires

rng, bad = np.random.default_rng(2), []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)
def mask(b): return wires(b.astype(np.int64), 1)[0][0]


def numbers(code, P, target, mode, fixed=None):
    """Numbers of one group whose lines meet the targets modulo q. fixed: one draw of the numbers that absorb nothing serves all cases."""
    E, kM, n, radix = matrix(code), code["k"] * code["M"], len(mode), P["radix"]; cols = len(E[0])
    S = [cols - 1] if code.get("lead") else list(range(kM)); inv = solve([[E[s][d] for d in S] for s in range(kM)], Q)
    B = rng.integers(0, 2**23, (cols, n)); B[:, mode == 0] = 2**23 - 1; B[:, mode == 1] = 0
    for m, x in ((2, np.where(rng.integers(0, 2, (cols, n)), 2**23 - 1, 0)), (3, np.where(rng.integers(0, 2, (cols, n)), B | 4095, B & ~4095))): B[:, mode == m] = x[:, mode == m]
    if fixed is not None: B = np.repeat(B[:, fixed:fixed + 1], n, 1)
    val = lambda b: 1023 * (b >> 10) + (b & 1023) if radix else b
    rest = [(target[s] - P["off"][s // code["M"]] - sum(E[s][d] * val(B[d]) for d in range(cols) if d not in S and E[s][d])) % Q for s in range(kM)]
    for i, d in enumerate(S):
        v, two = sum(inv[i][s] * rest[s] % Q for s in range(kM) if inv[i][s]) % Q, rng.integers(0, 2, n) == 1
        if radix: phi = np.minimum(v // 1023, 8191); phi = np.where(two & (v % 1023 == 0) & (phi > 0) & (v < Q - 1), phi - 1, phi); B[d] = phi << 10 | (v - 1023 * phi)
        else: B[d] = np.where(two & (v + Q < 2**23), v + Q, v)
    return [[wires(B[b * code["M"] + j], 23) for j in range(code["M"])] for b in range(code["t"])]


def fill(sizes, lines, keep, nb):
    """Kept lines fill the parts in order. Gives for each line and case its part (or -1) and place, and the public bits."""
    rank = np.cumsum(keep, 0) - 1; ends = np.cumsum(sizes); part = np.searchsorted(ends, rank, "right"); part = np.where(keep & (part < len(sizes)), part, -1)
    place = rank - np.concatenate([[0], ends])[np.maximum(part, 0)]
    return part, place, {x: ([mask(part[i] == u) for u in range(len(sizes))], [mask((part[i] >= 0) & (place[i] >> b & 1 == 1)) for b in range(nb)]) for i, x in enumerate(lines)}


def run(cfg, kind, n, s=None, dense=9, fault=None, spread=False, J=14, slots=6, force=False, prefix=None):
    """One small pool with two parts. Counts wrong outputs in the cases in which no cap is passed, tops that are not zero in the others, and bits ok' that differ from a count of the flags.
    prefix: the first part reads the wide slots under the cap of the first child of the root. True: it gives no output if its last line lies beyond this child."""
    name, cuts, w, radix, _, U = cfg; code = NAMED[name]; P = plan(code, cuts, kind, w, radix); assert P["ok"] or force
    per = code["k"] * code["M"]; G = -(-96 // per); N = G * per; k0 = 8192 + k1(P["K"]); B = G // U if per == 1 else G * code["k"] * U
    if s is None:
        s, hit, edge = rng.integers(0, Q, (N, n)), rng.random((N, n)) < dense / N, rng.random((N, n)) < 0.3
        if kind == "w": s = np.where(hit, np.where(edge, rng.choice([-8194, -8193, -8192, -17, -16, -2, -1, 0, 1, 15, 16, 8191, 8192], (N, n)), rng.integers(-50000, 50000, (N, n))) % Q, s)
        else:
            e = np.where(edge, rng.choice([-513, -512, -511, -1, 0, 1, 511, 512], (N, n)), rng.integers(-5000, 5000, (N, n)))
            s = np.where(hit, (rng.integers(1, 9, (N, n)) * 2**20 + e - k0) % Q, np.where(rng.random((N, n)) < 0.01, rng.integers(0, 200000, (N, n)), s))
    else: s = np.resize(s, (N, n))
    mode = rng.integers(0, 8, n); V = [numbers(code, P, s[g * per:(g + 1) * per] + (sigma(P["K"], radix) if kind == "w" else 0), mode) for g in range(G)]
    c, at, sizes = Circuit(n, fault), {}, (N // 2, N - N // 2) if kind == "w" else (N // 3, N // 2) if prefix is None else (int(N * 0.43), N // 3)
    def pub(c, out):
        keep = np.array([number(c, v, n) > 0 for v in out.values()]) if kind == "y" else np.ones((N, n), bool)
        at["part"], at["place"], where = fill(sizes, out, keep, 7); return where, [J if prefix is None else 5, J], 0
    fan, caps, late = ([2, -(-B // 2)], [6, 9, J], None) if prefix is None else ([B // 2, 2], [6, J, J], [5, J])
    out, ok, ent = pool(c, code, cuts, kind, V, J, U, fan, caps, late, w, pub, radix, spread)
    good, got = number(c, [ok], n) == 1, np.array([number(c, v, n) for v in out.values()])
    if kind == "w": want, kap = true_rounding(s); lone = s == Q - 1; near = (s < 8192) | (s >= Q - 8193); A = np.where(lone, 512, np.where(s < 8192, kap, kap - 523776) + 512)
    else: want, u = (s + k0) >> 20 & 7, (s + k0) % 2**20; near = (u < 512) | (u >= 2**20 - 512); A, lone = (u + 512) % 1024, near & False
    level = [sum(number(c, [x], n) for x in b) for b in c.flags]; room = np.all([x <= caps[0] for x in level], 0)      # the flags of each block, node and prefix, against the caps
    for i, m in enumerate(fan):
        runs = [np.cumsum(level[u:u + m], 0) for u in range(0, len(level), m)]; level = [x[-1] for x in runs]
        room &= np.all([x <= (late[k] if late and i == len(fan) - 1 else min(J, caps[i + 1])) for r in runs for k, x in enumerate(r)], 0)
    wrong, col = int((good != room).sum()) + int((good & (got != want)).sum()) + int((~good & (got > 0)).sum()) * (kind == "y"), np.arange(n)
    for u in range(2):
        okp, sl = compact(c, [e[0][u] for e in ent], [e[1] for e in ent], slots, 3, 2)
        on = (at["part"][N // 2:] != 0).all(0) if prefix and u == 0 else good | True
        mine = near & (at["part"] == u); cnt, order = mine.sum(0), np.argsort(~mine, axis=0, kind="stable"); use = good & on & (cnt <= slots)
        wrong += int((good & on & ((number(c, [okp], n) == 1) != use)).sum())
        for j, (nu, pay) in enumerate(sl):
            real, i = use & (cnt > j), order[j]
            wrong += int((good & on & (number(c, [nu], n) != real)).sum())
            wrong += int((real & ((number(c, pay[:7], n) != at["place"][i, col]) | (number(c, pay[7:17], n) != A[i, col]) | (number(c, pay[17:], n) != lone[i, col]))).sum())
    return wrong, int(good.sum())


def span(cfg, kind, tries=6):
    """All numbers but those that absorb stay fixed, and the residue of one line runs over a range. The flagged residues must lie in an interval of the stated length."""
    name, cuts, w, radix, _, U = cfg; code = NAMED[name]; P = plan(code, cuts, kind, w, radix); per, n, worst = code["k"] * code["M"], 1 << 17, 0
    for t in range(tries):
        line = int(rng.integers(per)); s = np.repeat(rng.integers(0, Q, (per, 1)), n, 1); e = np.arange(n) - n // 2
        s[line] = (e if kind == "w" else 3 * 2**20 - 8192 + e) % Q
        V = numbers(code, P, s + (sigma(P["K"], radix) if kind == "w" else 0), np.full(n, t % 5), 0); c = Circuit(n)
        T = tops(c, code, V, cuts)[code["outs"][line // code["M"]]][line % code["M"]]; T = T + [ZERO] * (23 + max(P["K"].bit_length(), 1) - len(T))
        hit = e[number(c, [(flag_w(c, T, P["cut"], w, radix) if kind == "w" else flag_y(c, T, P["cut"], w))[0]], n) == 1]; worst = max(worst, int(hit.max() - hit.min() + 1))
    return worst, P["tight"]


def slot(code, kind, fault=None):
    """All payloads and shifts: lambda plus the table must be the verdict of FIPS 204 for a near place, and 0 for an empty slot."""
    mp = CODES_P[code]; A, e = [x.ravel() for x in np.meshgrid(np.arange(-1, 1025), np.arange(-196, 197, 7 if fault else 1))]; n = len(A)
    lone = (A == 1024) & (kind == "w"); nu = ((A >= 0) & (A < 1024)) | lone; A = np.where(lone, 512, np.where(nu, A, 0))
    sh = pshape(mp, 10, [(10, 0)]); zeta = [rng.integers(0, PRIME, n) for _ in range(mp["k"])]; back = 515 if kind == "w" else 514
    V = enter(mp, sh["flips"], sh["offs"], [(-z - back) % PRIME for z in zeta], PRIME, 10, n); c = Circuit(n, fault); aw = wires(A, 10)
    root, lam = trim2(c, wires(nu * 1, 1)[0], aw, wires(lone * 1, 1)[0] if kind == "w" else ZERO); wrong = 0
    fail = nu & (lone | (np.abs(A - back + 3 + e) <= 196))
    for z, (T, _, _) in zip(zeta, lines(c, mp, [wires(v, 10) for v in V], 1023, [[(aw, 1023)]] * mp["k"], sh["flips"])):
        lo, hi = tables(c, fold(c, T + [ZERO] * (10 - len(T)), 10, 11), root)
        LO, HI = np.array([number(c, [x], n) for x in lo]), np.array([number(c, [x], n) for x in hi])
        F = (HI.sum(0) * ((HI.argmax(0) * 32 + LO.argmax(0) + e + z + 196) % PRIME < 393) + number(c, [lam], n)) % 2
        wrong += int(((F != fail) | (HI.sum(0) != (nu & ~lone & (A > 2))) | (LO.sum(0) != 1)).sum())
    return wrong


if __name__ == "__main__":
    seen = set()
    for cell, both in POOLS.items():
        for kind, cfg in zip("wy", both):
            if (kind, cfg[:4], cfg[5]) in seen: continue
            seen.add((kind, cfg[:4], cfg[5])); r = [run(cfg, kind, 6000, spread=x) for x in ((False, True) if kind == "w" else (False,))]; a, b = span(cfg, kind)
            check(f"{cell} {kind}, {cfg[0]}, cuts {cfg[1]}: 6000 cases near all edges, {r[0][1]} within the caps; flagged residues span {a} of {b}", all(x[0] == 0 and x[1] > 3000 for x in r) and a <= b)
    for cell in ((3, 1, 1), (17, 8, 1), (25, 8, 9)):
        for kind, cfg in zip("wy", POOLS[cell]):
            w, good = run(cfg, kind, Q // 96 + 1, rng.permutation(Q)); check(f"{cell} {kind}: all residues, {good} cases within the caps", w == 0 and good > Q // 96 - 99)
    cw, cy = POOLS[17, 8, 1]
    for kind, cfg in zip("wy", (cw, cy)):
        w, good = run(cfg, kind, 4000, dense=22 if kind == "w" else 30); check(f"pools of kind {kind} near their caps: {4000 - good} are full" + ", and show zeros as tops" * (kind == "y"), w == 0 and 500 < good < 3500)
    w, good = run(cy, "y", 20000, dense=16, prefix=True); check(f"a part that reads a prefix of the wide slots, and gives no output if its last line lies beyond: {good} cases", w == 0)
    check("trim, mask and tables give the verdict of FIPS 204 on all distances and shifts", all(slot(k, x) == 0 for k in ((3, 1), (17, 8), (25, 12)) for x in "wy"))
    for name, w in [(f + " " + k, run(c, k, 4000, fault=f)[0]) for f, k, c in (("mend", "w", cw), ("mend", "y", cy), ("flag", "w", cw), ("flag", "y", cy), ("lone", "w", cw))] + [("trim", slot((17, 8), "w", "trim")), ("a last line beyond the prefix", run(cy, "y", 20000, dense=16, prefix=False)[0]),
                    ("cuts one digit too high, w", run((cw[0], (11, 11, 12)) + cw[2:], "w", 6000, force=True)[0]), ("cuts one digit too high, y", run((cy[0], (7, 8, 9)) + cy[2:], "y", 6000, force=True)[0])] + [
                    (f + " one too low, " + k, run(c, k, 4000, dense=d, fault=f)[0]) for f in ("block cap", "node cap") for k, c, d in (("w", cw, 22), ("y", cy, 30))]:
        check(f"control: the fault '{name}' gives {w} wrong outputs", w > 0)
    sys.exit(1 if bad else 0)
