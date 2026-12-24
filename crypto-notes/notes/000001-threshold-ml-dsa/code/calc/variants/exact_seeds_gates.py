"""The circuits before the message of the exact signer on seeds: checks against FIPS 204 and counts.

Run:  python3 exact_seeds_gates.py              (a few minutes)
      python3 exact_seeds_gates.py --counts     the counts alone
Each circuit runs in the clear on bits. Dealers' numbers include the largest and the second names of residues, as cheaters may enter.
Planted faults must fail.
"""
import subprocess
import sys
import tempfile
from itertools import combinations, product
import numpy as np
from _exact_gates import *

rng, G2, bad = np.random.default_rng(1), 261888, []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)
def wires(a, n, r=0): return [(int.from_bytes(np.packbits((a >> i & 1).astype(np.uint8), bitorder="little").tobytes(), "little"), r) for i in range(n)]
def number(c, ws, n):
    out = np.zeros(n, dtype=np.int64)
    for i, w in enumerate(ws): out += np.unpackbits(np.frombuffer(c.val(w).to_bytes((n + 7) // 8, "little"), dtype=np.uint8), bitorder="little")[:n].astype(np.int64) << i
    return out
def solve(M, m):                                              # inverse of a square matrix modulo a prime, or None
    n = len(M); A = [[x % m for x in r] + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i]), None)
        if p is None: return None
        A[i], A[p] = A[p], A[i]; v = pow(A[i][i], -1, m); A[i] = [x * v % m for x in A[i]]
        for r in range(n):
            if r != i and A[r][i]: f = A[r][i]; A[r] = [(x - f * y) % m for x, y in zip(A[r], A[i])]
    return [r[n:] for r in A]
def distance(mat, m):
    """Least number of dealers on which a nonzero sum of lines does not vanish, modulo m."""
    k, best = mat["k"], 10**9
    for S in combinations([p for p, _ in mat["cols"]], k - 1):
        for i in range(k):
            inv = solve([list(p) for p in S] + [[int(j == i) for j in range(k)]], m)
            if inv: u = [r[-1] for r in inv]; best = min(best, sum(n for p, n in mat["cols"] if sum(a * b for a, b in zip(u, p)) % m)); break
    return best

def enter(mat, flips, offs, target, m, width, n):
    """Numbers of all dealers, with lines that meet the targets modulo m. The k' dealers of an invertible part absorb them."""
    cols = [[(-v if flips[s] else v) for s, v in enumerate(p)] for p in columns(mat)]
    S = next(S for S in combinations(range(len(cols)), mat["k"]) if "circ" in mat or solve([[cols[d][s] for d in S] for s in range(mat["k"])], m))
    inv = solve([[cols[d][s] for d in S] for s in range(mat["k"])], m)
    V = rng.integers(0, 1 << width, (len(cols), n)); mode = rng.integers(0, 8, n)
    V[:, mode == 0] = (1 << width) - 1; V[:, mode == 1] = 0; V[:, mode == 2] = np.where(rng.integers(0, 2, (len(cols), int((mode == 2).sum()))), (1 << width) - 1, 0)
    if mat.get("set"): S = (len(cols) - 1,)
    rest = [(target[s] - offs[s] - sum(cols[d][s] * V[d] for d in range(len(cols)) if d not in S and cols[d][s])) % m for s in range(mat["k"])]
    for i, d in enumerate(S):
        v = sum(inv[i][s] * rest[s] % m for s in range(mat["k"]) if inv[i][s]) % m
        V[d] = v if mat.get("set") else np.where((v + m < 1 << width) & (rng.integers(0, 2, n) == 1), v + m, v)
    return V
def shape(mat, width, extra=None):
    """The signs of the lines with the fewest places, the offsets, the largest K, places for a line, and the last round."""
    best = None
    for flips in product((0, 1), repeat=mat["k"]) if mat["k"] <= 5 else [(0,) * mat["k"], (1,) * mat["k"]][:1 + ("circ" not in mat)]:
        c = Circuit(1); L = lines(c, mat, [[(0, 1)] * width for _ in columns(mat)], (1 << width) - 1, [[([(0, r)] * b, (1 << b) - 1) for b, r in extra]] * mat["k"] if extra else None, flips)
        K = max(h >> width for _, h, _ in L); key = (K > (19 if width == 10 else 63), c.count["", "kept"], K)
        if best is None or key < best[0]: best = key, flips, [o for _, _, o in L], c.count["", "products"] / mat["k"], max(w[1] for b, _, _ in L for w in b)
    return dict(flips=best[1], offs=best[2], K=best[0][2], kept=best[0][1] / mat["k"], products=best[3], last=best[4])

def true_rounding(s):
    w = ((Q - 1) // 2 - s) * pow(16, -1, Q) % Q
    r0 = w % (2 * G2); r0 = np.where(r0 > G2, r0 - 2 * G2, r0); top = w - r0 == Q - 1
    r1, r0 = np.where(top, 0, (w - r0) // (2 * G2)), np.where(top, r0 - 1, r0)
    return r1, G2 - r0
def run_rounding(mat, s_all, fault=None):
    """Compares w1, the flag and the distance to the cut with Decompose. The lone value q - 1 has w1 = 15 and distance -1."""
    plus = mat["dealers"] == 2 and mat.get("set"); sh = shape(mat, 23); wrong = 0
    for a in range(0, len(s_all), 1 << 20):
        s0 = s_all[a:a + (1 << 20)]; n = len(s0); S = [(s0 * (2 * i + 1) + 7919 * i) % Q if len(s_all) == Q else np.roll(s0, 17 * i) for i in range(mat["k"])]
        V = enter(mat, sh["flips"], sh["offs"], S, Q, 23, n)
        if plus: V[-1] += 8191
        c = Circuit(n, fault)
        for s, (T, _, _) in zip(S, lines(c, mat, [wires(v, 23) for v in V], 2**23 - 1, None, sh["flips"])):
            w1, near, pay = rounding(c, T + [ZERO] * (24 - len(T)), plus)
            r1, kap = true_rounding(s); lone = s == Q - 1
            isnear = (s < 8192) | (s >= Q - 1 - 8192); dist = np.where(lone, -1, np.where(s < 8192, kap, kap - 2 * G2))
            A = 512 * (1 - number(c, pay[10:], n)) + number(c, pay[:9], n) - number(c, pay[9:10], n)
            wrong += int(((number(c, w1, n) != np.where(lone, 15, r1)) | (number(c, [near], n) != isnear) | (isnear & (A - 512 != dist))).sum())
    return wrong
def run_nonce(mat, s_all, fault=None, first=False):
    sh = shape(mat, 23); wrong = 0
    for a in range(0, len(s_all), 1 << 20):
        s0 = s_all[a:a + (1 << 20)]; n = len(s0); S = [(s0 * (2 * i + 1) + 7919 * i) % Q if len(s_all) == Q else np.roll(s0, 17 * i) for i in range(mat["k"])]
        V = enter(mat, sh["flips"], sh["offs"], S, Q, 23, n); c = Circuit(n, fault)
        for s, x in zip(S, lines(c, mat, [wires(v, 23) for v in V], 2**23 - 1, None, sh["flips"], first)):
            U, h, near, k0 = nonce_first(c, x) if first else nonce(c, x[0] + [ZERO] * (24 - len(x[0]))) + (8191,)
            hh, u = (s + k0) >> 20 & 7, (s + k0) % 2**20
            wrong += int(((number(c, h, n) != hh) | ((hh > 0) & ((number(c, U, n) != u) | (number(c, [near], n) != ((u < 512) | (u >= 2**20 - 512)))))).sum())
    return wrong
def run_digit(mat, bits):
    sh = shape(mat, 10); n = P * 200; S = [(np.arange(n) * (2 * i + 1) + i) % P for i in range(mat["k"])]
    V = enter(mat, sh["flips"], sh["offs"], S, P, 10, n); c, wrong = Circuit(n), 0
    for s, (T, _, _) in zip(S, lines(c, mat, [wires(v, 10) for v in V], 1023, None, sh["flips"])):
        d, h = digit(c, T + [ZERO] * (10 - len(T)), bits); top = number(c, h[-4:], n); want = s + 3
        wrong += int(((top != want >> 6) | ((top > 0) & (number(c, d + h, n) != want))).sum())
    return wrong
def run_slot(mat, kind, fault=None):
    """All payloads and shifts: F = lone + the table on (eta, v) must be the verdict of FIPS 204 for a flagged place, and 0 for an empty slot."""
    A, e = [x.ravel() for x in np.meshgrid(np.arange(-1, 1025), np.arange(-196, 197, 7 if fault else 1))]; n = len(A)
    nu = (A >= 0) & (A < 1024); lone = (A == 1024) & (kind == "w"); nu = nu | lone; A = np.where(lone, 511, np.where(nu, A, 512))
    b4 = (lone | ((A >= 512) & (A < 1023) & nu & (rng.integers(0, 2, n) == 1))) & (kind == "w")
    side, low = (A < 512) & ~lone, (A + b4) % 512
    sh = shape(mat, 10, [(10, 0), (1, 0)]); zeta = [rng.integers(0, P, n) for _ in range(mat["k"])]
    V = enter(mat, sh["flips"], sh["offs"], [-z % P for z in zeta], P, 10, n); c = Circuit(n, fault)
    lw, sw, bw = wires(low, 9), wires(side * 1, 1)[0], wires(b4 * 1, 1)[0] if kind == "w" else ZERO
    root, lw2 = trim(c, wires(nu * 1, 1)[0], lw, sw, bw); wrong = 0
    a = A - (512 if kind == "w" else 511); fail = nu & (lone | (np.abs(a + e) <= 196))
    for z, (T, _, _) in zip(zeta, lines(c, mat, [wires(v, 10) for v in V], 1023, [[(lw + [c.no(sw)], 1023), ([c.no(bw)], 1)]] * mat["k"], sh["flips"])):
        eta = fold(c, T + [ZERO] * (10 - len(T)), 10, 11); lo, hi = tables(c, eta, root)
        LO, HI = np.array([number(c, [x], n) for x in lo]), np.array([number(c, [x], n) for x in hi])
        v = (e + z) % P; shift = 4 + (512 if kind == "w" else 511)           # eta = A + 1 + 3 - zeta
        X = (HI.argmax(0) * 32 + LO.argmax(0) + v - shift) % P
        F = (HI.sum(0) * LO.sum(0) * ((X <= 196) | (X >= P - 196)) + number(c, [lw2], n)) % 2
        wrong += int(((F != fail) | (HI.sum(0) != (nu & ~lone & (A > 2))) | (LO.sum(0) != 1)).sum())
    return wrong
def run_sort(n, J, g, fan, caps, late, width, fault=None, cases=1500):
    F = np.zeros((n, cases), dtype=np.int64)
    for i in range(cases):
        k = rng.integers(0, J + 4); mode = i % 4; span = [n, n, max(J + 4, n // fan[-1]), 4 * g][mode]; at = rng.integers(0, n - span + 1)
        F[at + rng.choice(span, min(k, span, [99, 99, 22, 16][mode]), replace=False), i] = 1
        if mode == 1: b = rng.integers(0, n // g); F[g * b + rng.choice(g, rng.integers(caps[0] - 1, g + 1), replace=False), i] = 1
    pay = rng.integers(0, 1 << width, (n, cases)); c = Circuit(cases, fault)
    ok, slots = sort(c, [wires(x, 1)[0] for x in F], [wires(x, width) for x in pay], J, g, fan, caps, late)
    want, size = F.sum(0) <= J, g
    for cap, m in zip(caps, fan): want &= (F.reshape(n // size, size, cases).sum(1) <= cap).all(0); size *= m
    if late: want &= (np.cumsum(F.reshape(fan[-1], -1, cases).sum(1), 0) <= np.array(late)[:, None]).all(0)
    wrong = int((number(c, [ok], cases) != want).sum()) + sum(int((~want & (number(c, [x[0]], cases) == 1)).sum()) for x in slots); order = np.argsort(1 - F, axis=0, kind="stable")
    for j, (nu, place, got) in enumerate(slots):
        real = F.sum(0) > j; at = np.where(real, order[j], 0)
        wrong += int((want & ((number(c, [nu], cases) != real) | (number(c, place, cases) != at) | (number(c, got, cases) != real * pay[at, np.arange(cases)]))).sum())
    return wrong, int(want.sum()), c

def run_key(mat, mp):
    """Five values under 16 from one line, with no drop, and a value under 16 as a residue modulo p."""
    n = 1 << 16; sh = shape(mat, 23); W = [rng.integers(0, 2**20, n) for _ in range(mat["k"])]; W[0][:2] = 0, 2**20 - 1
    V = enter(mat, sh["flips"], sh["offs"], [w + 2**20 - 8191 for w in W], Q, 23, n); c = Circuit(n)
    wrong = sum(int((number(c, fold(c, T + [ZERO] * (24 - len(T)), 23, 20), n) != w).sum()) for w, (T, _, _) in zip(W, lines(c, mat, [wires(v, 23) for v in V], 2**23 - 1, None, sh["flips"])))
    sh = shape(mp, 10, [(4, 0)]); z, x = [rng.integers(0, P, n) for _ in range(mp["k"])], rng.integers(0, 16, n)
    V = enter(mp, sh["flips"], sh["offs"], [-a % P for a in z], P, 10, n)
    for a, (T, _, _) in zip(z, lines(c, mp, [wires(v, 10) for v in V], 1023, [[(wires(x, 4), 15)]] * mp["k"], sh["flips"])):
        h = digit(c, T + [ZERO] * (10 - len(T)), 0)[1]; s = (x - a) % P + 3
        wrong += int(((number(c, h[-4:], n) != s >> 6) | ((s >= 64) & (number(c, h, n) != s))).sum())
    return wrong
def ranks(mat, exe, spoil=False):
    (s, rs, _), M = mat["circ"], mat["k"]; p = [columns(mat)[M][i] for i in range(M)]
    if spoil: p[next(i for i in range(M) if p[i])] = 0
    run = [subprocess.Popen([exe, str(m), str(M), str(mat["f"]), str(1 + len(rs)), "0", *map(str, rs), *map(str, p)], stdout=subprocess.PIPE, text=True) for m in (Q, P)]
    return [tuple(map(int, r.communicate()[0].split())) for r in run]

if __name__ == "__main__":
    if "--counts" not in sys.argv:
        every = np.arange(Q); edge = np.unique(np.concatenate([np.arange(150000), np.arange(Q - 20000, Q), np.arange(2**20 - 9000, 2**20 + 600), np.arange(7 * 2**20 - 9000, 7 * 2**20 - 7000), rng.integers(0, Q, 50000)]))
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(["cc", "-O2", "-o", d + "/codes", str(Path(__file__).resolve().parent / "_exact_codes.c")], check=True)
            for k, m in CODES.items():
                if "circ" in m: r = ranks(m, d + "/codes"); check(f"code {k}: rank is full off each of {r[0][0]} sets, modulo q and p", r[0][1] == r[1][1] == 0)
                elif m["k"] > 1: check(f"code {k}: distance f + 1 modulo q and p", distance(m, Q) == distance(m, P) == k[1] + 1)
            r = ranks(circulant(13, 6, 2, [], [(1, 1), (1, 1), (3, 1)]), d + "/codes"); check(f"a circulant code for (13, 6): rank is full off each of {r[0][0]} sets, modulo q and p", r[0][1] == r[1][1] == 0)
            check("control: the code for (17, 8) with one term less loses rank", ranks(CODES[17, 8], d + "/codes", True)[0][1] > 0)
        for k, m in CODES.items():
            s = every if k in ((3, 1), (5, 2), (9, 4)) else edge; name = "all residues" if s is every else "edges"
            check(f"rounding {k}, {name}: w1, flag and distance are those of Decompose", run_rounding(m, s) == 0)
            check(f"nonce {k}, {name}: top, bits and flag follow from the residue", run_nonce(m, s, None, place_counts(*k)["nonce"]["first"]) == 0)
            check(f"digits, slots and key {k}", sum(run_digit(m, b) for b in (3, 5, 6)) + run_slot(m, "w") + run_slot(m, "y") + run_key(m, m) == 0)
        for n, J in ((1536, 26), (768, 17), (512, 15), (1280, 20)):
            x = sort_counts(n, J); w, good, _ = run_sort(n, J, x["g"], list(x["fan"]), x["caps"], x["late"], 11)
            check(f"sorting {n} places into {J} slots: 1500 cases, {good} within all caps", w == 0 and 500 < good < 1400)
        m, x = CODES[9, 4], sort_counts(512, 15)
        for name, w in [(f, run_rounding(m, edge, f)) for f in ("t0", "beta", "wrap")] + [("flag", run_nonce(m, edge, "flag")), ("trim", run_slot(m, "w", "trim")), ("lone", run_slot(m, "w", "lone")),
                        ("overflow", run_sort(512, 15, x["g"], list(x["fan"]), x["caps"], x["late"], 11, "overflow")[0])]:
            check(f"control: the fault '{name}' gives {w} wrong outputs", w > 0)
    print("\nOne place, line or slot: kept bits; opened bits; entered bits over all dealers; rounds")
    for k in CODES:
        x, y = place_counts(*k), key_counts(*k); a, b, d, e = x["nonce"], x["rounding"], x["digit", 5], x["mask", "w"]
        print(f"{k}: line {shape(CODES[k], 23)['kept']:.1f} | nonce {a['kept']:.1f}; {a['open1']:.1f}; {a['in_q']:.1f}; {a['top']} | rounding {b['kept']:.1f}; 0; {b['in_q']:.1f}; {b['flag']}, {b['last']}"
              f" | digit {d['kept']:.1f}; {d['open1']:.1f}; {d['in_p']:.1f}; {d['last']} | mask {e['kept']:.1f}; 0; {e['in_p']:.1f}; {e['last']} | key {y['kept']:.1f}; {y['open1']:.1f}; {y['in_q'] + y['in_p']:.1f}, and {y['prod_q'] + y['open_q']:.1f} residues")
    print("\nSorting: places, slots, level of the caps: kept bits, products, products after joining, rounds; block, fan, caps")
    for n, J, bits in ((1536, 26, 77), (768, 17, 77), (512, 15, 77), (1280, 20, 77), (1536, 30, 89), (768, 19, 89), (512, 17, 89), (1536, 40, 136), (768, 27, 136), (512, 25, 136)):
        x = sort_counts(n, J, bits); print(n, J, bits, ":", int(x["kept"]), int(x["products"]), int(x["rows"]), x["last"], ";", x["g"], x["fan"], x["caps"], x["late"])
    print("\nkbit ahead for one attempt from a party among 2f + 1 (or M on panels): rounding, nonce, sorting, fetch, masks, all; rounds of the program alone, and those after the top of the nonce")
    for (M, f) in CODES:
        for name, parts in (("reuse", ((1536, 26, 1, 1), (512, 15, 1, 1), (768, 17, 0.316, 0.316))), ("none", ((1536, 26, 1, 1), (1280, 20, 1, 1)))):
            x, two, one = place_counts(M, f), (2 * f + 1) / M, (f + 1) / M
            bits = lambda t: two * (t.get("kept", 0) + 10 * t.get("prod_p", 0)) + one * (t.get("open1", 0) + 23 * t.get("open_q", 0)) + (t.get("in_q", 0) + t.get("in_p", 0)) / M
            row = [1536 * bits(x["rounding"]), sum(n * u * bits(x["nonce"]) for n, _, u, _ in parts[1:])] + [sum(u * bits(part_counts(M, f, n, J)[key]) for n, J, u, _ in parts) for key in ("sort", "fetch", "masks")]
            last = x["rounding"]["open_q"] + x["rounding"]["flag"] + part_counts(M, f, 1536, 26)["rounds"]
            print((M, f), name, " ".join(f"{v / 1e3:.1f}" for v in row + [sum(row)]), ";", x["nonce"]["top"] + last, last)
    sys.exit(1 if bad else 0)
