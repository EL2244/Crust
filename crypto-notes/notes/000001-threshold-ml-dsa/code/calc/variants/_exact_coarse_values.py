"""Coarse lines and pools on integers: what the circuits of _exact_coarse.py give, with no bits.

A number is a string of 23 digits, held as an integer. At a full pool no line is mended and no wide slot is near.
"""
import math

import numpy as np

from _exact_coarse import NAMED, Q, adders, chance, k1, layout, matrix, over, sigma, wt

val = lambda x, radix: 1023 * (x >> 10) + (x & 1023) if radix else x
def digits(v, radix):
    """The number that an honest dealer enters for the residue v."""
    if not radix: return v
    phi = np.minimum(v // 1023, 8191); return phi << 10 | v - 1023 * phi


def plan(code, cuts, kind, w, radix):
    """Formed from code, cuts and form: the constants of the outputs, E, Q+, and the lengths of the narrow and the wide interval."""
    sh, steps = {j: (0, 2**23 - 1, 0, 0) for j in range(code["t"])}, list(zip(adders(code).items(), cuts))
    for (n, ops), cut in steps:
        hi = off = E = 0
        for j, e, s, h in ops:
            lo, x, o, d = sh[j]
            if s < 0: o = sum(wt(i, radix) for i in range(lo, x.bit_length())) + d - o; x = 2**x.bit_length() - 2**lo
            hi += (x << h) >> cut << cut; off += o << h; E += d + sum(wt(i, radix) for i in range(lo, cut - h)) << h
        sh[n] = (cut, hi, off, E)
    zs = [sh[o] for o in code["outs"]]; c, K, E = zs[0][0], max(z[1] >> 23 for z in zs), max(z[3] for z in zs)
    size, unit = w * wt(13, radix) if kind == "w" else 2**w, wt(c, radix)
    pure = code.get("lead") or all([n for n, ops in adders(code).items() for j, *_ in ops if j == a] == [code["outs"][a]] for a in range(code["k"]))
    return dict(code=code, sh=sh, steps=steps, kind=kind, w=w, radix=radix, cut=c, K=K, E=E, off=[z[2] for z in zs], one=all(z[0] == c for z in zs), low=all(cut >= 10 + h for (n, ops), cut in steps for *_, h in ops),
                fits=w in (3, 4) and 16385 + E + K < size + unit if kind == "w" else c <= w <= 13 and 1024 + E + K < size + unit,
                safe=size - unit + E + K + 1, tight=size + K + 1 if pure else size - unit + E + K + 1)


def sums(P, V):
    """V[b] has one row for each group and one column for each dealer. Gives for each line, in the order of blocks, the digits C of its last adder and the sum d of its dropped digits."""
    C, d, rx = dict(enumerate(V)), {j: 0 * v for j, v in enumerate(V)}, P["radix"]
    for (n, ops), cut in P["steps"]:
        C[n], d[n] = 0, 0
        for j, e, s, h in ops:
            lo, hi, _, E = P["sh"][j]; x, y = np.roll(C[j], e, 1), np.roll(d[j], e, 1)
            if s < 0: x, y = 2**hi.bit_length() - 2**lo - x, E - y
            C[n] = C[n] + ((x << h) >> cut << cut); d[n] = d[n] + (y + val(x & 2**max(cut - h, 0) - 1, rx) << h)
    join = lambda x: np.stack([x[o] for o in P["code"]["outs"]], 1).ravel()
    return join(C), join(d)


def lines(P, V):
    """The flag of each line, what a wide slot would give for it (mend, near, A, lone), and the part of w1 or h that needs no mend."""
    C, d = sums(P, V); L, K, w = C & 2**23 - 1, C >> 23, P["w"]
    if P["kind"] == "w":
        H = (L >> 13) + K * (not P["radix"]); r = val(L, P["radix"]) + (K << 13) * (not P["radix"]) + d - K - sigma(P["K"], P["radix"])
        z = (r + 2**16) % 2**17; m = z >> 16; t = (z + 1 - m) % 2**17; top = t >> 16
        return dict(flag=(H >= 512 - w) & (H < 512), m=m, near=(t >> 13 & 7) == 7 * (1 - top), A=(t >> 4 & 511) + 512 * top, lone=(1 - m) * top, r=r, g=(H >= 512) * 1)
    F = L + (K + 1 << 13); z = ((F & 2**w - 1) + d - K + 2**w + k1(P["K"]) + 512) % 2**(w + 2); near = z >> 10 == 2**(w - 9)
    return dict(flag=(F >> w & 2**(20 - w) - 1) == 2**(20 - w) - 1, m=z >> w + 1 ^ near & (1 - (z >> 9 & 1)), near=near, A=z & 1023, lone=0 * z, top=F >> 20)


def shape(P, kinds, sizes, U, spare=0, bits=77):
    """A shape by the rule of section 5: groups, blocks, tree, caps, and a prefix for each position. lines lists the lines of all blocks in order."""
    keep = 7 * 2**20 / Q if P["kind"] == "y" else 1; n = np.cumsum(sizes); L = layout(P["code"], P, P["kind"], math.ceil(n[-1] / keep) + spare, U, 6, bits, bits + 5)
    last = (n + 5 * np.sqrt(n * (1 - keep))) / keep
    return dict(kind=P["kind"], kinds=tuple(kinds), G=L["G"], U=U, fan=tuple(L["fan"]), caps=tuple(L["caps"][:-1]), late=tuple(L["late"]), prefix=tuple(next((i + 1 for i, z in enumerate(L["ends"]) if z >= e), len(L["ends"])) for e in last),
                lines=np.arange(L["N"]), six=tuple(range(L["J"])))


def starts(P, S, G=None):
    """The first line of each block."""
    M, k, U, G = P["code"]["M"], P["code"]["k"], S["U"], G or S["G"]
    return np.arange(0, G, U) if M == 1 else (np.arange(G * k)[:, None] * M + np.arange(U) * -(-M // U)).ravel()
def ends(P, S):
    """The number of lines under the first 1, 2, ... children of the root."""
    b, N = starts(P, S), S["G"] * P["code"]["M"] * P["code"]["k"]; m = math.prod(S["fan"][:-1])
    return [int(b[i * m]) if i * m < len(b) else N for i in range(1, S["fan"][-1] + 1)]
def tree(P, S): return -(-len(starts(P, S)) // math.prod(S["fan"][:-1])) == S["fan"][-1] == len(S["late"]) and len(S["caps"]) == len(S["fan"])


def delta(P, S, f):
    """The sum over all caps of the bound that a full pool is rare, as layout() counts it, for the f of the key."""
    code, kind = dict(P["code"], f=f), P["kind"]; M = code["M"]; N, J, chi = S["G"] * M * code["k"], S["late"][-1], chance(code, P, kind); worst = chi if kind == "w" or M == 1 else 8.008 * P["safe"] / Q
    part = lambda size: min(worst, worst if size < M else chi * (1 + M / size) if kind == "y" and M > 1 else chi)
    size, n = S["U"] if M == 1 else -(-M // S["U"]), len(starts(P, S)); out = 2**over(N, chi, J) + n * 2**over(size, part(size), S["caps"][0])
    for m, cap in zip(S["fan"][:-1], S["caps"][1:]): size *= m; n = -(-n // m); out += n * 2**over(size, part(size), cap) * (cap < J)
    return out + sum(2**over(min(N, size * (i + 1)), part(size * (i + 1)), x) for i, x in enumerate(S["late"][:-1]) if x < J)


def sort(P, S, flag):
    """The first sorting: ok', and the wide slot of each line (-1 if it has none). Lines beyond the tree are not read."""
    N = ends(P, S)[-1]; b = starts(P, S); seen = flag[:N].astype(np.int64); level = np.add.reduceat(seen, b[b < N]); ok = (level <= S["caps"][0]).all()
    for i, m in enumerate(S["fan"]):
        run = np.cumsum(np.pad(level, (0, -len(level) % m)).reshape(-1, m), 1); level = run[:, -1]
        ok &= (run <= (np.array(S["late"]) if i == len(S["fan"]) - 1 else min(S["late"][-1], S["caps"][i + 1]))).all()
    slot = np.full(len(flag), -1); slot[:N] = np.where(seen * ok, np.cumsum(seen) - 1, -1)
    return int(ok), slot


def second(x, slot, mine, place, reach, J, six=range(999)):
    """Steps 5 to 7 for one part, whose lines are marked by mine: place, A, the bit of the zone and lambda for each of J slots. six lists the wide slots in the blocks of step 6."""
    at = np.nonzero(x["near"] & mine & np.isin(slot, six) & (slot < reach))[0]; at = at[np.argsort(slot[at])]; ok = len(at) <= J; at = at[:J]
    fill = lambda v: np.pad(v[at], (0, J - len(at)))
    nu, A = (np.arange(J) < len(at)) * ok, fill(x["A"]); lam = nu * fill(x["lone"]); live = nu ^ lam ^ nu * (A <= 2); lam[0] ^= 1 - ok
    return dict(place=fill(place), A=A, live=live, lam=lam)


def inverse(a, m=Q):
    n = len(a); a = [[int(x) % m for x in r] + [int(i == j) for j in range(n)] for i, r in enumerate(a)]
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None: return None
        a[i], a[k] = a[k], a[i]; v = pow(a[i][i], -1, m); a[i] = [x * v % m for x in a[i]]
        for k in range(n):
            if k != i and a[k][i]: t = a[k][i]; a[k] = [(x - t * y) % m for x, y in zip(a[k], a[i])]
    return np.array([r[n:] for r in a])
def rank(a, m=Q):
    a, r = [[int(x) % m for x in row] for row in a], 0
    for c in range(len(a[0]) if a else 0):
        k = next((k for k in range(r, len(a)) if a[k][c]), None)
        if k is None: continue
        a[r], a[k] = a[k], a[r]; v = pow(a[r][c], -1, m)
        for k in range(r + 1, len(a)): t = a[k][c] * v % m; a[k] = [(x - t * y) % m for x, y in zip(a[k], a[r])]
        r += 1
    return r
def dot(a, x): return sum(a[:, i] % Q * x[:, i:i + 1] % Q for i in range(a.shape[1])) % Q      # rows of x times the transpose of a


def against_bits(rng, fault=0):
    """The model against the circuits on bits: small pools near all edges and near their caps. Gives the number of outputs that differ and the numbers of full and other pools. fault moves the window of the model."""
    import _exact_coarse as XC
    import exact_coarse_gates as CG
    CG.rng, wrong, seen = rng, 0, [0, 0]
    for name, cuts, kind, w, radix, U in (("leaders 1", (13,), "w", 4, True, 16), ("leaders 2", (9,), "y", 11, False, 8), ("7,2:2,3,4b", (12, 12), "w", 4, False, 1), ("10,3:4,6,9", (10, 11, 11, 11, 11), "w", 3, True, 2), ("10,3:4,6,9", (5, 8, 8, 8, 8), "y", 11, False, 1),
                                          ("leaders 1", (10,), "y", 11, False, 16), ("leaders 2", (12,), "w", 4, True, 8), ("5,2:1,2,2b", (12,), "w", 4, True, 1), ("5,2:1,2,2b", (9,), "y", 11, False, 1), ("7,2:2,3,4b", (12, 12), "w", 4, True, 1), ("7,2:2,3,4b", (9, 9), "y", 11, False, 1)):
        code = NAMED[name]; P0, P = XC.plan(code, cuts, kind, w, radix), plan(code, cuts, kind, w, radix); per, n, J = code["k"] * code["M"], 300, 14; G = -(-96 // per); N = G * per
        wrong += any(P[k] != P0[k] for k in ("K", "E", "off", "cut", "safe", "tight")) or not P["fits"]
        s, hit = rng.integers(0, Q, (N, n)), rng.random((N, n)) < rng.choice([0.05, 0.25], n); edge = rng.choice([-8194, -8193, -513, -512, -17, -1, 0, 1, 511, 512, 8191, 8192], (N, n))
        e = np.where(rng.random((N, n)) < 0.4, edge, rng.integers(-30000, 30000, (N, n)) // (1 if kind == "w" else 10))
        s = np.where(hit, (e if kind == "w" else rng.integers(1, 9, (N, n)) * 2**20 + e - 8192 - k1(P["K"])) % Q, s)
        V = [CG.numbers(code, P0, s[g * per:g * per + per] + sigma(P["K"], radix) * (kind == "w"), rng.integers(0, 8, n)) for g in range(G)]
        B = len(starts(P, dict(G=G, U=U))); S = dict(G=G, U=U, fan=(2, -(-B // 2)), caps=(6, 9), late=(J,) * -(-B // 2)); c, half = XC.Circuit(n), np.arange(N) < N // 2
        pub = lambda c, out: ({x: ([bool(half[i]), not half[i]], [bool(i >> b & 1) for b in range(7)]) for i, x in enumerate(out)}, [9, J], 0)
        out, ok, ent = XC.pool(c, code, cuts, kind, V, J, U, list(S["fan"]), [6, 9, J], None, w, pub, radix)
        num = lambda v: CG.number(c, v, n); got, ok = np.array([num(v) for v in out.values()]), num([ok]); raw = np.array([[[num(x) for x in b] for b in g] for g in V])
        parts = [XC.compact(c, [x[0][u] for x in ent], [x[1] for x in ent], 5, 3, 2) for u in range(2)]
        parts = [np.array([[num(pay[:7]), num(pay[7:17]), *(num([t]) for t in XC.trim2(c, nu, pay[7:17], pay[17] if kind == "w" else XC.ZERO))] for nu, pay in sl]) for _, sl in parts]
        for i in range(n):
            x = lines(dict(P, w=w + fault), list(raw[..., i].transpose(1, 0, 2))); good, slot = sort(P, S, x["flag"]); seen[good] += 1; wrong += good != ok[i]
            if not good: continue
            m = x["m"] * (slot >= 0); wrong += int((got[:, i] != ((x["r"] + 1 - (x["g"] ^ m)) % 16 if kind == "w" else (x["top"] + m) % 8)).sum())
            for u in range(2):
                t = second(x, slot, half ^ bool(u), np.arange(N), (9, J)[u], 5); full = (x["near"] & (half ^ bool(u)) & (slot >= 0) & (slot < (9, J)[u])).sum() > 5; t["lam"][0] ^= full
                wrong += int((parts[u][:, 2:, i].T != [t["live"], t["lam"]]).sum()) + int(((parts[u][:, :2, i].T != [t["place"], t["A"]]) * (not full)).sum())
    return wrong, seen
