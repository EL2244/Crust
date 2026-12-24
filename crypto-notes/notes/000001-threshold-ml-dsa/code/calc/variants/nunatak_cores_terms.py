"""Counts of blocks and terms of proofs/nunatak-cores-lifts.md.

Run: python3 nunatak_cores_terms.py      (a few seconds)
Part 1 counts the blocks that the programs of specs/nunatak-cores.md lay out in each long stream, as if one seed read all regions.
Parts 2 to 4 give base-2 logarithms, rounded up. Advantages are put to zero, or priced as a search for 32 bytes.
"""
import json
import re
from math import ceil, comb, log, log2
from pathlib import Path

import _cores as CO

HERE, Q0, bad = Path(__file__).resolve().parent, 8380417, []
FQ = {"__file__": str(HERE / "falls_quantum_terms.py")}
exec((HERE / "falls_quantum_terms.py").read_text().split('\nprint("1. Controls')[0], FQ)
add, root, col, theta, up, luck, signer, c_d, QT = (FQ[k] for k in ("add", "root", "col", "theta", "up", "luck", "signer", "c_d", "QT"))
RATE, DEL, LQ, NONE = (2**23 - Q0) / 2**23, -512, log2(Q0), -1e9


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


def kept(columns):
    """Kept wires of Algorithm 1."""
    total = carry = 0
    for i, h in enumerate(columns[:-1]):
        h += carry
        carry = h // 2 if i < len(columns) - 2 else int(h > 1)
        total += carry
    return total


def rows():
    """name, N, f, slots, dealers, sizes of inner additions and of lines, exact and coarse digits, widths."""
    seeds = {1: ((18, 15, 14), (288, 1, 18, 1), (18, 16, 5)), 2: ((19, 15, 14), (288, 1, 18, 1), (18, 16, 5)), 3: ((19, 14, 14), (180, 1, 27, 1), (19, 17, 5)),
             4: ((20, 15, 13), (180, 1, 27, 1), (19, 17, 5)), 6: ((20, 15, 13), (126, 1, 18, 2), (20, 18, 6)), 8: ((20, 16, 14), (72, 4, 9, 2), (20, 18, 5))}
    slots = {2: ((20, 15, 14), (288, 1, 18, 1), (19, 17, 5)), 3: ((20, 15, 14), (144, 2, 18, 1), (20, 18, 6)),
             4: ((20, 16, 14), (144, 2, 9, 2), (20, 18, 6)), 8: ((20, 17, 16), (72, 4, 9, 2), (20, 19, 6))}
    code = {(1, 4): (9, [2] * 3, [3] * 3), (1, 6): (13, [2] * 6, [3, 3, 4, 4]), (1, 8): (17, [2, 2, 3, 2, 3, 2, 2, 2], [4, 4, 3, 3]),
            (3, 2): (4, [], [3, 3]), (4, 3): (6, [2] * 3, [2, 2]), (5, 4): (7, [2] * 3, [3, 3]), (9, 8): (14, [3, 2, 2, 2, 2, 2, 2], [3, 4, 4])}
    for f, v in seeds.items():
        yield ("%d of %d" % (f + 1, 2 * f + 1), 2 * f + 1, f, 1, *code.get((1, f), (f, [], [f + 1])), *v)
    for f, v in slots.items():
        yield ("%d among %d, slots" % (f, 3 * f + 1), 3 * f + 1, f, f + 1, *code[f + 1, f], *v)
        if f <= 4:
            yield ("%d among %d, slots, turns" % (f, 3 * f + 1), 3 * f + 1, f, f + 1, f, [], [f + 1], *v)
    yield ("9 of 29", 29, 8, 1, *code[1, 8], *seeds[8])
    nets = [CO.adders(m) for m in map(json.loads, (HERE / "_cores_matrices.txt").read_text().split()) if (m["f"], m["k"], m["dealers"]) == (12, 5, 25)]
    inner, lines = max(nets, key=lambda x: sum(map(len, x[0] + x[1])))
    yield ("13 of 25", 25, 12, 1, 25, [len(a) for a in inner], [len(a) for a in lines], None, None, (20, 19, 6))


def batch(row, exact, attempts, stages):
    """Words of 64 bits and strings in the streams source, mask and blind of a batch of new items."""
    _, N, f, kappa, D, inner, lines, ex, widths, co = row
    (b, bp, b2), T, k, M = ex if exact else co, f + 1, len(lines), N if kappa > 1 else 2 * f + 1
    src, msk, leaves = [0, 0], [0, 0], [0, 0]      # words and strings; leaves of a dealer and of a signer
    w = lambda lanes: ceil(lanes / 64)
    for places, count, digits, top in ((1280, attempts, b, 3), (1536 // stages, attempts * stages, bp, 4)):
        groups = ceil(places / k)
        lanes = count * ceil(groups / kappa)      # in each slot
        n = digits + top
        src[1] += kappa * lanes * (D + (k == 1))
        msk[0] += kappa * D * (22 + top) * w(lanes)
        msk[0] += kappa * w(lanes) * (sum(kept([a] * n) for a in inner) + sum(kept([a] * digits + [a + T * (top == 3)] * top) for a in lines))
        leaves[0] += kappa * 23 * 64 * w(lanes)
        if top == 3:
            src[0] += kappa * T * k * 3 * w(lanes)
        else:
            core = kappa * w(lanes * k)
    msk[0] += core * (b2 // 2 + ceil(b2 / 2) - 1 + kept([T + 2] + [T + 1] * 3))
    src[0] += 4 * T * core
    nonce = kappa * w(attempts * k * ceil(ceil(1280 / k) / kappa))
    if exact:
        W, I, Wp, Ip = widths
        for width, size, base in ((W, nonce, 3), (Wp, core, 4)):
            a = (width & -width).bit_length() - 1
            nv = ceil(log2(width >> a))
            src[0] += T * a * size
            msk[0] += T * nv * size
            leaves[1] += (base + a + nv) * 64 * size
        src[1] += 64 * (int(log2(I)) * nonce + int(log2(Ip)) * core) + 8 * kappa
    linked = min(M, D + T * exact)
    d = ceil(log2(sum(leaves) + 256 + 448))
    src[1] += 9 * linked
    src[0] += 8
    msk[0] += linked * (4 + 7 + 4 * d * (d + 1))
    msk[0] += T * attempts * 4 + 4 * (14 * 10 + 1)      # tags; ten levels or fewer, and x_0
    msk[1] += T * attempts * 11 + 11 * (14 * 10 + 1)
    return [src, msk, [8 * M, 33 * M]], 2 * (M + 2) * kappa


def keygen(row):
    _, N, f, kappa = row[:4]
    src = [N * 4 * (24 + 6 * kappa) + 4, 5640 + N * 2816]
    return [src, [4 * 141, 5640 + N * 2816 + 11 * 141], [8 * N, 22 * N]], 2 * (N + 2) * kappa


def sizes(x):
    """Main blocks, mean refusals and B' for each stream."""
    streams, regions = x
    out = []
    for words, strings in streams:
        m = ceil(words / 2) + ceil(strings / 4) + regions
        out.append((m, strings * RATE, m + 2 * strings * RATE + 480))
    return out


sigma = lambda s: 1.01 * sum(x[2] ** 2 for x in s) / 2**129
worst = lambda row, exact, a: max((sizes(batch(row, exact, a, nb)) for nb in (1, 3, 6)), key=sigma)
ROWS = list(rows())

print("1. Blocks of the largest batch (64 attempts, new items): source, mask, blind; refusals; coarse | exact | key generation")
most, refused = 0, 0
for row in ROWS:
    cells = [worst(row, False, 64)] + ([worst(row, True, 64)] if row[7] else []) + [sizes(keygen(row))]
    most, refused = max(most, *[x[0] for s in cells for x in s]), max(refused, *[x[1] for s in cells for x in s])
    print("  %s | %s" % (row[0], " | ".join("%s; %d" % (" ".join("%.1f" % log2(x[0]) for x in s), max(x[1] for x in s)) for s in cells)))
check("each stream has under 2^20 main blocks (2^%.2f) and under 2^11 refusals in the mean (%d)" % (log2(most), refused), most < 2**20 and refused < 2**11)
check("key generation among 31 holders has under 2^15 main blocks", max(x[0] for x in sizes(keygen(("", 31, 6, 1)))) < 2**15)
check("so a stream may read under 33 times 2^20 numbers, which is under 2^26", 33 * most < 2**26)
printed = float(re.search(r"batches of 32 and 128: \((-[\d.]+)", (HERE / "seed_engine_costs.out").read_text()).group(1))
mine = log2(2 * sigma(worst(ROWS[-1], False, 32)))
check("control: two hidden seeds at 13 of 25, a batch of 32: 2^%.1f here, 2^%.1f for the mean seed in seed_engine_costs.out" % (mine, printed), abs(mine - printed) < 1)

print("\n2. Classical, 2^128 calls, one set-up and one key. Priced: 2^64 signatures of 6.5 attempts in batches of 32 new items.")
print("   Caps: each of N callers joins (f + 1) 2^69 / (N - f) attempts, as names of one attempt for the keys and of 64 for sigma")
print("   row | sets | guess | static, priced: sigma, plain, whitened | adaptive, priced: streams, sigma, plain, whitened | adaptive, caps: the same | static, caps")
Q, B1, out = 128, 26, {}
for row in ROWS:
    name, N, f = row[:3]
    L, res = log2(comb(N, f)), []
    for exact in (False, True) if row[7] else (False,):
        cap = 69 + log2(N * (f + 1) / (N - f))
        cases = ((64 + log2(6.5 / 32), 64 + log2(6.5 / 32) + log2(sigma(worst(row, exact, 32)))), (cap, cap - 6 + log2(sigma(worst(row, exact, 64)))))
        got = []
        for names, sg in cases:
            n_all, n_two = L + names + log2(3), 1 + names + log2(3)
            term = lambda hidden: (add(add(Q, n_all) + hidden - 256, n_all - 450), add(add(Q, n_all + B1) + hidden + B1 - 383, 2 * (hidden + B1) - 383, n_all - 450))
            got.append(dict(n=n_all, two=n_two, st=(1 + sg, *term(n_two)), ad=(L + sg, *term(n_all))))
        res.append(got)
    out[name] = res
    for form, (p, c) in zip(("coarse", "exact"), res):
        show = lambda x: " ".join(up(v) for v in x)
        print("   %s, %s | %.1f | %.1f | %s | %s %s | %s %s | %s" % (name, form, L, log2(sum(comb(N, j) for j in range(f + 1))), show(p["st"]), up(p["n"]), show(p["ad"]), up(c["n"]), show(c["ad"]), show(c["st"])))
bits = lambda k, j: max(2 ** r[j][k][0] / log(2) for res in out.values() for r in res)
print("   the factor costs at most: static %.1e and %.1e bit, adaptive %.4f and %.2f bit (priced, caps)" % (bits("st", 0), bits("st", 1), bits("ad", 0), bits("ad", 1)))
spec = [r for name, res in out.items() if name != "13 of 25" for r in res]
print("   on the rows of the specification: adaptive %.4f and %.3f bit" % (max(2 ** r[0]["ad"][0] for r in spec) / log(2), max(2 ** r[1]["ad"][0] for r in spec) / log(2)))
squares = lambda rs: max(r[1]["st"][0] + 129 - log2(1.01) for r in rs)
print("   static, at the caps, the squares of the blocks sum to 2^%.2f on the rows of the specification and to 2^%.2f at 13 of 25" % (squares(spec), squares(out["13 of 25"])))
check("one key has under 2^100 streams at the caps (2^%.1f)" % max(r[1]["n"] for res in out.values() for r in res), all(r[1]["n"] < 100 for res in out.values() for r in res))
print("   many keys, 8 among 25, adaptive, n_J = n_key | keys | form | priced, caps: bits of the factor over all keys; for one key; plain, whitened; x_E^2 at depth 2^64")
for keys in (4, 12, 22):
    for form, res in zip(("coarse", "exact"), out["8 among 25, slots"]):
        cells = []
        for c in res:
            k = c["n"] + keys
            cells.append("%.1f; %.4f; %s %s; %s" % (2 ** (c["ad"][0] + keys) / log(2), 2 ** c["ad"][0] / log(2), up(min(0, add(Q, k) + k - 256)),
                                                   up(add(add(Q, k + B1) + k + B1 - 383, 2 * (k + B1) - 383)), up(2 + 64 + Q + k + B1 - 383)))
        print("   2^%d | %s | %s" % (keys, form, " | ".join(cells)))

NS, A, NB, TESTS, COVERS = 74, 69, 69, 76, 11792      # salts and seeds, attempts and names that go on under a key, tests; keys for covers on nine slots


def bounds(N, f, D, exact=False, priced=False, named=False, n=100, lists=0, setups=0, keys=0, cells=None):
    """Theorem 2 (a), (b), (c), and with lists Theorem 7 (b) and its guess. Counts are base-2 logarithms over all lists."""
    s, th, u, T = add(Q, n), theta(Q, D, n), (D + Q) / 2 - 128, log2(N)
    v, npk, cl = s / 2 - 128, setups + log2(N * (N - 1)), col(Q, D, n)
    nct, adv = npk if cells is None else cells, 2 + 2 * u if priced else NONE
    lk = luck([QT.CALL["cores"], QT.TREE], QT.W, QT.NU, Q, D, n, NS + keys)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    W = lambda e1, x, e: root(x0, add(e0, e1, root(x, e)))
    late = lambda k: add(TESTS + add(-256, -256, -11 * LQ), log2(1.02) + NB + k + QT.LINK, -256, A + T + k + add(-11 * LQ, -256),
                         k + (A - 299 if exact else add(1 + A + (s - 4604) / 2, A - 299, cl, n + DEL)))
    small = add(cl, add(log2(5) + n, 2 * nct) - 256, n + th + DEL)

    def third(honest, k):
        a = log2(5 + honest * 2**k) if exact else 2
        return add(late(k), a + th - 256, NONE if exact else th + add(-384, NS + k + DEL), small, 1 + th - 256 if named else NONE)

    xK = NONE if named else add(2 + u, 1.5 + nct + v)
    static = lambda honest: W(setups + log2(honest * (honest - 1)) + adv, xK, third(honest, keys))
    pair = W(setups + 1 + adv, xK, add(log2(5 if named else 3) + th - 256, small))
    k = nct + adv
    if named:
        a = 2 + Q - 256 + 0.01
        xk, ek = add(log2(c_d(D)) + k / 2, 2 + (D + a) / 2), add(1 + k, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))
    else:
        xk, ek = add(log2(c_d(D)) + k / 2, 2 + u + (1 + nct) / 2), add(1 + k, nct + th - 255, 2 * nct - 256)
    m, ns = T + keys if exact else 0, NS + keys
    n1, n2 = add(npk, T + keys), add(setups + log2(comb(N, f) + COVERS), keys + log2(comb(N, 2) + N))
    x2 = add(1.5 + u, 1 + m / 2 + u, v + n1 / 2, v + n2 / 2, (s + ns - 384) / 2, x0)
    e2 = add(add(log2(3), m) + n - 256, s + add(n1, n2) - 256, 2 * add(n1, n2) - 256, add(s, ns) + ns - 384, e0, cl)
    if lists:
        guess = add(lk, W(ek, xk, lists + log2(sum(comb(N, j) for j in range(f + 1)) + comb(N, 2)) + third(N, keys - lists)))
    else:
        guess = add(lk, log2(comb(N, 2)) + pair, *[log2(comb(N, j)) + static(N - j) for j in range(f + 1)])
    eq, xs, es = add(cl, 2 * n + DEL, n + th + DEL), add(1 + (D + Q + ns + DEL) / 2, (s + ns + DEL) / 2), add(n, s, ns - 1) + ns + DEL
    wrap = lambda y: min(0, add(eq, root(xs, add(es, y))))
    white = lambda xe, ee, sg: wrap(add(lk, W(ek, add(xk, x2, xe), add(e2, ee, late(keys) + 2**sg / log(2)))))
    return dict(a=min(0, add(lk, static(N), eq)), b=wrap(add(lk, W(ek, add(xk, x2), add(e2, late(keys))))), c=wrap(guess), eq=eq, xs=xs, white=white)


print("\n3. Quantum queries, 2^128 of them, one set-up and one key")
print("   row | D: Theorem 2 (a), (b), (c), coarse; exact; coarse, priced; x_E^2 static and adaptive at the caps; (b) on whitened streams | search")
show = lambda r: " ".join(up(r[k]) for k in "abc")
moved = 0
for name, N, f in [(r[0], r[1], r[2]) for r in ROWS if r[0] in ("3 of 5", "5 of 9", "9 of 17", "8 among 25, slots", "9 of 29", "13 of 25")]:
    cells = []
    for D in (40, 64):
        r, c = bounds(N, f, D), out[name][0][1]
        xe = [2 + D + Q + h + B1 - 383 for h in (c["two"], c["n"])]
        white = r["white"](xe[1] / 2, add(add(100, c["n"] + B1) + c["n"] + B1 - 383, 2 * (c["n"] + B1) - 383), c["ad"][0])
        moved = max(moved, white - r["b"]) if name != "13 of 25" else moved
        cells.append("%s; %s; %s; %s %s; %s" % (show(r), show(bounds(N, f, D, True)), show(bounds(N, f, D, priced=True)), up(xe[0]), up(xe[1]), up(white)))
    print("   %s | 40: %s | 64: %s | -57, -33" % (name, *cells))
print("   whitened streams move (b) by at most %.3f bit on the rows of the specification" % moved)
for exact, who in ((False, "Nunatak"), (True, "plain")):
    for priced in (False, True):
        st, gu, ad = signer(who, 25, 8, Q, 64, priced, spec=True)
        r = bounds(25, 8, 64, exact, priced)
        check("control: %s%s at 8 among 25 lies within 0.15 of falls_quantum_terms.py (%s %s %s)" % (who, ", priced" * priced, up(st), up(ad), up(gu)), max(abs(st - r["a"]), abs(ad - r["b"]), abs(gu - r["c"])) < 0.15)
for D in (40, 64):
    th, r = theta(Q, D, 100), bounds(25, 8, D)
    seeds = add(th - 256, th + DEL)
    print("   D = 2^%d: terms of the specification %s, hashed salts %s, private seeds %s; the step to the standard's seeds %s, under the guess at 8 among 25 %s" % (
        D, up(r["eq"]), up(2 * r["xs"]), up(add(Q, 100) + NS - 384), up(seeds), up(seeds + log2(sum(comb(25, j) for j in range(9))))))
print("   plain AES, priced, static: x_E^2 at depth 2^40 and 2^64:", "; ".join("%s %s %s" % (k, *[up(min(0, 2 + D + Q + out[k][0][0]["two"] - 256)) for D in (40, 64)]) for k in ("2 of 3", "9 of 17", "13 of 25")))

print("\n4. Beside other committees, adaptive, 2^128 queries, 8 among 25, four set-ups and four keys on each list, n = 2^121")
print("   lists | cells | D | coarse: plain, priced, named, guess | exact: the same | search")
for lists in (10, 20):
    for cells in (lists + 2 + log2(600), 2 * lists + 2 + log2(600)):      # each ML-KEM key on one list; on all lists
        for D in (40, 64):
            run = lambda exact, **k: bounds(25, 8, D, exact, n=121, lists=lists, setups=lists + 2, keys=lists + 2, cells=cells, **k)
            print("   2^%d | 2^%.1f | 2^%d | %s | %d" % (lists, cells, D, " | ".join(" ".join(up(x) for x in (run(e)["b"], run(e, priced=True)["b"], run(e, named=True)["b"], run(e)["c"])) for e in (False, True)), D + Q - 225))
reach = lambda priced: next(c / 10 for c in range(90, 400) if bounds(25, 8, 64, priced=priced, n=121, lists=10, setups=min(12, c / 10 - log2(600)), keys=12, cells=c / 10)["b"] >= -33)
print("   the coarse bound reaches -33 at 2^%.1f cells, or 2^%.1f priced" % (reach(False), reach(True)))
tests = log2(25) + 69 + log2(25 * 9 / 17)      # one test of Verdict for each holder and joined name
print("   late terms of Theorem 6 (d) outside the bracket, n_J = 2^12 at the caps, 2^128 calls and tests of approvals: %s" % up(12 + add(tests + add(-256, -11 * LQ), 1 + Q - 256, NB + QT.LINK, A + log2(9) + add(-11 * LQ, -256), 22 + 94.4 - 319)))
raise SystemExit(1 if bad else 0)
