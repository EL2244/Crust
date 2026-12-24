"""The attack of proofs/stateless-wide.md, played on shares and counted by rank over F_q.

Run:  python3 stateless_wide_chains.py   (about a minute)

Nine parties with f = 2 or five with f = 1, K of degree 16, 80 inputs whose squares open, two folds of arity 16. Honest parties draw from their keys
and the history alone, and run the tests on dealings and on listed points. Padded sums open as sums. Tags are left out, since each message in these
plays comes from its sender. A row of numbers gives, for k = 1, 2, ... runs, the rank over F_q of the forms in secrets alone that the runs show. The
other unknowns of these forms are the rows of honest dealers, each named by the input of its streams, so two runs share one only if this input repeats.
The last two rows play one step at full size: from the inputs of bits up to one sign for each 16, with the first 16 hidden, and psi, to s1.
"""
import functools
import hashlib
import itertools
import sys

q, E, M, bad = 8380417, 16, 80, []
ZERO, ONE = [0] * E, [1] + [0] * (E - 1)


def setting(n, t, corrupt):
    global N, f, D, P, BAD
    N, f, D, P, BAD = n, t, n - 2 * t - 1, list(range(1, n + 1)), corrupt


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def G(*x):
    return hashlib.shake_256(repr(x).encode()).digest(64)


def stream(n, *x):
    raw = hashlib.shake_256(repr(x).encode()).digest(3 * (n + n // 20 + 20))
    vals = (int.from_bytes(raw[i:i + 3], "little") & 0x7FFFFF for i in range(0, len(raw), 3))
    out = [v for v in vals if v < q][:n]
    assert len(out) == n
    return out


def mul(a, b):  # in K = F_q[Z]/(Z^16 - 10)
    c = [0] * (2 * E)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return [(c[i] + 10 * c[i + E]) % q for i in range(E)]


def comb(cs, vs):  # weights in F_q on values of K
    return [sum(c * v[e] for c, v in zip(cs, vs)) % q for e in range(E)]


def dot(cs, vs):  # weights in K
    return comb([1] * len(vs), [mul(v, c) for c, v in zip(cs, vs)])


def powers(g, n):
    return list(itertools.accumulate([ONE] + [g] * (n - 1), mul))


def lag(nodes, x):  # Lagrange weights at x, for x in F_q or in K
    out = []
    for j in nodes:
        w, d = ONE if isinstance(x, list) else 1, 1
        for i in nodes:
            if i != j:
                w, d = mul(w, comb([1, -i], [x, ONE])) if isinstance(x, list) else w * (x - i) % q, d * (j - i) % q
        out.append(comb([pow(d, -1, q)], [w]) if isinstance(x, list) else w * pow(d, -1, q) % q)
    return out


def listed(pts, d, L=None):  # the points of the list L, at least d + f + 1, must fit degree d; gives the value at 0
    L = L or P
    assert len(L) > d + f and all(comb(lag(L[:d + 1], j), [pts[i] for i in L[:d + 1]]) == pts[j] for j in L[d + 1:]), "no fit"
    return comb(lag(L[:d + 1], 0), [pts[i] for i in L[:d + 1]])


def deal(V, S, plan, twist=None, live=None, reads=True):
    """Step 1, tested by the parties in live. plan lists (values, degree, 1 for zeros). Gives the sharings, the cheaters' parts of them, the honest
    rows in each value with their weights, and the next history. Streams omit the dealers if reads is false."""
    got, heads, per, label = {}, [], len(S) - f, (V, tuple(S)) if reads else (V,)
    for i in S:
        pts, cor, st, fix = {j: [] for j in P}, {j: [] for j in P}, [], []
        for name, (n, d, z) in enumerate(plan):
            rows, own = -(-n // per) + E, [(i + t - 1) % N + 1 for t in range(1, d + 2 - z)]  # the last E rows are the blind
            s = {j: stream(rows, G("pair", min(i, j), max(i, j)), label, i, j, name) for j in P if j != i}
            if twist and twist[0] == "points" and i == 1:
                s[2] = stream(rows, twist)  # dealer 1 and its neighbour 2 take other points
            for j in P:
                w = lag(own + [0] * z, j)
                pts[j].append([sum(c * s[o][t] for c, o in zip(w, own)) % q for t in range(rows)])
                cor[j].append(None if j == i or j in own else [(a - b) % q for a, b in zip(pts[j][-1], s[j])])
            st.append(s)
            fix.append(own)
        hashes = {j: G("correction", cor[j]) for j in P if any(cor[j])}
        if twist and twist[0] == "entry" and i == 1:
            assert i in BAD and N in hashes
            hashes[N] = G(twist)  # only party N would test this entry
        g = powers(stream(E, "own", V, S, i, hashes), max(len(s[i % N + 1]) for s in st) + 1)
        mix = lambda p: [(p[e - E] + sum(x * g[t + 1][e] for t, x in enumerate(p[:-E]))) % q for e in range(E)]
        sigma = [[mix(pts[o][k]) for o in own] for k, own in enumerate(fix)]
        for j in set(live or P) - set(BAD) - {i}:  # the tests of an honest receiver, on its stream and its correction
            assert hashes.get(j) == (G("correction", cor[j]) if any(cor[j]) else None), "refused"
            for k, own in enumerate(fix):
                mine = [(a + b) % q for a, b in zip(st[k][j], cor[j][k])] if cor[j][k] else st[k][j]
                assert mix(mine) == comb(lag(own + [0] * plan[k][2], j), sigma[k]) and mine == pts[j][k]
        got[i] = pts
        heads.append((hashes, sigma))
    out = [[[{j: sum(i ** (v % per) * got[i][j][k][v // per] for i in T) % q for j in P} for v in range(n)] for k, (n, d, z) in enumerate(plan)]
           for T in (S, [i for i in S if i in BAD])]
    rows = [[{(label, i, k, v // per): i ** (v % per) for i in S if i not in BAD} for v in range(n)] for k, (n, d, z) in enumerate(plan)]
    return out[0], out[1], rows, G(V, S, heads)


def inK(vals):  # 16 sharings over F_q make one over K
    return [{j: [v[j] for v in vals[t:t + E]] for j in P} for t in range(0, len(vals), E)]


def embed(v):
    return [v % q] + [0] * (E - 1)


def move(twist=None, group=0):
    """Inputs, moves and their test. Gives the inputs at degree f, their values, the history, and what the moves showed, as it is and less the cheaters' parts."""
    blocks, left = [], set(itertools.combinations(P, f))
    while left:
        blocks.append(max(itertools.combinations(P, D), key=lambda B: len(left & set(itertools.combinations(B, f)))))
        left -= set(itertools.combinations(blocks[-1], f))
    st = {B: stream(M, G("seed", B), "inputs") for B in blocks}
    a = [{j: sum(st[B][s] * lag([0, *B], j)[0] for B in blocks if j not in B) % q for j in P} for s in range(M)]
    (r,), (rb,), _, V = deal(G("message, attempt"), P, [(M, f, 0)], twist)
    group = P[group:group + D + 1]
    o = [sum(w * (a[s][j] - r[s][j]) for w, j in zip(lag(group, 0), group)) % q for s in range(M)]
    V = G(V, o)
    Q, V = plain(V, [{j: a[s][j] - r[s][j] - o[s] for j in P} for s in range(M)])[-2:]
    shown = [(o[s] + listed({j: embed(rb[s][j]) for j in P}, f)[0]) % q for s in range(M)]
    return [{j: (r[s][j] + o[s]) % q for j in P} for s in range(M)], [sum(st[B][s] for B in blocks) % q for s in range(M)], V, o, shown


def plain(V, vals, twist=None, early=False):
    """The test of the moves: one combination under a zero dealt after the challenge (before it, if early). Gives the form at party N, the points and the history."""
    (z,), (zb,), (rows,), W = deal(V, P, [(E, D, 1)], twist)
    g, z, zb = powers(stream(E, "gamma", W if early else V), M + 1)[1:], inK(z)[0], inK(zb)[0]
    Q = {j: comb([1] + [v[j] for v in vals], [z[j]] + g) for j in P}
    assert listed(Q, D) == ZERO
    return (g, ONE, rows, comb([1, -1], [Q[N], zb[N]])), Q, G(W, Q)


def squares(x, V, lie=0):
    g = [(sum(w * v[j] ** 2 for w, j in zip(lag(P[:2 * f + 1], 0), P)) + lie * (s == 0)) % q for s, v in enumerate(x)]
    return g, G(V, g)


def fold(x, V, S=None, twist=None, lie=None, late=None, live=None, lists=False, reads=True):
    """Step 2 on the squares, among the parties in live. Gives the form behind the end F2, the verdict, and the join with the values of the first fold.
    With late, the pair is dealt after the folds: late changes the first dealing and twist the second."""
    plan = lambda n, pairs: [((n + 2 * pairs) * E, f, 0), (n * E, 2 * f, 1)]
    S, live = S or P, live or P
    if lie is None:
        g, V = squares(x, V)
    (l, z), (lb, _), (rows, _), V = deal(V, S, plan(60, 0) if late else plan(62, 1), late or twist, None if lists else live, reads)
    if lie is not None:  # the dealing went ahead of the level, whose sums the coordinator may change
        g, V = squares(x, V, lie)
    l, z, gamma = inK(l), inK(z), stream(E, "gamma", V)
    V, X, Y = G(V, gamma), *([{j: embed(v[j]) for j in P} for v in x] for _ in "xy")
    Z, c = dict.fromkeys(P, comb(g, powers(gamma, M))), [ONE] * M
    for step, A in enumerate((16, 16, 2)):
        if A == 2:
            if late:
                (l, z), (lb, _), (rows, _), V = deal(V, S, plan(2, 1), twist, live)
                l, z = inK(l), inK(z)
            X, Y, gamma = X + [l.pop()], Y + [l.pop()], None
        pad = [dict.fromkeys(P, ZERO)] * (-len(X) % A)
        gp = powers(gamma, max(len(X), A)) if gamma and step == 0 else [ONE] * A
        X, Y = [{j: mul(v[j], gp[s - s % A]) for j in P} for s, v in enumerate(X)] + pad, Y + pad
        at = lambda T, w, op: [{j: op(w, [v[j] for v in T[t:t + A]]) for j in P} for t in range(0, len(T), A)]
        h, opened, points = [None], [], []
        for u in range(1, 2 * A - 1):
            Xu, Yu, m, zu = at(X, lag(range(A), u), comb), at(Y, lag(range(A), u), comb), l.pop(0), z.pop(0)
            points.append({j: comb([1, -1, 1], [dot([v[j] for v in Xu], [v[j] for v in Yu]), m[j], zu[j]]) for j in live})
            opened.append(listed(points[-1], 2 * f, live))
            h.append({j: comb([1, 1], [m[j], opened[-1]]) for j in P})
        h[0] = Z if A == 2 else {j: comb([1, -1], [Z[j], dot(gp[1:A], [v[j] for v in h[1:A]])]) for j in P}
        first = (gamma, opened) if step == 0 else first
        V = G(V, points if lists else opened)
        r = stream(E, "r", V)
        V, w, wh = G(V, r), lag(range(A), r), lag(range(2 * A - 1), r)
        X, Y, Z = at(X, w, dot), at(Y, w, dot), {j: dot(wh, [v[j] for v in h]) for j in P}
        c = [mul(c[s], w[s // 16 ** step % 16 if A == 16 else 0]) for s in range(M)]
    F = [listed(v, f, live) for v in (X[0], Y[0], Z)]
    theirs = mul(r, listed(inK(lb)[-2], f))  # the cheaters' part of the mask
    return (c, r, rows[-2 * E:-E], comb([1, -1], [F[1], theirs])), mul(F[0], F[1]) == F[2], first


def add(basis, row):  # one step of Gaussian elimination; the last entry is the value shown
    for p, b in basis.items():
        row = [(u - row[p] * v) % q for u, v in zip(row, b)] if row[p] else row
    p = next((p for p, v in enumerate(row[:-1]) if v), None)
    assert p is not None or row[-1] == 0, "the forms do not fit the values shown"
    if p is None:
        return basis
    row = [v * pow(row[p], -1, q) % q for v in row]
    return {k: [(u - b[p] * v) % q for u, v in zip(b, row)] for k, b in basis.items()} | {p: row}


def solve(rows):
    basis = functools.reduce(add, [[v % q for v in row] for row in rows], {})
    return [basis[p][-1] for p in range(len(rows[0]) - 1)]


def report(name, forms, truth, want):
    """A form is (weights of the secrets, weight of the mask, honest rows in the 16 values of the mask, value shown less the cheaters' part)."""
    names = list(dict.fromkeys(k for x in forms for v in x[2] for k in v))
    basis, rk, off = {}, [], len(names)
    for c, r, rows, val in forms:
        cols = [mul(r, [int(e == t) for e in range(E)]) for t in range(E)]
        for e in range(E):
            basis = add(basis, [sum(w[e] * v.get(k, 0) for w, v in zip(cols, rows)) % q for k in names] + [v[e] for v in c] + [val[e]])
        rk.append(sum(p >= off for p in basis))
    read = sum(basis[off + s][-1] == truth[s] for s in range(M)) if rk[-1] == M else 0
    check(f"{name}: ranks {' '.join(map(str, rk))}; secrets read {read} of {M}", (rk, read) == want)


def ratios(one, two, g):
    """From the first folds of two runs and the squares g: each input s of 16 to 79 over the input s - s mod 16, whose square is known."""
    w = [comb([1, -1], pair) for pair in zip(powers(one[0], M)[16::16], powers(two[0], M)[16::16])]
    late = [solve([[v[e] for v in w] + [one[1][u - 1][e] - two[1][u - 1][e]] for e in range(E)]) for u in range(16, 31)]
    out = []
    for b in range(1, 5):
        B = solve([[pow(u, k, q) for k in range(31)] + [v] for u, v in enumerate(g[16 * b:16 * b + 16] + [p[b - 1] for p in late])])
        A = [1]  # the root of B(U)/B(0) that is 1 at 0
        for k in range(1, 16):
            A.append((B[k] * pow(B[0], -1, q) - sum(A[i] * A[k - i] for i in range(1, k))) * pow(2, -1, q) % q)
        out += [sum(c * j ** k for k, c in enumerate(A)) % q for j in range(16)]
    return out


def ring(a, b):  # in F_q[X]/(X^256 + 1)
    a, b = (int.from_bytes(b"".join((v % q).to_bytes(8, "little") for v in p), "little") for p in (a, b))
    c = (a * b).to_bytes(4096, "little")
    c = [int.from_bytes(c[i:i + 8], "little") for i in range(0, 4096, 8)]
    return [(u - v) % q for u, v in zip(c[:256], c[256:])]


def centred(v):
    return (v + q // 2) % q - q // 2


def signs(seed, other=False):
    """Slots as in A.3 and A.5 of Gyre. Gives whether s1 is the one choice that c divides into [-4, 4], the tests by division, and the coefficients with no candidate."""
    a, s1 = stream(80453, seed, "a"), [[v % 9 - 4 for v in stream(256, seed, "s", e)] for e in range(5)]
    draw = stream(256, seed, "c")
    c = [(1 - 2 * (v % 2)) * (v in sorted(draw)[:49]) for v in draw]
    number = lambda vals, slot: sum((vals[i] <= q // 2) << t for t, i in enumerate(slot))
    kept = [i for i, v in enumerate(a) if v]
    slots = [s for s in (kept[23 * t:23 * t + 23] for t in range(2830)) if number(a, s) < q][:1280]  # the true run shows zeros and kept slots
    psi = [(number(a, s) + 8 * y) % q for s, y in zip(slots, sum((ring(c, s) for s in s1), []))]
    psi = stream(1280, seed, "another attempt") if other else psi
    flip = stream(5029, seed, "signs")
    seen = [None] * 16 + [v if flip[i // 16] % 2 else -v % q for i, v in enumerate(a)][16:]  # all that the solver takes from a
    left, eighth = [], pow(8, -1, q)
    for s, p in zip(slots, psi):
        if s[0] < 16:
            left.append(range(-196, 197))
            continue
        masks = [(0, sum(1 << t for t, i in enumerate(s) if i // 16 == b)) for b in {i // 16 for i in s}]
        assert len(masks) <= 3
        ys = [centred((p - (number(seen, s) ^ sum(m))) * eighth) for m in itertools.product(*masks)]
        left.append(sorted({y for y in ys if abs(y) <= 196}))
    inv = [1] + [0] * 255
    for bit in bin(q - 2)[2:]:  # c^(q - 2) inverts c, since the ring is a product of fields F_q
        inv = ring(ring(inv, inv), c) if bit == "1" else ring(inv, inv)
    assert ring(inv, c) == [1] + [0] * 255
    tests, found = 0, []
    for e in range(5):
        ys = left[256 * e:256 * e + 256]
        many = [t for t, v in enumerate(ys) if len(v) != 1]
        base = ring([v[0] if len(v) == 1 else 0 for v in ys], inv)
        shift = [[-v for v in inv[256 - t:]] + inv[:256 - t] for t in many]
        at = lambda k, pick: centred(base[k] + sum(y * w[k] for y, w in zip(pick, shift)))
        picks = list(itertools.product(*(ys[t] for t in many)))
        found.append([[at(k, pick) for k in range(256)] for pick in picks if all(abs(at(k, pick)) <= 4 for k in range(256))])
        tests += len(picks)
    return found == [[s] for s in s1], tests, sum(not v for v in left)


full, none = ([0, 16, 32, 48, 64, 80], M), ([0] * 6, 0)
for n, t in ((5, 1), (9, 2)):
    setting(n, t, (1,))
    x, a, V, o, shown = move()
    runs = [fold(x, V, twist=("entry", k), live=P[:-1]) for k in range(6)]
    check(f"N = {n}, f = {t}, six headers of one cheater, party {n} left out: every test and every check passes", all(v[1] for v in runs))
    report(f"N = {n}, f = {t}, six headers of one cheater", [v[0] for v in runs], a, full)
ratio = ratios(runs[0][2], runs[1][2], squares(x, V)[0])
check("two of these runs, first folds alone: inputs 16 to 79 read up to one sign for each 16", all(ratio[s - 16] * a[s - s % 16] % q == a[s] for s in range(16, M)))
try:
    refused = not deal(V, P, [(E, f, 0)], ("entry", 0))
except AssertionError as e:
    refused = str(e) == "refused"
check("control, party 9 is shown such a header: it refuses", refused)
runs = [fold(x, V, twist=("entry", k), late=("entry", "chain", k // 2), live=P[:-1])[0] for k in range(10)]
report("pair dealt after the folds, five chains of two runs", runs, a, ([0, 16, 16, 32, 32, 48, 48, 64, 64, 80], M))
report("control, one run of each chain", runs[::2], a, ([0] * 5, 0))
setting(9, 2, ())
some = [list(L) for L in itertools.islice(itertools.combinations(P, 3 * f + 1), 6)]
runs = [fold(x, V, live=L, lists=True) for L in some]
check("six lists of seven points, hashed, no cheater: every test and every check passes", all(v[1] for v in runs))
report("six lists of seven points, hashed, no cheater", [v[0] for v in runs], a, full)
report("control, the same lists when the history takes values", [fold(x, V, live=L)[0] for L in some], a, none)
runs = [fold(x, V, lie=k) for k in range(6)]
check("five false replies after the dealing: only the true run passes, and all ends open", [v[1] for v in runs] == [True] + [False] * 5)
report("five false replies, no cheater", [v[0] for v in runs], a, full)
for reads, name, want in ((True, "control, another set of dealers in each run", ([0] * 7, 0)), (False, "the same when streams omit the dealers", ([0, 10, 23, 38, 53, 69, 80], M))):
    report(name, [fold(x, V, S=[i for i in P if i != k], reads=reads)[0] for k in range(1, 8)], a, want)
setting(9, 2, (1, 2))
x, a, V, o, shown = move()
g, W = squares(x, V)
vals = [{j: v[j] ** 2 - g[s] for j in P} for s, v in enumerate(x)]
for early, name, want in ((False, "control, the test of the moves on the squares, six dealings of two cheaters", none), (True, "the same with the zero before the challenge", full)):
    report(name, [plain(W, vals, ("points", k), early)[0] for k in range(6)], [v[N] % q for v in vals], want)
runs = [move(("points", k), k + 1)[3:] for k in range(3)]
check("control, the moves: three dealings of two cheaters and three groups change them by the cheaters' parts", all(u != o and v == shown for u, v in runs))
runs = [signs(k) for k in range(100)]
check(f"full size, from signs to the key: s1 is the one choice that passes in {sum(v[0] for v in runs)} of 100 trials, at most {max(v[1] for v in runs)} tests by division", all(v[0] for v in runs))
runs = [signs(k, True) for k in range(5)]
check(f"control, psi of another attempt: no choice passes, and at least {min(v[2] for v in runs)} of 1280 coefficients have no candidate", not any(v[0] or v[1] for v in runs))
sys.exit(1 if bad else 0)
