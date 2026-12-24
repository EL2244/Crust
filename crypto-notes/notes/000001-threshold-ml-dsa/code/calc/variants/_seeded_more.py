"""Plays on labels, pads, corrections, openings, cookies and records, for stateless_seeded_inputs.py."""
from _seeded_plays import *


def part(r, k, j):
    """The parts of party j in round k, by place, and the groups."""
    v, has = zeros(len(r.vals[k])), zeros(len(r.vals[k]))
    for i, y in r.ans[k][j]["parts"]:
        v[i], has[i] = y, 1
    return v, has.astype(bool)


def summed(r, k, ans):
    """Takes the sums of the parts in ans as the values of round k of the run r. False if an answer is missing."""
    if all(o and "parts" in o for o in ans.values()):
        v = r.vals[k] = zeros(1 + max(i.max() for o in ans.values() for i, _ in o["parts"]))
        for o in ans.values():
            for i, y in o["parts"]:
                v[i] = (v[i] + y) % Q
        return True


def weight(level, n, j): return np.array([dict(zip(g, lag(g, 0))).get(j, 0) for g, _ in windows(level, N, 2 * F + 1)])[np.arange(n) % N]


def twice(n, what):
    """Two runs that differ in one name. They share the masks of their moves, or their inputs."""
    n.born()
    kw, r = {"a": dict(a=1), "msg": dict(msg=M2)}.get(what, {}), true(n)
    if what == "code":
        [setattr(x, "code", TWO) for x in n.P.values()]
    if what == "salt":      # a second sharing of the key on the same seeds and pair keys, as two histories of a key generation give
        k2 = n.deal(b"dealer", COVER, like=n.key, keep=("seeds", "pairs", "rho", "s1", "s2"))
        [x.approve(k2["kid"], b"", M) for x in n.P.values()]
        kw = dict(key=k2)
    s = Run(n, **kw)
    if not s.to(30):
        return False
    d = (r.vals[2] - s.vals[2])[:n.p.bits] % Q
    return two_challenges(r, s) or d.all() and key_from(r, root_of(squares(r), squares(s), d))


def streams(n, how):
    """Public corrections tie hidden points, if streams name too little. One mask shows, or all."""
    r = true(n.born())
    if how == "row":
        d = (r.vals[2][:n.p.bits] - np.roll(r.vals[2], -(N - F))[:n.p.bits]) % Q      # places that lie N - f apart take one mask
        g = np.append(squares(r), zeros(N))
        a = root_of(g[:n.p.bits], g[N - F:n.p.bits + N - F], d)
        a[-(N - F):] = (a[-2 * (N - F):-(N - F)] - d[-2 * (N - F):-(N - F)]) % Q
        return key_from(r, a)
    k = 1 if how == "ends" else 25
    d = Dealt(r, k)
    if how == "kind":      # the masking polynomial repeats the row
        for f in [r] + [redeal(r, k, t) for t in range(6)]:
            [d.hear(f, j, f.back[j][k - 1]) for j in n.good]
        for (i, j, o, t), v in list(d.var.items()):
            if t == 0 and i != j:
                d.rows.append(({v: e_(n)[0], d.var[i, j, o, 1]: -e_(n)[0]}, zeros(n.p.e)))
        return d.shown()
    held, cor = mine(r, 1), lambda i, j: r.cor(1, i, j, "mask", d.n)[:d.n]
    idx, A, Y = {i: x for x, i in enumerate(n.good)}, [], []      # the unknown is the value at 0 of each honest row
    w = lambda i, j: lag((0,) + n.C, j)
    for i, j in combinations(n.good, 2):      # P_i(j) less its correction equals P_j(i) less its correction
        row = zeros(len(idx))
        row[idx[i]], row[idx[j]] = w(i, j)[0], -w(j, i)[0]
        rest = lambda i, j: mix(w(i, j)[1:], [held[c]["pts", "mask"][i][:d.n] for c in n.C]) - cor(i, j)
        A.append(row), Y.append((rest(j, i) - rest(i, j)) % Q)
    out = []
    for t in (0, 1):      # one value of each row stays hidden, and two squares give it
        got = solved(np.array(A + [np.eye(len(idx), dtype=np.int64)[0]]), np.array(Y + [zeros(d.n) + t]))
        P0 = {i: got[idx[i]] for i in idx} | {c: at({**{x: st["pts", "mask"][c][:d.n] for x, st in held.items()}, n.good[0]: d.stream(c, n.good[0])[:d.n] + cor(c, n.good[0])}, 0) for c in n.C}
        out.append(((extract(n, P0, n.p.inputs) + r.vals[2]) % Q)[:n.p.bits].reshape(-1, N - F))
    b, a, g = out[0], (out[1] - out[0]) % Q, squares(r).reshape(-1, N - F)
    sq = lambda x: x * x % Q
    t = ((g[:, 3] - sq(b[:, 3])) * sq(a[:, 4]) - (g[:, 4] - sq(b[:, 4])) * sq(a[:, 3])) % Q * inv(2 * a[:, 3] * a[:, 4] % Q * ((b[:, 3] * a[:, 4] - b[:, 4] * a[:, 3]) % Q) % Q) % Q
    return key_from(r, ((a * t[:, None] + b) % Q).ravel())


def early(n):
    """Masks that are dealt before the values that they mask are fixed. A false D gives other gates under the same masks."""
    r = true(n.born())
    f = r.fork(13)
    f.step(values=lambda v: np.append(v[:-2], v[-2:] // 2))
    if f.to(17):
        d = (judge(r, 5) - judge(f, 5)) % Q
        return d.any() and np.array_equal(d, (r.vals[16] - f.vals[16]) % Q)


def pads(n, how):
    r = true(n.born())
    p, h, c = n.p, n.good, n.C[0]
    if how in ("V", "place"):      # two attempts, or places of one group, share a pad
        s = true(n, a=1) if how == "V" else r
        turn = (lambda x: x) if how == "V" else lambda x: np.roll(x, -N)
        pts, d = {j: (part(r, 2, j)[0] - turn(part(s, 2, j)[0])) * inv(weight(0, p.inputs, j)) % Q for j in ALL}, zeros(p.inputs)
        for g, idx in windows(0, p.inputs, 2 * F + 1):
            d[idx] = from_points(r, {j: pts[j] for j in g}, {B: (x - turn(seen(s)[B])) % Q for B, x in seen(r).items()})[idx]
        a = root_of(squares(r), turn(np.append(squares(s), zeros(N)))[:p.bits], d[:p.bits])
        if how == "place":
            a[-N:] = (a[-2 * N:-N] - d[p.bits - 2 * N:p.bits - N]) % Q
        return key_from(r, a)
    pts = {}
    for j in h:      # the request names groups
        rest = [i for i in h if i != j][:2 * F - 1]
        ask = lambda g: r.fork(1, say=dict(groups=tuple(sorted(g)))).ask(j)
        pad = lambda g, x: vals(n.key["pairs"][min(j, x), max(j, x)], p.inputs, "pad", mine(r, 1)[c]["V"], 1, g) * (1 if j < x else -1)
        if how == "small":
            g = tuple(sorted((j,) + n.C))
            o = ask(g)
            if not o or len(o["parts"]) != 1:
                return False
            pts[j] = (o["parts"][0][1] - sum(pad(g, x) for x in n.C)) * pow(lag(g, 0)[g.index(j)], -1, Q) % Q
        else:
            g1, g2 = (tuple(sorted([j, x] + rest)) for x in n.C)
            o1, o2 = ask(g1), ask(g2)
            if not o1 or len(o1["parts"]) != 1:
                return False
            lab = lambda g: g if "pad group" not in n.drop else None
            y = o1["parts"][0][1] - pad(lab(g1), n.C[0]) - o2["parts"][0][1] + pad(lab(g2), n.C[1])
            pts[j] = y * pow(lag(g1, 0)[g1.index(j)] - lag(g2, 0)[g2.index(j)], -1, Q) % Q
    return key_from(r, from_points(r, pts))


def squared(r, f, j, e):
    """The point a(j) from the parts of the squares on a(j) and on a(j) - e under one pad."""
    (v, has), p = part(r, 5, j), r.n.p
    w = zeros(len(v))
    for i, y in f["parts"]:
        w[i] = y
    lam = weight(1, len(v), j)
    y = (v - w) * inv(lam) % Q
    return ((y[p.trits:] + e * e) % Q * inv(2 * e % Q) % Q), has[p.trits:]


def shifted(n, how):
    """After a restart an honest party takes another correction behind its cookie, and its squares show its points."""
    n.born()
    c, p, a, done = n.C[0], n.p, zeros(n.p.bits), zeros(n.p.bits).astype(bool)
    r = Run(n)
    rows = n.P[c].rows(0)
    E = np.append(np.ones(rows, np.int64), zeros(p.e))

    def two(ans):      # the header of the cheater holds two entries for each receiver
        for c in n.C:
            x = ans[c]
            x["leaves"] = x["leaves"] + [n.P[c].leaf(r.state(c)["V"], c, j, dict(mask=(y["mask"] + E) % Q)) for j, y in x["corr"].items()]
            r.retag(ans, c, "H", G("root", x["leaves"]))
    if not r.to(30, {1: dict(answers=two)} if how == "place" else {}):
        return False
    for j in n.good:
        i = next((i for i in (n.C if how in ("place", "header") else ALL) if i in r.back[j][0]["corr"]), None)
        if i is None:
            continue
        L, k, y = r.back[j][0]["corr"][i]
        cor = {x: v for x, v in r.back[j][0]["corr"].items() if x != i}
        if how != "absent":
            cor[i] = (L, k + len(L) // 2 * (how == "place"), dict(mask=(y["mask"] + E) % Q))
        first = dict(r.back[j][0], corr=cor)
        if how == "header":      # another header of the cheater, with a matching entry
            L = [n.P[i].leaf(mine(r, 0)[i]["V"], i, j, cor[i][2]) if x == k else y for x, y in enumerate(L)]
            cor[i], first = (L, k, cor[i][2]), swap(first, "H", i, G("root", L))
        n.P[j].restart()
        o = r.ask(j, whole=True, cookie=r.cook[5][j], back=[first] + r.back[j][1:4])
        if not o:
            return False
        sh = -E[:rows] if how != "absent" else r.cor(1, i, j, "mask", rows)[:rows]
        pt, has = squared(r, o, j, np.stack([sh * pow(i, g, Q) % Q for g in range(N - F)], 1).ravel()[:p.bits])
        held = {x: st["a"][:p.bits] for x, st in mine(r, 2).items()}
        a, done = np.where(has, at({**held, j: pt}, 0), a), done | has
    return done.all() and key_from(r, a)


def untested(n, rewrite, fitted=False):
    """A false correction under a matching header. The announced moves are fitted to it, so only the test of the dealing can catch it.
    rewrite names the receivers whose list shows another point of the cheated party. If it is None, each receiver gets a list that fits its own point."""
    r = true(n.born())
    p, c, rows = n.p, n.C[0], n.P[1].rows(0)
    j = next(j for j in n.P[c].takers(dict(say={}), c, "mask") if j in n.good)
    n.P[c].lie = {(0, "mask"): lambda x: np.append(zeros(rows) + 1, zeros(p.e)) * (x == j)}
    if fitted:      # the masking polynomial is fitted to the challenge
        probe = r.fork(0)
        probe.to(2)
        gam = mine(probe, 1)[c]["coins", "mask"][1][c]
        n.P[c].lie = {(0, "mask"): lambda x: np.append(zeros(rows) + 1, -comb(gam, zeros(rows) + 1)) * (x == j)}
    e = np.tile([pow(c, g, Q) for g in range(N - F)], rows)[:p.inputs]
    k = -e * lag(tuple(n.good), 0)[n.good.index(j)] % Q
    f = r.fork(0)
    rest = lambda b: {i: y for i, y, _ in b["lists"]["T"] if i != j}
    fix = lambda x, b: swap(b, "T", j, at(dict(list(rest(b).items())[:F + 1]), j)) if x in rewrite(j) else b
    if rewrite is None:
        def fix(x, b):
            L = {i: y for i, y, _ in b["lists"]["T"]}
            base = {i: L[i] for i in ([x] + [i for i in n.good if i not in (x, j)])[:F + 1]}
            for i in sorted(set(ALL) - set(base)):
                y = at(base, i)
                b = swap(b, "T", i, y, n.P[i].tags(f.ctxof(i), "T", f.state(i), y).get(x) if i in n.C else None)
            return b
    bend = lambda ans: [f.retag(ans, x, "C", at({i: ans[i]["C"]["body"] for i in n.good}, x)) for x in n.C]
    if not f.to(5, {2: dict(values=lambda v: (r.vals[2] + k) % Q, deliver=fix), 4: dict(answers=bend)}):
        return False
    w, lam, e, k = lag((0,) + n.C, j), weight(1, len(r.vals[5]), j)[p.trits:], e[:p.bits], k[:p.bits]
    known = mix(w[1:], [st["a"][:p.bits] for st in mine(r, 2).values()])      # a(j) is w0 a plus this
    return key_from(r, (squares(f) - squares(r) - k * k - lam * ((2 * e * ((known + k) % Q) + e * e) % Q)) % Q * inv((2 * k + 2 * lam * e % Q * w[0]) % Q) % Q)


def cubes(n):
    """False squares of the inputs for trits, and the cubes open on them."""
    r = true(n.born())
    p, f = n.p, r.fork(4)
    return f.to(8, {5: dict(values=lambda v: np.append(v[:p.trits] + 1, v[p.trits:]) % Q)}) and np.array_equal((f.vals[8] - r.vals[8])[-p.trits:] % Q, judge(r, 0)[p.bits:p.bits + p.trits])


def tests_(n):
    """A false product of a slot, and the range test opens on it."""
    r = true(n.born())
    f = r.fork(7)
    return f.to(11, {8: dict(values=lambda v: (v + (np.arange(len(v)) % 2 == 0) * (np.arange(len(v)) < 2 * n.p.ns)) % Q)}) and np.array_equal((f.vals[11] - r.vals[11]) % Q, judge(r, 2)[1::2])


def slots_(n):
    """A range test is announced as failed, so other slots serve for R, and D opens on them beside the true run."""
    r = true(n.born())
    f = r.fork(10)
    first = np.flatnonzero(~residue(r.vals[11]))[n.p.nl]
    if (~residue(r.vals[11])).all() and f.to(15, {11: dict(values=lambda v: np.where(np.arange(len(v)) == first, 1, v))}) and f.step() is not None:
        b = at({j: next(s for (_, V), s in n.P[j].mem.items() if V == r.cook[12][j][1])["bit"] for j in ALL[:F + 1]}, 0)[:23 * n.p.ns].reshape(-1, 23)
        return np.array_equal((f.vals[14] - r.vals[14])[-n.p.nk:] % Q, (number(b[first:first + n.p.nk]) - number(b[first + 1:first + 1 + n.p.nk])) % Q)


def challenge2(n, how):
    """A second challenge on one nonce."""
    r = true(n.born((6, 7) if how == "tags" else (2, 6)))
    p, c = n.p, n.C[0]
    if how in ("D", "range"):
        f = r.fork(13)
        return f.to(30, {14: dict(values=lambda v: np.append(v[:-1], v[-1] + (1 if how == "D" else Q)))}) and two_challenges(r, f)
    f = r.fork(28)
    if how == "own":      # each party finds its own point moved. Any answer counts.
        f.step(deliver=lambda j, b: swap(b, "E", j, (f.ans[29][j]["E"]["body"] + 1) % Q))
        return any([f.ask(j) for j in n.good])
    if how == "cookie":      # all points move by a constant, behind the true cookie of step 29
        for t in range(1, 4):
            bad = {j: dict(lists=dict(E=[(i, (y + t) % Q, None) for i, y, _ in r.back[j][28]["lists"]["E"]])) for j in ALL}
            f.pts[29] = dict(E={i: y for i, y, _ in bad[1]["lists"]["E"]})
            if summed(f, 30, {j: r.ask(j, whole=True, cookie=r.cook[30][j], back=r.back[j][:28] + [bad[j]]) for j in ALL}) and two_challenges(r, f):
                return True
        return False
    if how in ("E", "again"):
        f.step(answers=lambda ans: f.retag(ans, c, "E", (ans[c]["E"]["body"] + pow(lag((1, 2, 3), 0)[1], -1, Q)) % Q))
        if how == "E":
            return f.step() and two_challenges(r, f)
        for j in ALL:      # round 30 is left out, so the points of E are never the newest list
            f.back[j] = f.back[j] + [dict(values=r.vals[30], lists={})]
        if not f.step() or f.step() is None or not all(f.ans[32].values()):
            return False
        d, g = f.public()[2] - r.public()[2], f.state(c)["gamma"]
        col = [comb(g, np.append(8 * p.turn(d, u), 16 * p.turn(d, p.A(n.key["rho"], u))) % Q) for u in np.eye(2, dtype=np.int64)]
        y = at({j: pt(f.ans[32][j], "Q") for j in n.good}, 0) + comb(g, np.append(zeros(2), 16 * p.turn(d, n.key["t"])) % Q)
        got = solved(np.stack(col, 1), y[:, None] % Q)
        return len(got) == 2 and n.falls(np.array([got[0][0], got[1][0]]))
    f.step()
    j, A, Y = 5, [], []      # party 5 is the only honest member of the group of the first value of psi
    for t in range(4):
        L = f.back[j][28]["lists"]["E"]
        poly = {0: at({i: y for i, y, _ in L[:F + 1]}, 0) + t, j: f.ans[29][j]["E"]["body"], c: L[c - 1][1]}
        b = dict(lists=dict(E=[(i, at(poly, i), x) for i, _, x in L]))
        o, st = f.ask(j, back=f.back[j][:28] + [b]), None
        if not o or not f.ask(c, back=f.back[c][:28] + [b]):
            return False
        st = next(s for (_, V), s in n.P[c].mem.items() if V == o["cookie"][1])
        g = (5, 6, 7)
        y = (o["parts"][0][1][0] - sum(vals(n.key["pairs"][j, x], 4, "pad", st["V"], 29, g)[0] for x in n.C)) * pow(lag(g, 0)[0], -1, Q) % Q
        A.append([1, 8 * st["c"][0], -8 * st["c"][1]]), Y.append([y])
    got = solved(np.array(A), np.array(Y))
    return 1 in got and 2 in got and n.falls(at({j: np.array([got[1][0], got[2][0]]), **{x: n.P[x].disk[n.key["kid"]][0]["s1"] for x in n.C}}, 0))


def named(n, cookie=True):
    """A refusal that names its test. On a path with a false D, behind a true cookie or with fits left to the end, the test of the own point of E tells whether the carry changed."""
    n.born()
    p, j, left = n.p, n.good[0], [np.array([x, y]) for x in range(-4, 5) for y in range(-4, 5)]
    for a in range(8):
        r = true(n, a=a)
        E0 = at(dict(list(r.pts[29]["E"].items())[:F + 1]), 0)

        def same(k, T):
            f = r.fork(13)
            f.to(28, {14: dict(values=lambda v: np.where(np.arange(len(v)) == len(v) - p.nk + k, Q - 256 * T, v))})
            poly = {0: E0, **{c: f.ask(c)["E"]["body"] for c in n.C}}
            f.ask(j, whole=True, cookie=r.cook[29][j] if cookie else None, back=f.back[j][:28] + [dict(lists=dict(E=[(i, at(poly, i), G(i)) for i in ALL]))])
            return n.refused[-1][2]
        top = []
        for k in range(p.nk):
            lo, hi, w = 1, 32736, same(k, 1)
            if w not in ("own E", "tags E"):
                return False
            while hi - lo > 1:
                lo, hi = ((lo + hi) // 2, hi) if same(k, (lo + hi) // 2) == w else (lo, (lo + hi) // 2)
            top.append(lo)
        _, _, c, v = r.public()
        left = [s for s in left if ((v[p.nl:] + 16 * p.turn(c, s % Q) - r.vals[14][-p.nk:] - 256 * np.array(top)) % Q < 256).all()]
        [x.restart() for x in n.P.values()]
        if len(left) < 2:
            return len(left) == 1 and n.falls(p.undo([int(x) for x in vals(n.key["rho"], 2)], (n.key["t"] - left[0]) % Q))
