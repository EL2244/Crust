"""Plays on dealings, checks and histories, for stateless_seeded_inputs.py. Each gives True if the move worked."""
from _seeded_tools import *


def second(n, how, k=1, kind="mask"):
    """Second challenges on honest dealings."""
    r = true(n.born())
    d, tries = Dealt(r, k, kind), 26 if k == 1 else 14
    forks = [r] + [redeal(r, k, t, kind) for t in range(95 if how == "joint" else 8)]
    old = [true(n, 1, a=a) for a in range(1, tries)] if how == "V" else []
    for j in n.good[:1] if how == "joint" else n.good:
        fix = [i for i in n.good if i != j and j in n.P[j].fixers(dict(say={}), i, kind)]
        [d.hear(f, j, f.back[j][k - 1]) for f in forks]
        b = r.back[j][k - 1]
        if how == "own":
            [d.hear(r, j, swap(b, "H", j, G(t))) for t in range(tries)]
        for i in fix:
            if how in ("tags", "body"):
                [d.hear(r, j, swap(b, "H", i, G(t), G(t) if how == "tags" else None)) for t in range(tries)]
            if how == "V":
                [d.hear(r, j, swap(b, "H", i, o.ans[1][i]["H"]["body"], o.ans[1][i]["H"]["tags"][j])) for o in old]
            for f in forks if how == "ends" else ():
                d.hear(f, j, swap(f.back[j][k - 1], "H", i, r.ans[k][j]["H"]["body"], r.ans[k][j]["H"]["tags"][i]))
    return d.shown()


def sets(n):
    """The request names the receivers of streams."""
    r = true(n.born())
    d = Dealt(r, 25)
    for v, told in enumerate([None, (1, 2, 3, 4, 5), (7, 6, 5, 4, 3), (1, 3, 5, 7, 2)]):
        base = r.fork(24, say=dict(receivers=told) if told else {})
        for f in [base] * base.step() + [redeal(base, 25, t) for t in range(6)]:
            [d.hear(f, j, f.back[j][24], v) for j in n.good]
    return d.shown()


def lists(n, how):
    """A list of headers without one honest dealer, or in another order, under one dealing. The moves of groups that answer show this dealer's values."""
    r = true(n.born())
    held, m = mine(r, 1), zeros(N - F, r.P[1].rows(0))
    P0 = {c: at({**{x: st["pts", "mask"][c] for x, st in held.items()}, n.good[0]: Dealt(r, 1).stream(c, n.good[0]) + r.cor(1, c, n.good[0], "mask", m.shape[1])}, 0)[:m.shape[1]] for c in n.C}
    for h in n.good:
        c = n.C[0]
        turn = lambda L: [next(y for y in L if y[0] == {h: c, c: h}.get(x[0], x[0])) for x in L]
        lie = lambda j, b: dict(b, lists=dict(H=turn(b["lists"]["H"]) if how == "order" else [x for x in b["lists"]["H"] if x[0] != h]))
        f = r.fork(0)
        f.step(deliver=lie)
        ans, v, seen = {j: f.ask(j) for j in ALL}, zeros(n.p.inputs), zeros(n.p.inputs)
        for j, x in ans.items():
            for i, y in (x or {}).get("parts", ()):
                v[i], seen[i] = (v[i] + y) % Q, seen[i] + 1
        diff, ok = (np.append(x, zeros(m.size - len(x))).reshape(-1, N - F) for x in ((v - r.vals[2]) % Q, seen == 2 * F + 1))
        if how == "order":
            if not ok[:-1, 1].all():      # the last row holds one value, which is no input for a bit
                return False
            P0[h] = (diff[:, 1] * pow(h - c, -1, Q) + P0[c]) % Q
        else:
            if not ok.any(1).all():
                return False
            g = ok.argmax(1)
            P0[h] = diff[np.arange(len(g)), g] * inv(h ** g) % Q
    return key_from(r, (extract(n, P0, n.p.inputs) + r.vals[2]) % Q)


def fit(pts, c, degree=2 * F):
    """The value at c that puts 0 at 0, among the first points."""
    xs = tuple(pts)[:degree + 1]
    return at({0: 0 * pts[c], **{x: pts[x] for x in xs if x != c}}, c)


def moved(n, how):
    """False moves pass check 1, and the squares open on shifted inputs."""
    r = true(n.born())
    p, (c, c2), d = n.p, n.C, np.ones(n.p.inputs, np.int64)
    say = {"phase": dict(omit=list(range(p.inputs))), "skip": dict(skip=(3,))}.get(how, {})
    if how == "kernel":      # gamma does not read the values, so the shift can lie in its kernel
        pw = powers(mine(r, 3)[c]["gamma"], p.inputs)
        got = solved(pw[-2:].T, (-pw[:-2].sum(0) % Q)[:, None])
        d[-2:] = got[0][0], got[1][0]
    f = Run(n, say=say) if how == "skip" else r.fork(1)
    if not f.to(2, {2: dict(values=lambda v: (v + d) % Q)}):
        return False
    f.say = say
    if how in ("zero", "W", "gamma", "theta"):      # a corrupt dealer puts a value at 0 that cancels the lie
        probe = f.fork(2)
        if not probe.to(3) or not probe.step():
            return False
        kap = comb(mine(probe, 3)[c]["gamma"], d)
        lift = lambda x, a, b: lambda j: np.append(a, b) * lag((0,) + n.P[x].fixers(dict(say={}), x, "zero"), j)[0] % Q
        n.P[c2].lie = {(2, "zero"): lift(c2, kap, 0 * kap)}
        probe = f.fork(2)
        probe.to(3), probe.step()
        theta, gam = mine(probe, 3)[c]["coins", "zero"]
        if how == "gamma":
            n.P[c2].lie = {(2, "zero"): lift(c2, kap, -kmul(gam[c2], kap))}
        if how == "theta":
            n.P[c].lie = {(2, "zero"): lift(c, 0 * kap, -kmul(theta[c2 - c - 1], kmul(gam[c2], kap)))}
    bend = lambda k: lambda ans: f.half(ans, c, k, fit({j: pt(ans[j], k) for j in ALL}, c))
    k = 4 if how == "skip" else 5
    return f.to(k, {4: dict(answers=bend(how))} if how in "QW" else {}) and k in f.vals and key_from(r, root_of(squares(r), squares(f, k), -np.ones(p.bits, np.int64)))


def replays(n, how):
    """Points of check 1 under many challenges and one zero, or none."""
    r = true(n.born())
    A, Y, p = [], [], n.p
    for t in range(p.inputs // p.e + 4):
        d = vals(b"", p.inputs, t) * (how != "headers")
        f = redeal(r, 3, t, "zero") if how == "headers" else r.fork(1)
        if f is None or not f.to(3, {2: dict(values=lambda v: (v + d) % Q)}):
            return False
        f.step()
        if not all(f.ans[4].values()):
            return False
        st = {c: f.state(c) for c in n.C}
        g, D = st[n.C[0]]["gamma"], Dealt(f, 3, "zero")
        D.V = n.P[n.C[0]].under(mine(f, 2)[n.C[0]], "zero", None)
        cheat = lambda j: sum(D.stream(c, j)[:p.e] + f.cor(3, c, j, "zero", p.e)[:p.e] for c in n.C) * (how != "none")
        A.append(np.concatenate([powers(g, p.inputs).T, e_(n) * (how != "none")], 1))
        Y.append(np.stack([(pt(f.ans[4][j], "Q") + comb(g, d) - cheat(j)) % Q for j in n.good], 1))
    got = solved(np.concatenate(A), np.concatenate(Y))
    return all(i in got for i in range(p.inputs)) and key_from(r, from_points(r, {j: np.array([got[i][x] for i in range(p.inputs)]) for x, j in enumerate(n.good)}))


def passing(n, msg=M):
    sig, a, runs = sign(n, msg)
    assert n.valid(msg, sig)
    return sig, a, runs


def further(n, sig, a, rej, msg=M, **kw):
    """Looks for a second signature above attempt a. rej[j] holds what j is shown for the attempts up to a. One honest share of m is enough."""
    for c in n.C:
        n.P[c].lie = {}
    for b in range(a + 1, a + 12):
        r = Run(n, msg, b, **kw)
        r.rej = rej
        out = r.end()
        if out != "rejected":
            return out != sig and n.valid(msg, out)
        [rej[j].update({b: r.ans[r.at + 1][j]["rejected"]}) for j in ALL]


def falsely(n, how):
    """A passing attempt is counted as rejected, and a later one releases."""
    sig, a, runs = passing(n.born())
    r, c, rej = runs[-1], n.C[0], {j: dict(x) for j, x in runs[-1].rej.items()}
    if how == "void":      # a false square with no root
        f = r.fork(4)
        f.step(values=lambda v: np.append(v[:-1], v[-1] * 10 % Q))
    elif how == "padded":      # a false void behind a true cookie of step 20, in a transcript that goes on
        f = r.fork(4)
        f.to(7, {5: dict(values=lambda v: np.append(v[:-4], 0 * v[-4:]))})
        for j in ALL:
            rej[j][a] = (f.ask(j, whole=True, cookie=r.cook[21][j], back=f.back[j] + r.back[j][7:20]) or {}).get("rejected")
        return further(n, sig, a, rej)
    elif how in ("check 2", "check 3", "check 4"):
        k = {"check 2": 5, "check 3": 8, "check 4": 11}[how]
        f = r.fork(k - 1)
        f.step(values=lambda v: np.append(v[:-4], 0 * v[-4:]))
        f.to(k + 2)
    else:
        f = r.fork(29)
        f.step(values=lambda v: v + Q * (np.arange(len(v)) == 0) if how == "range" else np.append(0, v[1:]))
        if how in ("own W", "tags W"):
            probe = f.fork(30)
            if not probe.to(31) or not probe.step():
                return False
            kap = comb(mine(probe, 31)[c]["gamma"], (np.append(0, r.vals[30][1:]) - r.vals[30]) % Q)
            n.P[c].lie = {(30, "zero"): lambda j: np.append(kap, 0 * kap) * lag((0,) + n.P[c].fixers(dict(say={}), c, "zero"), j)[0] % Q}

        def bend(j, b):      # each receiver gets a list of its own
            L = {x[0]: x[1] for x in b["lists"]["C"]}
            base = [i for i in n.good if i != j] if how[:3] == "own" else [j] + [i for i in n.good if i != j][:2 * F - 1]
            poly = {0: 0 * L[j], **{i: L[i] for i in base}}
            for i in set(ALL) - set(base):
                y = np.where((np.arange(len(L[i])) < n.p.e) == (how[-1] == "W"), at(poly, i), L[i])      # only the point of W, or of Q, is rewritten
                b = swap(b, "C", i, y, n.P[i].tags(f.ctxof(i), "C", f.state(i), y).get(j) if i in n.C else None)
            return b
        f.to(32, {32: dict(deliver=bend)} if how[:3] in ("own", "tag") else {})
    for j in ALL:
        rej[j][a] = (f.ask(j) or {}).get("rejected")
    return further(n, sig, a, rej)
