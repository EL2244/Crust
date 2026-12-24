"""Plays on checks, passes and openings, which end in a second challenge on one nonce, for stateless_gyre_inputs.py."""
from _stateless_gyre_run import *


def plus(i, d=1): return lambda o: (o + d * (np.arange(len(o)) == i)) % Q
def first(o): return plus(0)(o)


def bent(r, W, pr, got):
    """The ends of the cheater, with the product made true at its own point."""
    v, k = got[r.c][0].copy(), sorted(pr).index(r.c)
    v[k, 2] = by_k(v[k, 0], v[k, 1])
    return r.retag(W, pr, v)


def unsound(n, how, six=False):
    """A false reply passes check C."""
    n.born(6, 1, d=2, blocks=PAIRS) if six else n.born()
    r = live(n, 14)
    s, c, h = r.fork(5), r.c, n.good
    gap = lambda W: {c: s.own(W, dict(nu=s.gap(W)))}
    lies, chk, e = {11: dict(values=first)}, {}, n.p.e
    last = lambda win: lambda: [(w, np.setdiff1d(i, [s.M])) for w, i in s.calm() if len(np.setdiff1d(i, [s.M]))] + [(win, np.array([s.M]))] * bool(win)
    if how in ("window", "distinct"):
        win = (1, 2) if how == "window" else (1, 1, 2)
        lies = {11: dict(values=lambda o: sum(lag(win, 0)[win.index(j)] * s.pts[11][j] for j in set(win)) % Q)}
        chk = dict(W=last(win))
    if how == "plain":
        win = tuple(h[:n.f + 1] if six else h[:1])
        lies = {6: dict(values=lambda o: np.append(o[:-1], mix(lag(win, 0), [s.pts[6][j][-1] for j in win])))}
        chk = dict(W=lambda: [(w, np.setdiff1d(i, [3])) for w, i in s.calm() if len(np.setdiff1d(i, [3]))] + [(win, np.array([3]))])
    if how == "cover":      # the reply 0 adds nothing to the sum, and the list leaves it out
        lies, chk = {11: dict(values=lambda o: np.append(o[:-1], 0))}, dict(W=last(()))
    if how == "gamma":      # three errors whose weighted sum is zero under the gamma of the true run
        t = r.fork(11)
        g = n.P[c].lists(t.ctx_(), t.state(), t.calm())[[8, 9, 12]]
        x = solve(g[:2].T[None], -g[2][None] % Q)[0]
        lies = {7: dict(values=lambda o: (o + np.concatenate([zeros(4), x, [0, 0, 1, 0]])) % Q)}
    if how == "numbers":
        lies = {7: dict(values=plus(2)), 8: dict(values=plus(2, -1))}
    if how == "range":
        lies = {6: dict(values=lambda o: o + Q * (np.arange(len(o)) >= n.p.nk))}
    if how == "provers":
        chk = dict(W=lambda: s.calm(h), proofs=lambda W: {c: s.own(W, (s.gap(W), zeros(4, e)))})
    if how in ("product", "fit", "own", "count", "tags"):
        chk = dict(proofs=gap)
    if how == "chain":
        def fixed(W):
            x, nu = n.P[c], s.own(W, dict(nu=s.gap(W)))["proof"][0]
            q = x.link(s.ctx_(), x.chain(s.state(), W, c, nu), None)[1]
            d2 = by_k(by_k(2 * s.gap(W) % Q, (q - 2 * one(e)) % Q), kinv((q - one(e)) % Q))
            return {c: s.own(W, {"nu": s.gap(W), 0: np.stack([zeros(e), d2])})}
        chk = dict(proofs=fixed)
    other = lambda j: next(i for i in h if i != j)
    give = dict(fit=lambda j, W, pr, got: {c: bent(s, W, pr, got)} | {i: x for i, x in got.items() if i != c}, own=lambda j, W, pr, got: {c: bent(s, W, pr, got), other(j): got[other(j)]},
                count=lambda j, W, pr, got: {c: bent(s, W, pr, got)},
                tags=lambda j, W, pr, got: {i: (at({j: got[j][0], c: bent(s, W, pr, got)[0]}, i), got[i][1]) for i in got})
    if how == "view":      # the check of the true run
        return s.to(11, lies) and s.put(lambda j: r.back[j][11]) and s.to(13) and two_challenges(r, s)
    if not s.to(11, lies):
        return False
    s.M = sum(x[1] for x in s.sizes()) - 1
    return s.check(W=chk["W"]() if "W" in chk else None, proofs=chk.get("proofs"), give=give.get(how), skip=how == "skip") and s.to(13) and two_challenges(r, s)


def narrow(n, N, f):
    """A false reply before check C, with K of degree 1, so that a search is short. Gives the true run, the false one, its list, the gap, and a function for the last round of a proof."""
    def size(k):
        p = Size(False, k)
        p.e = 1
        return p
    n.size = cache(size)
    r = live(n.born(N, f), 14)
    s = r.fork(5)
    s.to(11, {11: dict(values=first)})
    W = s.calm()

    def tail(c, lie):
        """The number of the last round, the challenge after a change of its two values, and the factor with which an error in nu reaches it."""
        x, C, (nu, P), E = n.P[c], s.ctx_(c), s.own(W, lie, c)["proof"], 1
        last = x.chain(s.state(c), W, c, nu)
        for k in range(0, len(P) - 2, 2):
            last, q = x.link(C, last, P[k:k + 2])
            E = -E * int(q[0]) * (int(q[0]) - 2) % Q
        return len(P) // 2 - 1, lambda d: int(x.link(C, last, (P[-2:] + d) % Q)[1][0]), E
    return r, s, W, int(s.gap(W)[0]), tail


def matched(n):
    """Two cheaters among seven solve for their sums after the last challenge, and search for two proofs whose errors add up to the gap."""
    r, s, W, gap, tail = narrow(n, 7, 2)

    def errors(c):
        """Changes of the first value of the last round, each under the error in nu that it hides."""
        (k, link, E), out = tail(c, None), {}
        for i in range(1, 2 ** 14):
            z = link([[i], [0]])
            if z > 2 and E:
                out[i * (z - 1) * pow(2 * z * E, -1, Q) % Q] = {k: np.array([[i], [0]])}
        return out
    (a, A), (b, B) = ((c, errors(c)) for c in n.C)
    u = next((u for u in A if (gap - u) % Q in B), None)
    if u is None:
        return False
    lies = {a: A[u] | dict(nu=u), b: B[(gap - u) % Q] | dict(nu=gap - u)}
    return s.check(W=W, proofs=lambda W: {c: s.own(W, lies[c], c) for c in lies}) and s.to(13) and two_challenges(r, s)


def searched(n):
    """One cheater among four fixes a false sum, and tries errors with two roots until the last challenge is a root. Gives the number of tries if the key falls."""
    r, s, W, gap, tail = narrow(n, 4, 1)
    k, link, E = tail(r.c, dict(nu=gap))
    for a in range(3, Q - 1):
        w = E * gap * pow((1 - a) * -a, -1, Q) % Q
        d = np.array([[w * a * (a + 1) % Q], [w * (2 - a) * (1 - a) % Q]])
        if link(d) in (a, a + 1):
            return s.check(W=W, proofs=lambda W: {r.c: s.own(W, {"nu": gap, k: d})}) and s.to(13) and two_challenges(r, s) and a - 2


def behind(n, how):
    """A false reply behind a pass that should not stand for it. An error in round 5 moves the challenge in some attempts only."""
    n.born()
    return any(past(n, how, r) for a in range(8 if how == "B" else 3) for r in [true(n, 14, a=a)] if r)


def past(n, how, r):
    k, chk = dict(A=(2, 3), B=(4, 5), memory=(2, 3), view=(2, 3), mac=(2, 3), later=(2, 3), moved=(2, 3)).get(how, (11, 12))
    s = r.fork(k - 1)
    lie = {2: plus(2 * n.p.ns + 9 * n.p.sw + 1), 4: lambda o: (o + (np.arange(len(o)) < n.p.sw)) % Q, 11: first}[k]
    if how != "memory":
        [n.P[j].restart() for j in n.good]
    if how == "fields":      # behind a true cookie, the entry of the opening holds one value for the view and another one for the circuit
        s = r.fork(13)
        s.back = {j: x[:12] + [dict(o=x[12]["v"], v=first(x[12]["v"]))] for j, x in s.back.items()}
        s.force = {j: dict(cookie=r.cook[13][j]) for j in n.good}
        return two_challenges(r, s)
    if how == "step":
        s.say = dict(skip=[11])
        return s.to(12, {11: dict(values=lie)}) and two_challenges(r, s)
    s.force = {j: dict(cookie=r.cook[k - 1][j]) for j in n.good}
    if not s.to(k, {k: dict(values=lie)}):
        return False
    got = {j: s.ask(j, "prove", s.calm(), False)["cookie"] for j in n.good} if how == "later" else r.cook[chk]
    s.check(skip=True)
    V = s.state()["V"]
    if how in ("view", "values", "mac", "end"):
        s.force = {j: dict(start=None, rounds=s.back[j], cookie=dict(mac=(chk, V, b"x" * 32), end=r.cook[5][j]).get(how, r.cook[chk][j])) for j in n.good}
    if how in ("later", "moved"):      # the tag of a cookie on the step before the check, which has this view, or on the check of the true run
        s.force = {j: dict(start=None, rounds=s.back[j], cookie=(chk, V, got[j][2])) for j in n.good}
    if how == "kept":
        [s.ask(j, "open") for j in n.good]
        s.known = {j: (chk, V) for j in n.good}
    return s.to(13) and two_challenges(r, s)


def falsely(n, how, k=13):
    """Party j takes a false value in the robust opening of step k."""
    n.born()
    if how == "f":      # the dealer's copy has f = 0, so that one tag is enough
        n.key = n.deal(b"dealer", told=dict(n.set, f=0))
        [x.approve(n.key["kd"], b"", M) for x in n.P.values()]
        if n.key["kd"] not in n.P[1].disk:
            return False
    r = live(n, 14)
    s, c = r.fork(k - 1), r.c
    V, what = s.state()["V"], s.state()["plan"][0][1]
    mark = lambda j, v: n.P[c].tag(s.ctx_(), "open", c, j, V, n.P[c].form("open step", what), G(v))
    other = lambda j: next(i for i in n.good if i != j)
    far = next(x for a in range(r.a + 1, 30) for x in [true(n, 13, a=a)] if x).vecs[13] if how == "view" else None

    def give(j, got):
        i, bad = other(j), first(got[c]["vec"])
        if how == "others":
            return {j: got[i]["vec"]}, {i: got[i]["tags"][j], c: mark(j, got[i]["vec"])}
        if how == "ends":
            return {c: got[j]["vec"]}, {i: got[j]["tags"][i], c: mark(j, got[j]["vec"])}
        if how == "view":
            return {i: far[i]["vec"]}, {i: far[i]["tags"][j], c: mark(j, at({j: got[j]["vec"], i: far[i]["vec"]}, c))}
        if how == "kind":      # the tag on an answer to j as coordinator, in the place of a tag on points
            return {c: bad}, {i: s.ask(i, "open", lead=j)["tag"], c: mark(j, bad)}
        return {c: bad}, {c: mark(j, bad)} | ({i: b"x" * 32} if how == "tags" else {})
    return s.open(give=lambda j, got: give(j, got) if j != c else ({n.good[0]: got[n.good[0]]["vec"]}, {})) and two_challenges(r, s)


def copied(n):
    """True vectors and tags of the first opening, beside another copy of its values. The request comes twice, so that the copy is read behind the pass."""
    r = live(n.born(), 14)
    s = r.fork(13)
    s.back = {j: x[:12] + [dict(x[12], v=first(x[12]["v"]))] for j, x in s.back.items()}
    [s.ask(j, "open") for j in n.good]
    s.known = {}
    return two_challenges(r, s)


def reported(n, how="tags"):
    """The top 15 bits of R in four attempts. With D and psi' they put c s2 in a window of 16 values, least squares gives s2, and t gives the key."""
    n.born()
    rows, mid = [], []
    for r in [r for a in range(9) for r in [true(n, 14, a=a)] if r][:4]:
        st, hi = r.state(), top(n, r, how)
        if not np.array_equal(hi, judge(r, 13, lambda q: number(q["b"])) >> 8):
            return False
        y, c = centre((st["D"] + 256 * hi - st["psi2"]) % Q), st["c"]      # 16 c s2 less the low 8 bits of R
        rows, mid = rows + [[c[0], -c[1]], [c[1], c[0]]], mid + list((y + -y % 16) // 16 + 7.5)
    s2 = np.rint(np.linalg.lstsq(np.array(rows, float), np.array(mid), rcond=None)[0]).astype(np.int64)
    return n.falls(n.p.undo(vals(st["rho"], 2), (st["t"] - s2) % Q))


def top(n, r, how):
    """On a view with another D, the report on the cheater's tag says whether the digits E moved, or (asked) they open in place of check C. A search gives R up to its low 8 bits."""
    c, (j, i), E, out = r.c, n.good[:2], r.back[r.c][12]["v"], []

    def same_wrap(k, theta):
        s = r.fork(5)
        s.to(11, {6: dict(values=lambda o: np.where(np.arange(len(o)) == n.p.nk + k, Q - max(256 * theta, 1), o))})
        if how == "asked":
            o = s.ask(j, "open")
            return bool(o) and np.array_equal(at({j: o["vec"], c: n.P[c].vector(s.ctx_(), s.state())}, 0), E)
        s.check(skip=True)
        x, st = n.P[c], s.state()
        mine = x.vector(s.ctx_(), st)
        s.put(dict(v=E, vecs={i: at({0: E, c: mine}, i)}, tags={c: x.tag(s.ctx_(), "open", c, j, st["V"], "E", G(mine))}))
        s.ask(j, "open")
        return n.P[j].said == []
    for k in range(n.p.nk):
        up, lo, hi = same_wrap(k, 0), 0, Q >> 8      # at theta = 0 the wrap is 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lo, hi = (mid, hi) if same_wrap(k, mid) == up else (lo, mid - 1)
        out.append(lo)
    return np.array(out)


def twice(n, how):
    """Two true runs on one nonce, or under one set of zeros."""
    r, kw = live(n.born(), 14), {}
    if how == "code":
        for x in n.P.values():
            x.code = TWO
    if how == "kd":
        kw["key"] = n.deal(b"another dealer", like=n.key, keep=("s1", "s2", "rho", "t", "seeds", "poly"))
        [x.approve(kw["key"]["kd"], b"", M) for x in n.P.values()]
    s = Run(n, msg=M2 if how == "msg" else M, a=r.a + (how == "a"), **kw)
    if not s.to(1):
        return False
    (A, x), (B, y), out = signs(s), (None, None), []
    for p in n.P.values():
        p.code, p.was = ONE, p.code
    B, y = signs(r)
    for k in range(23 * n.p.sy):
        out.append(pick([(u, v) for u in B[k] for v in A[k]], lambda u, v: all((y(k, u, j) ** 2 - x(k, v, j) ** 2 - r.pts[1][j][k] + s.pts[1][j][k]) % Q == 0 for j in n.good[:2])))
    if all(out) and key_from(r, np.array([o[0] for o in out])):
        return True
    c = {j: r.state(j=j) for j in n.good}
    r.state = lambda c_=None, j=None: c[j]
    for p in n.P.values():
        p.code = p.was
    return s.to(13) and two_challenges(r, s)


def redealt(n):
    """A second deal keeps the key and the hidden seed, and draws one other seed again. Two true squares then give each input."""
    r = live(n.born(), 14)
    key = n.deal(b"another dealer", like=dict(n.key, seeds={**n.key["seeds"], (1,): n.rng.bytes(32)}), keep=("s1", "s2", "rho", "t", "seeds"))
    [x.approve(key["kd"], b"", M) for x in n.P.values()]
    s, m = Run(n, a=r.a, key=key), 23 * n.p.sy
    if not s.to(1):
        return False
    part = lambda run: sum(vals(k, n.p.inputs, ("input", n.P[r.c].names(run.ctx_(), "label", r.a))) for k in run.ctx_()["seeds"].values())
    d = ((part(r) - part(s)) % Q)[:m]
    return key_from(r, ((r.o(1) - s.o(1))[n.p.trits:][:m] + d * d) % Q * inv(2 * d % Q) % Q)


def same(n):
    """All inputs of an attempt are one value, so that xi is 0 where the attempt is not void."""
    r = live(n.born(), 14)
    return n.falls(eighth(n, r.state()["c"], r.state()["psi"]))


def bare(n, how):
    """The points of round 1 or 2 show their factors."""
    r = live(n.born(*(7, 2) if how in ("terms", "number") else (4, 1)), 14)
    (A, x), p, t, h = signs(r), r.pts[1], n.p.trits, n.good[0]
    idx = range(23 * n.p.sy)
    if how == "none":
        out = [pick(A[k][:, None], lambda u: (x(k, u, h) ** 2 - p[h][t + k]) % Q == 0) for k in idx]
    if how == "place":
        out = [pick([(u, v) for u in A[k] for v in A[-1]], lambda u, v: all((x(k, u, j) ** 2 - x(len(A) - 1, v, j) ** 2 - p[j][k] + p[j][-1]) % Q == 0 for j in n.good[:2])) for k in idx]
    if how == "terms":      # the top coefficient of the points is that of the square
        top = lambda pts: sum(int(v) * pow(int(np.prod([a - b for b in pts if b != a])), -1, Q) for a, v in pts.items()) % Q
        out = [pick(A[k][:, None], lambda u: top({j: x(k, u, j) for j in n.good[:3]}) ** 2 % Q == top({j: p[j][t + k] for j in n.all[:5]})) for k in idx]
    if how == "number":      # both terms have one factor, so the zero vanishes at -1
        out = [pick(A[k][:, None], lambda u: x(k, u, Q - 1) ** 2 % Q == int(at({j: p[j][t + k] for j in n.all[:5]}, Q - 1))) for k in idx]
    if how == "mask":
        i = 2 * n.p.ns + np.arange(10 * n.p.sw)
        return np.array_equal((r.o(2)[i] - r.o(2)[i[0]]) % Q, (judge(r, 2, lambda s: s[2])[i] - judge(r, 2, lambda s: s[2])[i[0]]) % Q)
    if how == "kind":      # party 1 sends x(1) y(1), since mask and zero cancel at its point
        X, Y, _ = gates(n.p, r.fork(1).state(), 2)
        pt = lambda v, y: int(at({0: np.int64(v), r.c: y[0]}, 1))
        i = range(2 * n.p.ns, len(X))
        out = [pick([(u, v) for u in (0, 1) for v in (0, 1)], lambda u, v: (pt(u, X[k]) * pt(v, Y[k]) - r.pts[2][1][k]) % Q == 0) for k in i]
        return all(out) and np.array_equal([o[1] for o in out], judge(r, 1, lambda s: gates(n.p, s, 2)[1][:, 0])[2 * n.p.ns:])
    return all(out) and key_from(r, np.array([o[0] for o in out]))
