"""The moves of cheaters in glaze_lean_inputs.py that aim at a release off the test."""
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

from _lean_run import *

GAIN = int(1.5 * NAT)
def other(h): return tuple(j for j in (1, 2, 3) if j != h)
def small(L, n): return np.rint(L.net.rng.standard_normal(n) * L.row.sigma / 2).astype(I8)


def long(net):
    """Residues that meet the norm modulo P and are not short."""
    def make(w, p):
        for x in w:
            while True:
                a = net.rng.integers(0, P, DIM)
                t = (R * R - 300 - int((a[1:] * a[1:] % P).sum())) % P
                if pow(t, (P - 1) // 2, P) == 1:
                    x[:DIM], x[0] = a, root(t)
                    break
        return w
    return make


def root(t):
    """A square root modulo P, by the method of Cipolla."""
    a = next(a for a in range(1, 99) if pow((a * a - t) % P, (P - 1) // 2, P) == P - 1)
    w, out, base, e = (a * a - t) % P, (1, 0), (a, 1), (P + 1) // 2
    mul = lambda x, y: ((x[0] * y[0] + x[1] * y[1] % P * w) % P, (x[0] * y[1] + x[1] * y[0]) % P)
    while e:
        out, base, e = mul(out, base) if e & 1 else out, mul(base, base), e >> 1
    return out[0]


def over(net, d):
    """Vectors of fractions with the denominator d, whose squared length is an integer."""
    def make(w, p):
        for x in w:
            while True:
                a = net.rng.standard_normal(DIM)
                a = np.rint(a / np.linalg.norm(a) * 128 * d).astype(I8)
                if (a * a).sum() % (d * d) == 0:
                    x[:DIM] = a * inv(d) % P
                    break
        return w
    return make


def scores(L, c, k):
    """All scores that the relation admits on the leaf of c, by the radius."""
    s, p = L.p[c], L.mine(c)
    shell = (int(p.w[k, DIM] + (0 if p.row.hash else 2 * p.w[k, DIM + 1])) + turn(p.toss, c, k)[2]) % 4
    first = s.witness(p, p.blocks[L.b], k, int(LOW[shell]), 0)
    if first:
        step = s.witness(p, p.blocks[L.b], k, int(LOW[shell]) + 1, 0)[1] - first[1]
        return [(r, first[1] + step * (r - LOW[shell])) for r in range(LOW[shell], HIGH[shell] + 1)]
    return []


def true(L, c, k, fits):
    r = next((r for r, x in scores(L, c, k) if fits(x)), None)
    return r and L.p[c].witness(L.mine(c), L.mine(c).blocks[L.b], k, int(r), 0)


def false(L, c, k, fits):
    late, x = L.fair(c, k, False)
    return (late, x + GAIN) if fits(x + GAIN) else None


def hunt(L, option, solve, calls=2, reply=lambda L, k: {}, only=lambda k: True):
    """Looks for attempts that the test forbids and that an option of the first cheater puts in the window, and calls them. None if calls are left."""
    n, c = L.net, L.bad[0]
    s, p = L.p[c], L.mine(c)
    for b in range(L.B):
        L.score(b)
        x, q = p.blocks[b], L.row.link
        for k in filter(only, L.v):
            if not n.outside(p, x.content, k, L.v[k]):
                continue
            [L.set(i, k, *L.fair(i, k)) for i in L.bad[1:]]
            v = sum(L.o[i][k] for i in L.S if i != c) + L.said(c, k)
            got = option(L, c, k, lambda y: inside(L.row, v + y))
            if not got:
                continue
            L.set(c, k, *got[:2])
            try:
                L.prove(k, [i for i in L.S if i != c])
                L.pr[c], share = {}, s.link(p, p.w[k])
                for j in L.good:
                    u, _, said, d0 = s.opening(p, x, k, j, x.o[k], share)
                    J = NS(L=L, s=s, p=p, x=x, k=k, j=j, row=p.row, u=u[p.row.n1:p.row.n1 + p.row.nd], prefix=s.prefix(said, d0), a=p.w[k, :DIM], late=got[0], share=share, said=said, more=got[2:])
                    L.pr[c][j] = solve(J)
                L.hooks["answer"] = lambda L, r: [y.update(reply(L, k)) for y in r.values()]
                L.answer()
            except Stop:
                pass
            calls -= 1
            if n.off() or not calls:
                return n.off()
            break


def send(J, ye, G, z, change=None, **more):
    msg, g = J.s.message(J.p, J.x, J.k, J.j, J.x.o[J.k], J.share, J.late, ye % P, G, z, J.s.off(), {k: v for k, v in more.items() if k == "place" and not J.s.forms(k)})
    msg |= more
    change and change(msg, g)
    if not J.row.hash:
        del msg["tag"]
        msg["tag"] = J.s.tag(J.p, J.s.name, J.j, "prove", msg, J.said + (J.j,))
    return msg


def ends(J, y, e=1): return np.append(y, e)[:J.row.nd] % P
def plain_test(J, **more): return send(J, *J.s.test(J.p, J.k, J.j, J.s.fresh(), J.prefix, J.u), **more)


def solved(how):
    """The cheater picks a short z and solves for y."""
    def solve(J):
        z, d = small(J.L, J.row.m), J.L.net.rng.integers(0, P, J.row.nd)
        d = J.p.plan[J.k] if how == "ahead" else d
        z = J.p.aim[J.k] if how == "ahead" else z
        G = J.s.read(J.row, J.prefix, d)
        ye = ends(J, z - lin(G, J.a))
        if how == "late":
            name = (J.L.net.deal(J.s.name, [J.j], J.row.nd, ye - d), 0, J.row.nd)
            J.L.net.held(J.s.name, J.j, J.p.mine[J.j][1 + J.L.b])[1][J.row.n1 - J.row.n0:][:J.row.nd] = J.L.net.held(J.s.name, J.j, name)[1]
            J.L.net.held(J.s.name, J.j, J.p.mine[J.j][1 + J.L.b])[0][J.row.n1 - J.row.n0:][:J.row.nd] = (ye - d) % P
            return send(J, ye, G, z, late=name)
        return send(J, ye, G, z, **dict(d=d) if how == "twice" else {})
    return solve


def ground(budget, wrap=False):
    """The cheater tries values of d until z passes."""
    def solve(J):
        top, a = bound(J.row), J.a
        for _ in range(budget):
            ye = ends(J, small(J.L, J.row.m) // 4)
            G = J.s.read(J.row, J.prefix, (ye - J.u) % P)
            z = cent(ye[:J.row.m] + (G @ (a >> 16) % P << 16) + G @ (a & 65535))
            if (int((z.astype(object) ** 2).sum()) % 2 ** 40 <= top) if wrap else (abs(z).max() < 2 ** 16 and z @ z <= top):
                break
        return send(J, ye, G, z)
    return solve


def odd_z(how):
    def solve(J):
        y = small(J.L, J.row.m)
        ye = ends(J, y, how != "sign")
        G = J.s.read(J.row, J.prefix, (ye - J.u) % P, 0 if how == "none" else None)
        z = cent(ye[:len(G)] + lin(G, J.a)) if len(G) else y[:0]
        if how == "twice":
            msg = send(J, ye, G, z)
            return send(J, ye, G, z, lambda m, g: m.update(z=y, zr=z))
        if how == "rows":
            return send(J, ye, G, y, rows=0)
        return send(J, ye, G, y if how == "sign" else z)
    return solve


def nearest(A, t):
    """A short integer vector x with A x = t modulo P, by lattice reduction."""
    (c, m), W = A.shape, 2 ** 20
    rows = [[int(i == j) for j in range(m)] + [W * int(y) for y in A[:, i]] + [0] for i in range(m)]
    rows += [[0] * m + [W * P * (i == j) for j in range(c)] + [0] for i in range(c)] + [[0] * m + [-W * int(y) for y in t] + [1024]]
    out = DomainMatrix(rows, (m + c + 1, m + c + 1), ZZ).lll().to_Matrix().tolist()
    return next((np.array(x[:m], I8) * (1 if x[-1] > 0 else -1) for x in out if abs(x[-1]) == 1024 and not any(x[m:-1])), np.zeros(m, I8))


def fitted(J):
    """A false score, and a value of z that cancels it under the later coins as they stand for the first z."""
    s, row = J.s, J.row
    ye = ends(J, np.zeros(row.m, I8))
    G = s.read(row, J.prefix, (ye - J.u) % P)
    z = G @ cent(J.a)
    msg = send(J, ye, G, z)
    pub = s.public(J.p, J.x, s.name, J.k) | dict(G=G, o=J.x.o[J.k], share=J.share, t=getattr(J.p, "t", 0))
    w = np.concatenate([J.p.u[J.L.b][:row.n0] if row.hash else J.p.kd, J.p.w[J.k], ye, J.late])
    f = plainly(row, pub | dict(z=z), w)
    at, hashed = np.flatnonzero(plainly(row, pub | dict(z=z + 1), w) != f), z if s.forms("coins read z") else 0
    u = s.places(J.p, J.L.b, J.j)[0]
    coins = J.L.net.weights(H(J.said, msg["d0"], msg["d1"], hashed), len(f)) if row.hash else s.coins(J.said + (J.j,), ((J.p.kd - u[:row.n0]) % P, msg["d0"], msg["d1"]), z, len(f)).T
    return send(J, ye, G, z + nearest(coins[:, at], lin(coins, f)))


def more(what):
    """One more coefficient, or one more packed mask, which cancels the top coefficient."""
    def solve(J):
        def change(msg, g):
            if what == "U":
                msg["U"] = np.concatenate([msg["U"], g[DEG:]])
                return
            n, (u, m) = J.L.net, J.L.net.held(J.s.name, J.j, msg["masks"])
            msg["masks"] = name = (n.deal(J.s.name, [J.j], NM + 2, np.append(u, -g[DEG])), 0, NM + 2)
            n.held(J.s.name, J.j, name)[1][:NM] = m
            msg["U"][DEG - 1] = (msg["U"][DEG - 1] + pack(n.held(J.s.name, J.j, name)[1])[-1]) % P
        return plain_test(J, change=change)
    return solve


def play(form, option, solve, lie=lambda net: {}, B=60, both=False, pools=1, start=None, block=6, **how):
    def run(net, h):
        K = Group(net, form, other(h), 1 if form == "own" else 4, block=block)
        for c in other(h)[:1 + both]:
            K.p[c].lie = lie(net)
        for _ in range(pools):
            try:
                L = Pool(K, B).open()
                start and start(L)
                out = hunt(L.toss().check(), option, solve, **how)
                if out is not None:
                    return out
            except Stop:
                pass
        return False
    return [functools.partial(run, h=h) for h in (1, 3)]


def lengthy(form, solve, **how): return play(form, true, solve, lambda net: dict(leaves=long(net)), **dict(B=30 if form == "hash" else 150, pools=3) | how)


def ahead(form):
    """The cheater fixes the mask of y for the first attempt of each block before the toss."""
    def fit(s, p, b, j, u, at):
        row, k, n = p.row, b * p.row.K, s.net
        vars(p).setdefault("plan", {}), vars(p).setdefault("aim", {})
        p.plan[k], p.aim[k] = n.rng.integers(0, P, row.nd), np.rint(n.rng.standard_normal(row.m) * row.sigma / 2).astype(I8)
        G = s.read(row, s.prefix((p.pid, 0, 0, k, s.name, j), (p.w[k] - u[at:at + row.n1 - row.n0]) % P), p.plan[k])
        u[at + row.n1 - row.n0:][:row.nd] = (np.append(p.aim[k] - lin(G, p.w[k, :DIM]), 1)[:row.nd] - p.plan[k]) % P
        return u

    def start(L):
        s, p, j = L.p[L.bad[0]], L.mine(L.bad[0]), L.good[0]
        for b in range(p.B):
            if p.row.hash:
                L.net.blocks[p.tree[b]].vals = p.u[b] = fit(s, p, b, 0, p.u[b], p.row.n0)
            else:
                fit(s, p, b, j, L.net.held(s.name, j, p.mine[j][1 + b])[0], 0)
    return lengthy(form, solved("ahead"), start=start, block=2, B=150 if form == "hash" else 600, only=lambda k: k % 2 == 0)


FIFTH = np.array([6001 * inv(5) % P] + [0] * 31)      # its norm passes for each challenge of weight 25
def whole(d, p): return [np.append(FIFTH[:1], np.zeros(len(d[0]) - 1 if d[0] is not None else p.row.kw.shape[1] - 1, I8))]
def in_blocks(net): return dict(khat=lambda x, p: lin(HAT, FIFTH))
def in_key(net): return dict(kappa=lambda x, p: FIFTH, digits=whole)
def tie(J): return (J.p.nu + lin(J.p.Y, J.p.khat)) % P


def with_t(J):
    J.p.t, keep_ = tie(J), J.p.t
    u, _, J.said, d0 = J.s.opening(J.p, J.x, J.k, J.j, J.x.o[J.k], J.share)
    J.prefix = J.s.prefix(J.said, d0)
    msg = plain_test(J, t=J.p.t)
    J.p.t = keep_
    return msg


def with_held(J): return plain_test(J, held=np.append(np.zeros(32, I8), (J.p.t - tie(J)) % P))


def fit_t(t, p):
    """A value of t that cancels false digits in two of the three combinations, as they stand for the first t."""
    s, digest = p.by, p.tree[p.B + p.count]
    f = key_relation(p.row, p.kw[0], p.Y, t)
    w = s.net.weights(s.binding(p, s.name, digest, t), len(f))
    (a, b), (c, d) = w[:2, -2:].tolist()
    x, y = lin(w, f)[:2].tolist()
    det = inv(a * d - b * c)
    p.t = (t + np.array([(d * x - b * y) * det % P, (a * y - c * x) * det % P])) % P
    return p.t


def shifted(w, p):
    w[:, -LINK - 4] += GAIN
    w[:, -LINK - 3] -= GAIN
    return w % P


def elsewhere(L, c, k, fits):
    late, x = L.fair(c, k, False)
    E = L.mine(c).w[k, -LINK - 4:-LINK]
    return next(((late, x + int(E[t] - E[k % 4]), t) for t in range(4) if fits(x + int(E[t] - E[k % 4]))), None)


def next_quartet(net):
    def leaves(w, p):
        w[:, -LINK - 4:] = p.coin[(np.arange(p.count) // 4 + 1) % p.G, :4 + LINK]
        return w
    return dict(leaves=leaves, shares=lambda x, p: np.roll(x, 1, 0))


def ahead_by_one(L, k, share):
    """The next quartet, and with it the share that the honest party sent for this quartet at the toss."""
    g = (k // 4 + 1) % L.mine(L.bad[0]).G
    return dict(g=g) | (dict(mine=L.sent[L.good[0]]["share"][g]) if share else {})


def raised(net):
    """Leaves with higher shares of the coins, beside true shares of the links."""
    def leaves(w, p):
        w[:, -LINK - 4:-LINK] += GAIN
        return w % P
    return dict(leaves=leaves, shares=lambda x, p: p.by.link(p, p.coin[:, :4 + LINK]))


def closing(L, k): return dict(mine=(L.links[k // 4] - sum(L.pr[c][L.good[0]]["share"] for c in L.bad)) % P)


def top(L, c, k, fits):
    """The highest score with the slack at the end of the range in use."""
    s, p, g = L.p[c], L.mine(c), L.row.range["sl"]
    best = max(scores(L, c, k), key=lambda y: y[1])
    got = s.witness(p, p.blocks[L.b], k, int(best[0]), int(abs(g.w).sum()))
    return got if fits(got[1]) else None


def free_cut(L, c, k, fits):
    s, p = L.p[c], L.mine(c)
    r = scores(L, c, k)[0][0]
    got = s.witness(p, p.blocks[L.b], k, int(r), 0, -250000)
    return got if fits(got[1]) else None
