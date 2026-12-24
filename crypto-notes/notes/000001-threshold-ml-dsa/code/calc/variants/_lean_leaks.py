"""The moves in glaze_lean_inputs.py that aim at a secret, a false name or a stall, and the second coin on transfers."""
from _lean_plays import *


def each(run, *a): return [functools.partial(run, *a, h) for h in (1, 3)]


def stops(play):
    @functools.wraps(play)
    def run(*a):
        try:
            return play(*a)
        except Stop:
            return False
    return run


# Table A.
@stops
def rescaled(when, h, net):
    """A build whose row has another scale, or a store whose row was written over."""
    K = Group(net, "hash", other(h), m0=4 if when == "take" else None)
    for p in K.p.values() if when in ("load", "write") else ():
        if when == "load":
            p.m0 = 4
        else:
            p.disk = dict(p.disk, key=dict(p.disk["key"], row=numbers(make(*BUILD[2]))))
        p.corrupt and p.disk.update(tag=p.seal(p.disk["key"]))
        p.load()
    Pool(K, 12).make().sign()
    return net.low()


def late_check(h, net):
    """The verdict of a check at a second row, on 16 keys."""
    guess, truth = [], []
    for _ in range(16):
        K = Group(net, "hash", other(h))
        guess.append(K.p[h].start(S=net.all, B=1, row=BUILD[7]) is not None)
        truth.append(key_check(net.rest[h], make(*BUILD[7])) is not None)
    return guess == truth and 0 < sum(truth) < 16


@stops
def coarse(h, net):
    """A comb of four points. The hidden part of a score has the deviation 0.026 nat."""
    L = Pool(Group(net, "pairwise", other(h)), 40, dict(comb=4)).make()
    phase = lambda x: np.exp(8j * np.pi * np.asarray(x) / LN2)
    v = {k: x for b in range(L.B) for k, x in L.score(b).items()}
    guess = phase(list(v.values())) * phase(COMBS[4]).mean().conj() / abs(phase(COMBS[4]).mean())
    return (guess / phase([net.scores[L.pid, k, h] + net.rng.normal() * 0.026 * NAT for k in v])).real.mean() > 0.3


def solve(A, b):
    """A solution of A x = b modulo P, if the columns are independent."""
    M = np.concatenate([A, b[:, None]], 1) % P
    for c in range(A.shape[1]):
        r = next((r for r in range(c, len(M)) if M[r, c]), None)
        if r is None:
            return None
        M[[c, r]] = M[[r, c]]
        M[c] = M[c] * inv(M[c, c]) % P
        M = (M - np.where(np.arange(len(M)) == c, 0, M[:, c])[:, None] * M[c] % P) % P
    return M[:A.shape[1], -1]


def same(x, y): return x is not None and bool((np.asarray(x) % P == np.asarray(y) % P).all())


@stops
def ties(form, how, h, net):
    """The values t of 18 pools that are dropped after the toss."""
    K, rows, c = Group(net, form, (2,), 1 if form == "own" else 4), [], 2
    for _ in range(18):
        L = Pool(K, 1).open().toss()
        rows.append((L.mine(c).Y, L.sent[3]["key"]["t"] - (net.raw[L.pid][3].spare if how == "engine" else 0)))
    (Y, t), rows = rows[0] if how == "same" else (0, 0), rows[1:]
    return same(solve(np.concatenate([x - Y for x, _ in rows]), np.concatenate([x - t for _, x in rows])), lin(HAT, K.p[3].key["kappa"]))


def seen(L, b, h):
    """The messages of h on a false list, with the matrix of each, as its corrupt verifiers form it."""
    k, out = L.draw(b, h)
    got = []
    for j, y in out.items():
        s, p = L.p[j], L.mine(j)
        said = s.statement(p, p.blocks[b], h, j * (p.row.form == "pairwise"), k, L.o[h][k], y["share"], p.ts.get(h, 0), y["tree"][b] if p.row.hash else 0)
        got.append(NS(j=j, d=y["d1"][:p.row.nd], z=y["z"], G=s.read(p.row, s.prefix(said, y["d0"]), y["d1"][:p.row.nd])))
    return k, got


def leans(form, logs, h, net):
    """Over 150 calls, the transpose of G times z points along the direction."""
    L, cos = Pool(Group(net, form, other(h)), 150).make(), []
    for b in range(L.B):
        try:
            k, (y, *_) = seen(L, b, h)
        except Stop:
            continue
        dropped = net.logs.get((L.pid, k, h, y.j), []) if logs else []
        guess = y.G.T @ (y.z + (np.mean([cent(d - y.d) for d in dropped], 0) if dropped else 0))
        a = cent(L.mine(h).w[k, :DIM])
        cos.append(guess @ a / np.linalg.norm(guess) / np.linalg.norm(a) * sqrt(DIM))
    return np.mean(cos) > 0.3


def sums(form, h, net):
    """Two tests on one mask or on one set of places give exact sums of the direction."""
    L = Pool(Group(net, form, other(h)), 12).make()
    for b in range(L.B):
        k, (x, y) = seen(L, b, h)
        a, m = cent(L.mine(h).w[k, :DIM]), L.row.m
        if form == "pairwise" and net.trials[L.pid, k, h, x.j] != net.trials[L.pid, k, h, y.j] or (x.G == y.G).all():
            continue
        guess = x.z - y.z - (cent(x.d - y.d)[:m] if form == "shared" else 0)
        if any((guess == (e * x.G - f * y.G) @ a).all() for e in (1, -1) for f in (1, -1)):
            return True
    return False


# Table B.
def twins(h, net):
    L = Pool(Group(net, "hash", other(h)), 4).open()
    first, second = [x for key, x in net.opened[L.pid].items() if key[0] == 5][:2]
    signs = np.array([[1 if u >> i & 1 else -1 for u in range(8)] for i in range(3)])
    F = forms(COMBS[64], signs)
    table = {int(x): u for u, x in enumerate((F[4] - F[6]) % P)}
    guess = [table.get(int(x)) for x in (first - second) % P]
    return None not in guess and bool((signs[:, guess] == net.signs[L.pid][:3]).all())


def masks(form, how, h, net):
    """From openings and links to the honest scores, or to their differences."""
    L = Pool(Group(net, form, other(h)), 4).make()
    v = np.array([x for b in range(L.B) for x in L.score(b).values()]).reshape(-1, 4)
    true, lam, seen_ = np.array([net.scores[L.pid, k, h] for k in range(v.size)]).reshape(-1, 4), L.mine(L.bad[0]).lam, net.opened[L.pid]["E"]
    if how == "mask":
        return same(v - v[:, :1] - seen_ + seen_[:, :1], true - true[:, :1])
    if how == "mu":
        return same(v - np.array([solve(lam.T + np.eye(4, dtype=I8), x + y) for x, y in zip(L.links, seen_)]), true)
    return same(v - v[:1] - np.array([solve(lam.T, x - L.links[0]) for x in L.links]), true - true[:1])


def bare(form, h, net):
    """Two honest signers. The engine shows the shares of the second one, and pads must hide them."""
    L = Pool(Group(net, form, (2,)), 2).make()
    s, p, out = L.p[2], L.mine(2), []
    known = below(p.coin.size, s.key["pairs"][3], ("pads", L.pid)).reshape(p.coin.shape) * s.forms("all pads")
    for b in range(L.B):
        out += [same(L.o[3][k] - net.raw[L.pid][3].x[k // 4, k % 4] + known[k // 4, k % 4], net.scores[L.pid, k, 3]) for k in L.score(b) if k % 4]
    return all(out)


def stall(form, order, h, net):
    """An honest pool of three blocks of six attempts, with a call in each block of the order. With no call, two signers are honest."""
    try:
        L = Pool(Group(net, form, other(h) if order else (2,)), 3).make()
        [L.draw(b, h) for b in order]
    except Stop:
        return True


def split(h, net):
    """A cheater shows two roots, so that two honest signers hold two toss seeds."""
    def two(L, reply): reply[1]["entries"] = L.entries | {2: (net.rng.bytes(32),) + L.entries[2][1:]}
    try:
        Pool(Group(net, "hash", (2,)), 1, list2=two).make()
    except Stop:
        pass
    return bool(net.named & net.good)


def reread(form, h, net):
    """Scores of two blocks, at equal places."""
    L = Pool(Group(net, form, other(h)), 2).make()
    a, b = L.score(0) and dict(L.o[h]), L.score(1) and dict(L.o[h])
    return all(same(a[k] - b[k + 6], net.scores[L.pid, k, h] - net.scores[L.pid, k + 6, h]) for k in a)


@stops
def zero_sum(form, h, net):
    """A false link whose errors sum to zero."""
    def lie(L, reply): [x.update(links=(x["links"] + np.array([7, -7, 0, 0])) % P) for x in reply.values()]
    return Pool(Group(net, form, other(h)), 3, links=lie).make().mine(h).at == "ready"


def lucky_sum(form, h, net):
    """Columns are drawn below 64, so that one equation on them holds once in about 100 attempts. The cheater lies on a link only where it holds."""
    K, c, net.columns = Group(net, form, other(h)), other(h)[0], 64

    def leaves(w, p):
        w[np.arange(p.count), -LINK - 4 + np.arange(p.count) % 4] += GAIN
        w[:, -LINK] -= GAIN * net.rng.integers(90, 165, p.count)
        return w % P
    K.p[c].lie = dict(leaves=leaves, shares=lambda x, p: K.p[c].link(p, p.coin[:, :4 + LINK]))
    for _ in range(6):
        L = Pool(K, 60).open().toss()
        p = L.mine(c)
        gap = (K.p[c].link(p, p.w) - p.share[np.arange(p.count) // 4]) % P
        hit = {k // 4: k for k in np.flatnonzero(gap.sum(1) % P == 0)}
        lie = np.zeros_like(p.share)
        lie[list(hit)] = gap[list(hit.values())]
        L.hooks["links"] = lambda L, reply: [x.update(links=(x["links"] + lie) % P) for x in reply.values()]
        try:
            if hunt(L.check(), true, plain_test, 3, only=lambda k: k in hit.values()):
                return True
        except Stop:
            pass


@stops
def lists(how, bad, net):
    """Four signers under V1 to V3. Each gets a list that is false at the member that it does not verify, or one is false at a member that it does verify."""
    L = Pool(Group(net, "hash", bad, 4, 4), 9).make()
    miss = {j: next(i for i in L.S if i != j and i not in L.before(j)) for j in L.S}
    for b in range(L.B):
        L.score(b)
        [L.set(c, k, *L.fair(c, k, False)) for c in L.bad for k in L.v]
        p = L.mine(L.good[0])      # its content, toss and row are public
        for k in L.v:
            total = sum(x[k] for x in L.o.values())
            if inside(L.row, total) if how == "name" else not inside(L.row, total) and net.outside(p, p.blocks[b].content, k, L.v[k]):
                move = lambda j: {miss[j]: L.row.level + 5 - total} if how == "split" else {miss[j]: -1, L.before(j)[0]: 1}
                said = lambda j, late: {i: (L.o[i][k] + (move(j).get(i, 0) if late or how == "split" else 0)) % P for i in L.S}
                L.pr = L.turn("prove", lambda j: dict(b=b, k=k, scores=said(j, 0)))
                share = {i: next(iter(L.pr[i].values()))["share"] for i in L.S}
                [L.p[j].answer(pid=L.pid, b=b, msgs={i: L.pr[i][j] for i in L.before(j)}, pairs={i: (x, share[i]) for i, x in said(j, 1).items()}) for j in L.good]
                return net.off() or bool(net.named & net.good)


def unlisted(bad, net):
    """Under V1 to V3 the list holds the true share of a cheater, and its reply the share that fits a false leaf."""
    K, c = Group(net, "hash", bad, 4, 4), bad[0]

    def leaves(w, p):
        w[np.arange(p.count), -LINK - 4 + np.arange(p.count) % 4] += GAIN
        return w % P
    K.p[c].lie = dict(leaves=leaves, shares=lambda x, p: K.p[c].link(p, p.coin[:, :4 + LINK]))
    listed = lambda L, k: dict(pairs={i: (L.o[i][k], L.mine(c).share[k // 4] if i == c else next(iter(L.pr[i].values()))["share"]) for i in L.S})
    return hunt(Pool(K, 60).make(), true, plain_test, 3, reply=listed)


@stops
def new_block(bad, net):
    """Under V1 to V3 a cheater commits a block after the toss. Its leaf keeps its bytes, and the share of E moves."""
    L, c = Pool(Group(net, "hash", bad, 4, 4), 30).make(), bad[0]
    s, p, row = L.p[c], L.mine(c), L.row
    for b in range(L.B):
        L.score(b)
        [L.set(i, k, *L.fair(i, k, False)) for i in L.bad for k in L.v]
        for k in L.v:
            total = sum(y[k] for y in L.o.values())
            if not inside(row, total) and net.outside(p, p.blocks[b].content, k, L.v[k]):
                gain, shift, tree = (row.level + 5 - total) % P, np.zeros_like(p.w[k]), list(p.tree)
                shift[-LINK - 4 + k % 4], shift[-LINK:] = gain, -gain * p.lam[k % 4] % P
                p.w[k], p.u[b][row.n0:row.n1] = (p.w[k] + shift) % P, (p.u[b][row.n0:row.n1] + shift) % P
                p.tree[b] = net.commit(s, (p.pid, c, b), p.u[b])
                p.blocks[b].o[k] = L.o[c][k] = (L.o[c][k] + gain) % P
                L.prove(k)
                L.pr[c] = {j: dict(y, tree=tree, digest=p.tree[b]) for j, y in L.pr[c].items()}
                L.answer()
                return net.off()


class Trials(Party):
    """The signed test at its true sizes, on calls whose bytes are cut to 16 bits."""
    m, s, sigma = 44, 256, 14 * 256 * 4101

    def draw(s, call, name, n): return np.rint(rng(call, name if s.net.built("stream names call") else 0, n).standard_normal(s.m) * s.sigma)

    @step("name")
    def prove(s, name):
        r, call = s.net.rng, int(s.net.rng.integers(2 ** 16))
        a = r.standard_normal(257)
        s.net.true[name] = a = np.rint(4096 * a / np.linalg.norm(a))
        for n in range(2 ** 12):
            y, G = s.draw(call, name, n), np.rint(r.standard_normal((s.m, 257)) * s.s)
            v = G @ a
            z = y + r.choice([-1, 1]) * v
            if r.random() < np.exp(v @ v / 2 / s.sigma ** 2) / np.cosh(z @ v / s.sigma ** 2) / 2 and z @ z <= 1.1025 * s.m * s.sigma ** 2 and abs(z).max() <= 4 * s.sigma:
                return dict(count=n, G=G.astype(I8), z=z.astype(I8))


def guessed(h, net):
    """750 guesses of the bytes, each tested against the first trials of 1,500 calls where the stream lets it."""
    s = Trials(net, h)
    first = {name: x for name in range(1500) for x in [s.prove(name=name)] if x["count"] == 0}
    names, Z = list(first), np.array([x["z"] for x in first.values()], float)
    for t, call in enumerate(net.rng.permutation(2 ** 16)[:750]):
        y = s.draw(int(call), names[t % len(names)], 0)
        far = ((Z - y) ** 2).sum(1)
        if far.min() < 3 * s.m * (s.s * 4101) ** 2:
            name = names[int(far.argmin())]
            return bool((abs(first[name]["z"] - y) == abs(first[name]["G"] @ net.true[name])).all())


def spare_keys(d, p): return d + [digits(p.row, p.kappa + np.eye(32, dtype=I8)[t]) for t in (1, 2)]


def omit(L):
    L.hooks["links"] = lambda L, reply: [x["keys"].pop(L.bad[0], None) for x in reply.values()]


def other_place(L):
    def move(L, reply):
        p = L.mine(L.bad[0])
        if not L.p[L.bad[0]].forms("key place"):      # the second of its key blocks, with the value t that fits it
            p.t = (p.nu + lin(p.Y, lin(HAT, p.kappa + np.eye(32, dtype=I8)[1]))) % P
        [x["keys"].update({L.bad[0]: dict(x["keys"][L.bad[0]], place=p.B + p.count + 1, t=p.t)}) for x in reply.values() if L.bad[0] in x["keys"]]
    L.hooks["links"] = move


def by(L): L.mine(L.bad[0]).by = L.p[L.bad[0]]


# The second coin from two alias tables, on an ideal engine.
def alias(mass):
    """Thresholds in units of 2^-41 of a cell, and the aliases."""
    n = len(mass)
    w = [round(x * n * 2 ** 41) for x in mass / mass.sum()]
    w[0] += n * 2 ** 41 - sum(w)
    cut, to, low, high = [2 ** 41] * n, list(range(n)), [i for i in range(n) if w[i] < 2 ** 41], [i for i in range(n) if w[i] >= 2 ** 41]
    while low and high:
        a, b = low.pop(), high.pop()
        cut[a], to[a] = w[a], b
        w[b] -= 2 ** 41 - w[a]
        (low if w[b] < 2 ** 41 else high).append(b)
    return np.array(cut), np.array(to)


RHO = 2 ** (-1 / 128)
TABLES = (alias(RHO ** np.arange(8)), alias(RHO ** (8 * np.arange(16))))


class Coin(Party):
    @step("count", "tables?")
    def run(s, count, tables=None):
        """It gives K' to the judge, and sends the wires that open."""
        r, use = s.net.rng, TABLES if s.keeps("tables") or tables is None else tables
        cells, numbers_ = [r.integers(0, 8, count), r.integers(0, 16, count)], r.integers(0, 2 ** 41, (2, count))
        cells[0] = cells[0] if s.keeps("own cells") else cells[1] % 8
        digit = [np.where(x < cut[c], c, to[c]) for (cut, to), c, x in zip(use, cells, numbers_)]
        s.net.second = digit[0] + 8 * digit[1] + 128 * np.minimum(r.geometric(0.5, count) - 1, 7)
        return dict(cells=None if s.keeps("cells closed") else cells)


def second(how, h, net):
    """From v' to r, on those of 6,000 pairings that pass. Under the tables the best guess is right about once in 90 times."""
    flat = tuple((np.zeros(n, I8), np.zeros(n, I8)) for n in (8, 16))
    out, r = Coin(net, h).run(count=6000, **dict(tables=flat) if how == "named" else {}), net.rng.integers(0, 128, 6000)
    v = net.second - r
    low = out["cells"][0] + 8 * out["cells"][1] if out["cells"] is not None else 0
    ok = (0 <= v) & (v <= 768)
    return ((low - v) % 128 == r)[ok].mean() > 0.035
