"""The world, the dealer and the coordinator of glaze_vole_inputs.py."""
from itertools import combinations

from _glaze_vole_pool import *

Links = World


class World(Links):
    """Ideal coins and check of a pool, and what the answers release."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.views, n.scores, n.answers, n.true, n.approved, n.good, n.dealt = {}, {}, [], {}, set(), set(), {}

    def signed(n, w): return np.where(w > P // 2, w - P, w) * (np.arange(len(w)) < EX) + w * (np.arange(len(w)) >= EX)

    def coins(n, K, S, B):
        pid, r = n.rng.bytes(16), n.rng
        top = np.minimum(r.geometric(0.5, B * KB) - 1, 3)
        e, mu = np.where(top == 3, LEVEL + WIDE // 2 + P // 2, 1500 * top) + 375 * r.integers(0, 4, B * KB), r.integers(0, P, (B * KB, LINK))
        whole = np.concatenate([e[:, None], mu], 1)
        parts = r.integers(0, P, (len(S), B * KB, 1 + LINK))
        parts[0] = (parts[0] + whole - parts.sum(0)) % P
        for j, x in zip(S, parts):
            K.p[j].coins[pid] = NS(S=S, E=x[:, 0], mu=x[:, 1:])
        n.true[pid] = whole
        return pid

    def verdict(n, p):
        views, t = n.views.get(p.pid, {}), n.true[p.pid]
        same = all(j in views and views[j][0] == p.toss and (views[j][1] == p.links).all() for j in p.S if j in n.good)
        return same and bool(((t[:, 1:] + t[:, :1] * p.lam - p.links) % P == 0).all())

    def spans(n, form):
        """True if the view fixes this form."""
        known = n.close()
        hide, pivots = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars), {}
        for x in n.forms + [form]:
            r = {k: v for k, v in x.c.items() if k in hide}
            while r and max(r) in pivots:
                t, q = r[max(r)], pivots[max(r)]
                r = {k: v for k in r.keys() | q.keys() for v in [(r.get(k, 0) - t * q.get(k, 0)) % P] if v}
            if r and x is not form:
                t = pow(r[max(r)], -1, P)
                pivots[max(r)] = {k: v * t % P for k, v in r.items()}
        return not r

    def released(n):
        """The groups of honest answers, one for each honest member of a pool and block, whose sum shows."""
        out, by = [], {}
        for a in n.answers:
            by.setdefault((a.p.pid, a.k // KB), {}).setdefault(a.i, []).append(a)
        for g in by.values():
            S = next(iter(g.values()))[0].p.S
            out += [x for x in product(*g.values()) if set(g) == set(S) & n.good and n.spans(sum(a.z for a in x))]
        return out

    def off(n, g):
        """True if no scores of the cheaters within their reach put this attempt in the window."""
        a, room = g[0], REACH * (len(g[0].p.S) - len(g))
        v = n.true[a.p.pid][a.k, 0] + sum(n.scores[x.p.pid, x.k, x.i] for x in g)
        return len({x.k for x in g}) > 1 or not LEVEL - room <= v < LEVEL + WIDE + room

    def won(n):
        rel = n.released()
        return ["key"] * (n.fixes() > 0) + ["off"] * any(map(n.off, rel)) + ["unapproved"] * any((a.i, a.msg) not in n.approved for g in rel for a in g) + ["two"] * any(len({a.c for a in g}) > 1 for g in rel) + ["untested"] * any(a.p.entry["kappa"] != n.dealt[a.pk, a.i, a.p.S] for g in rel for a in g)


class Group:
    """A dealt key, its holders and their stores. real: stores come from Table B, and otherwise from the ideal functionality."""

    def __init__(K, net, row=(3, 3), bad=(1, 2), form="pairwise", real=True):
        K.net, K.row, K.form, K.real, K.count = net, KEYROWS[row], form, real, 0
        N, T, r = K.row["N"], K.row["T"], net.rng
        K.all = tuple(range(1, N + 1))
        K.p, net.good = {j: Blocks(net, j, j in bad) for j in K.all}, set(K.all) - set(bad)
        hidden = next(U for U in combinations(K.all, T - 1) if set(bad) <= set(U))
        piece = {U: net.secret(1)[0] if U == hidden else Lin(int(r.integers(P))) for U in combinations(K.all, T - 1)}
        pairs, K.pk = {U: r.bytes(32) for U in combinations(K.all, 2)}, r.bytes(32)
        net.tell(*(x for U, x in pairs.items() if set(U) & set(bad)))
        for j, p in K.p.items():
            sets = [S for n in range(T, N + 1) for S in combinations(K.all, n) if j in S]
            entry = lambda S: dict(share=sum(x * pow(len(set(S) - set(U)), -1, P) for U, x in piece.items() if j not in U), kappa=(int(r.integers(1, 4)), int(r.integers(-1, 2))))
            p.keep(dict(pk=K.pk, row=K.row, form=form, pairs={i: pairs[min(i, j), max(i, j)] for i in K.all if i != j}, entries={S: entry(S) for S in sets}))
            net.dealt.update({(K.pk, j, S): x["kappa"] for S, x in p.key["entries"].items()})
        K.wire = Wire(net, parties=K.p)
        for a, b in combinations(K.all, 2):
            K.link(a, b)

    def link(K, a, b):
        if K.real:
            return K.wire.setup(a, b)
        sid = K.net.rng.bytes(16)
        for x, y in ((a, b), (b, a)):
            K.p[x].end(y, "ends older")
            K.p[x].chains[y] = chain(sid)

    def store(K, i, j):
        if K.real:
            return K.wire.start(i, j)
        K.count += 1
        K.p[i].chains[j].mine[K.count], K.p[j].chains[i].theirs[K.count] = own_store(), their_store(K.net.rng.integers(0, P, 2))
        return K.count

    def batch(K, i, j, store=None, u=None, kind="batch", number=None, ended=True):
        """One batch. On ideal stores a cheater may name its values."""
        store = store or next(reversed(K.p[i].chains[j].mine), None) or K.store(i, j)
        if K.real:
            return K.wire.batch(i, j, store)
        K.count += 1
        u, m, theirs = K.net.rng.integers(0, P, N1 - 1) if u is None else u % P, K.net.rng.integers(0, P, (N1 - 1, 2)), K.p[j].chains[i].theirs[store]
        a, b = own_step(kind, u, m), their_step(kind, (m + scal(u, theirs.delta)) % P)
        a.ended = b.ended = ended
        K.p[i].chains[j].mine[store].steps[number or K.count], theirs.steps[number or K.count] = a, b
        return number or K.count

    def share(K, i, to, u=None, name=None):
        if K.real:
            return K.wire.shared(i, {j: next(reversed(K.p[i].chains[j].mine)) for j in to})
        name, x = name or K.net.rng.bytes(16), shared_batch(K.net.rng.integers(0, P, N1 - 1) if u is None else u % P)
        for j in to:
            c, store = K.p[j].chains[i], next(reversed(K.p[i].chains[j].mine), None) or K.store(i, j)
            n = K.batch(i, j, store, x.u, "shared")
            x.toward[j], c.names[name] = NS(sid=c.sid, store=store, number=n, m=K.p[i].chains[j].mine[store].steps.pop(n).m, sent=True, opened=True), (n, store)
        x.closed, K.p[i].shared[name] = True, x
        return name

    def fill(K, S=None):
        for i in S or K.all:
            to = [j for j in S or K.all if j != i]
            [K.batch(i, j) for j in to]
            K.form == "shared" and K.share(i, to)
        return K

    def ask(K, who, name, each):
        out = {j: K.net.show(getattr(K.p[j], name)(**each(j))) for j in who}
        if any(x is None for x in out.values()):
            raise Stop(name)
        return out


class Pool:
    """One pool. hooks[step](L, reply) may change the replies, which are dicts for each receiver, before they leave."""

    def __init__(L, K, S=None, B=4, task=(), **hooks):
        L.K, L.net, L.S, L.B, L.task, L.hooks, L.p, L.seen = K, K.net, S or K.all[:K.row["N"] if K.row["ring"] else K.row["T"]], B, dict(task), hooks, K.p, {}
        L.bad, L.good = [j for j in L.S if L.p[j].corrupt], [j for j in L.S if not L.p[j].corrupt]

    def mine(L, c): return L.p[c].pools[L.pid]

    def turn(L, name, reply, who=None):
        reply = {j: dict(reply(j), pid=L.pid) for j in who or L.S}
        name in L.hooks and L.hooks[name](L, reply)
        L.seen[name] = reply
        return L.K.ask(reply, name, lambda j: reply[j])

    def open(L):
        L.pid = L.net.coins(L.K, L.S, L.B)
        L.first = L.turn("list1", lambda j: dict(S=L.S, B=L.B) | L.task)
        return L

    def rest(L, last=True):
        out = L.turn("list2", lambda j: dict(pairs={i: x["pair"] for i, x in L.first.items()}, msgs={i: x["to"][j] for i, x in L.first.items() if j in x["to"]}))
        L.shares = L.turn("tossed", lambda j: dict(secrets=out))
        out = L.turn("links", lambda j: dict(links=sum(L.shares.values()) % P))
        L.turn("checked", lambda j: dict(secrets=out), None if last else L.bad)
        return L

    def make(L): return L.open().rest()

    def approve(L, msg):
        for j in L.S:
            L.p[j].approved.add((L.S, msg))
            L.net.approved.add((j, msg))

    def commit(L, b):
        out = L.turn("commit", lambda j: dict(b=b))
        L.b, L.cms, L.cells = b, {j: x[0] for j, x in out.items()}, {j: x[1] for j, x in out.items()}
        L.bind({k: sum(x[k] for x in L.cells.values()) % 1024 for k in out[L.S[0]][1]})

    def bind(L, sums, names=None):
        L.sums = sums
        L.root, L.levels = tree([H("sum", L.pid, L.b, k, x) for k, x in zip(names or sums, sums.values())])

    def opened(L, x, k, seeds=None): return (x - sum(pad(L.pid, j, L.b, y, k) for j, y in (seeds or L.seeds).items())) % 1024

    def reveal(L, msg):
        L.msg, L.mu = msg, H("mu", L.K.pk, msg)
        L.seeds = L.turn("reveal", lambda j: dict(b=L.b, msg=msg, cms=L.cms, root=L.root))
        L.picks = {k: steer(L.mu, L.opened(x, k)) for k, x in L.sums.items()}

    def score(L):
        L.o = L.turn("score", lambda j: dict(b=L.b, picks=L.picks))
        L.v = {k: sum(x[k] for x in L.o.values()) % P for k, y in L.picks.items() if y is not None}
        return L.v

    def scored(L, b, msg=b"m"):
        L.commit(b), L.reveal(msg)
        return L.score()

    def prove(L, k, who=None):
        L.k = k
        L.pr = L.turn("prove", lambda j: dict(b=L.b, k=k, total=L.sums[k], way=path(L.levels, k % KB), seeds=L.seeds, scores={i: x[k] for i, x in L.o.items() if i != j}), who)
        return L.pr

    def answer(L, who=None):
        ring = dict(pairs={i: (L.o[i][L.k], L.shares[i][L.k]) for i in L.S}) if L.K.row["ring"] and len(L.S) > L.K.row["T"] else {}
        return L.turn("respond", lambda j: dict(b=L.b, msgs={i: x[j] for i, x in L.pr.items() if j in x}) | ring, who)

    def call(L, k):
        L.prove(k)
        return L.answer()

    def sign(L, msg=b"m"):
        """The honest course: the first attempt in the window, block after block. Gives the count of releases."""
        L.approve(msg)
        for b in range(L.B):
            k = next((k for k, v in L.scored(b, msg).items() if inside(LEVEL, v)), None)
            k is None or L.call(k)
        return len(L.net.released())
