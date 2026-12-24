"""The ideal parts, the dealer and the coordinator of glaze_lean_inputs.py."""
from itertools import combinations

from _lean_party import *


class Stop(Exception):
    """A party refused, and the coordinator has no next message."""


def walsh(comb):
    """The coefficients of the table in the six signs. Bit i of the index is (1 + s_i) / 2."""
    c = comb % P
    for i in range(6):
        c = c.reshape(-1, 2, 2 ** i)
        c = np.stack([c[:, 0] + c[:, 1], c[:, 1] - c[:, 0]], 1).ravel() % P * inv(2) % P
    return c


def forms(comb, s):
    """The eight forms in the signs 0 to 2, by the subset of the signs 3 to 5."""
    mono = np.stack([functools.reduce(lambda x, i: x * s[i] if u >> i & 1 else x, range(3), np.ones_like(s[0])) for u in range(8)])
    return lin(walsh(comb).reshape(8, 8), mono)


class World(Net):
    """The engine, stores of correlations and the commitment of the argument as ideal parts, and what the answers release."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.handed, n.true, n.raw, n.opened, n.scores, n.answers, n.named, n.trials, n.logs = {}, {}, {}, {}, {}, [], set(), {}, {}
        n.blocks, n.proved, n.batch, n.delta, n.open, n.snap, n.parts, n.signs, n.columns = {}, {}, {}, {}, {}, {}, {}, {}, P

    def built(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    # The engine runs the program of the honest builds, shows each opening, and shows all shares but those of one honest party.
    def coins(n, K, S, runs):
        jobs = {j: K.p[j].runs[x] for j, x in runs.items()}
        job, r, pid = next(x for j, x in jobs.items() if j in n.good), n.rng, n.rng.bytes(16)
        row, q = job.row, job.row.link
        G = -(-job.B * row.K // q)
        s, twins, seen = r.choice([-1, 1], (6, G * q)), {}, {}

        def by(sign, y, twin):
            twin = twin if n.built("twin once") else 0
            seen[sign, len(seen)] = (y - twins.setdefault((sign, twin), r.integers(0, P, G * q))) % P
            return s[sign] * y % P
        F = forms(COMBS[job.comb], s)
        v = [(F[A] + by(5 - b, F[A | 4 >> b], j)) % P for b in (0, 1) for j in (0, 1) for A in [b | j * (2 << b)]]
        v = [(v[0] + by(4, v[1], 2)) % P, (v[2] + by(5, v[3], 2)) % P]
        table, top = (v[0] + by(3, v[1], 0)) % P, np.minimum(r.geometric(0.5, G * q) - 1, CHAIN)
        assert (table == COMBS[job.comb][((s + 1) // 2 * 2 ** np.arange(6)[:, None]).sum(0)]).all()
        E = ((np.where(top == CHAIN, row.far, LN2 * top) + table) % P).reshape(G, q)
        mu, mask, key = r.integers(0, P, (G, LINK)), r.integers(0, P, (G, q)), r.integers(0, P, (G, 1))
        mu = mu if n.built("mu once") else np.repeat(mu[:1], G, 0)
        mask = mask if n.built("mask once") else np.repeat(mask[:, :1], q, 1)
        mask = mask if n.built("mu unread") else mu[:, :q]
        seen["E"] = (E - mask) % P
        whole = np.concatenate([E, mu, key, key * E % P, key * mu % P], 1)
        parts, first = {j: r.integers(0, P, whole.shape) for j in S}, min(set(S) & n.good)
        parts[first] = (parts[first] + whole - sum(parts.values())) % P
        n.true[pid], n.opened[pid], n.signs[pid], n.raw[pid] = E.ravel(), seen, s, {}
        for j in S:
            n.handed[pid, j] = x = NS(run=runs[j], x=parts[j], link=q, comb=job.comb, spare=r.integers(0, P, TIE))
            j == first or n.raw[pid].update({j: x})
        n.parts[pid] = {j: K.p[j] for j in S}
        return pid

    def tied(n, p, links): return all((links[j] == x.link(p, x.pools[p.pid].coin[:, :1 + LINK])).all() for j, x in n.parts[p.pid].items())

    # The argument: an ideal commitment under hashed combinations.
    def commit(n, party, name, vals):
        digest = n.rng.bytes(32)
        n.blocks[digest] = NS(name=name, vals=vals % P, honest=not party.corrupt)
        return digest

    def prove(n, party, digest, binding):
        proof = n.rng.bytes(32)
        party.corrupt or n.proved.update({(digest, proof): binding})
        return proof

    def weights(n, binding, count): return below(COMBOS * count, "combinations", binding).reshape(COMBOS, count)

    def holds(n, name, digest, binding, proof, f):
        x = n.blocks.get(digest)
        if not x or x.name != name:
            return False
        v = f(x.vals)
        return (not x.honest or n.proved.get((digest, proof)) == binding) and not lin(n.weights(binding, len(v)), v).any()

    # Stores. A corrupt prover may set the values of a batch until a verifier reads its keys.
    def deal(n, i, to, size, u=None):
        for j in to:
            n.delta.setdefault((i, j), n.rng.integers(0, P, 2))
        n.batch[len(n.batch)] = NS(i=i, u=n.rng.integers(0, P, size) if u is None else u % P, m={j: n.rng.integers(0, P, (size, 2)) for j in to})
        return len(n.batch) - 1

    def positions(n, i, j, sizes, shared=None):
        if shared and (i, shared) in n.open:
            return n.open[i, shared]
        bid, ends = n.deal(i, [x for x in n.all if x != i] if shared else [j], sum(sizes)), np.cumsum([0] + sizes)
        n.open[i, shared] = out = [(bid, int(a), x) for a, x in zip(ends, sizes)]
        return out

    def held(n, i, j, name): return n.batch[name[0]].u[name[1]:name[1] + name[2]], n.batch[name[0]].m[j][name[1]:name[1] + name[2]]

    def keys(n, i, j, name):
        if name[0] not in n.batch or n.batch[name[0]].i != i or j not in n.batch[name[0]].m:
            raise Refused("base")
        u, m = n.held(i, j, name)
        return (m + scal(u, np.broadcast_to(n.delta[i, j], m.shape))) % P

    # The judge.
    def reach(n, p, content, k, c):
        """The least and the largest score of cheater c on what it bound before the toss. Values that the proof refuses get the reach of four deviations."""
        row, x, (O, _, shift) = n.row, n.snap[p.pid, c], turn(p.toss, c, k)
        w, kappa = x.w[k], cent(lin(row.kw, x.kd) + row.koff)
        j, a, kc = int(w[DIM]) if row.hash else int(w[DIM] + 2 * w[DIM + 1]), short(row, w[:DIM]), negacyclic(pick(content, k)) @ full(kappa)
        ok = (abs(cent(x.kd)) <= 1).all() and a and (a[0] ** 2).sum() <= (a[1] * R) ** 2 and 0 <= j < 4 and (row.hash or (w[DIM:DIM + 2] <= 1).all()) and kc @ kc <= row.b ** 2
        if not (ok and (not row.hash or (x.khat[k // row.K] == lin(HAT, kappa)).all())):
            room = int(4 * row.B * NAT / 1000) + row.slack
            return -row.half - room, -row.half + room
        t = -row.m0 * float(np.append(kc, isqrt(row.b ** 2 - int(kc @ kc))) @ (O @ a[0])) / a[1] / row.D
        ends, room = (LOW[(j + shift) % 4] * t, HIGH[(j + shift) % 4] * t), row.slack + 2 * row.m0 * HIGH[-1]
        return int(-row.half + min(ends) - room), int(-row.half + max(ends) + room)

    def outside(n, p, content, k, v):
        """True if no scores within the cheaters' reach put the honest total v in the window."""
        ends = [n.reach(p, content, k, c) for c in p.S if c not in n.good]
        lo, hi = sum(x[0] for x in ends), sum(x[1] for x in ends)
        return (v - n.row.level + hi) % P >= WIDE + hi - lo

    def released(n):
        by = {}
        for a in n.answers:
            by.setdefault((a.p.pid, a.k, a.label), []).append(a)
        return [g for g in by.values() if {a.i for a in g} == set(g[0].p.S) & n.good]

    def off(n): return any(n.outside(g[0].p, g[0].x.content, g[0].k, int(n.true[g[0].p.pid][g[0].k]) + sum(n.scores[a.p.pid, a.k, a.i] for a in g)) for g in n.released())

    def low(n):
        """True if a release read a value of kappa that lies under its rest at some root."""
        return any((values(full(cent(a.p.kappa))).real / a.p.scale < values(full(n.rest[a.i])).real).any() for g in n.released() for a in g)


class Group:
    """A dealt key and its holders."""

    def __init__(K, net, form="hash", bad=(1, 2), link=4, N=3, block=6, m0=None):
        K.net, K.name, r = net, (form, link, 64, 300, 2000, block, N > 3), net.rng
        K.row = net.row = make(*K.name)
        net.all, net.T, net.rest = tuple(range(1, N + 1)), 3, {}
        K.p, net.good = {j: Signer(net, j, j in bad) for j in net.all}, set(net.all) - set(bad)
        K.pairs, K.pk = {U: r.bytes(32) for U in combinations(net.all, 2)}, r.bytes(32)
        for j, p in K.p.items():
            p.m0 = m0
            net.rest[j] = rest = np.concatenate([[r.uniform(0.74, 0.86) * 0.06], r.standard_normal(31) * 4e-4])
            p.take(pk=K.pk, row=numbers(K.row), rest=rest, kappa=key_check(rest, K.row), pairs={i: K.pairs[min(i, j), max(i, j)] for i in net.all if i != j})

    def ask(K, name, reply):
        out = {j: getattr(K.p[j], name)(**x) for j, x in reply.items()}
        if any(x is None for x in out.values()):
            raise Stop(name)
        return out


class Pool:
    """One pool. hooks[step](L, reply) may change the replies, which are dicts for each receiver, before they leave."""

    def __init__(L, K, B=4, task=(), **hooks):
        L.K, L.net, L.S, L.B, L.task, L.hooks, L.p = K, K.net, K.net.all, B, dict(task), hooks, K.p
        L.bad, L.good = [j for j in L.S if L.p[j].corrupt], [j for j in L.S if not L.p[j].corrupt]

    def mine(L, c): return L.p[c].pools[L.pid]

    def turn(L, name, reply, who=None):
        reply = {j: dict(reply(j), pid=L.pid) for j in who or L.S}
        name in L.hooks and L.hooks[name](L, reply)
        return L.K.ask(name, reply)

    def open(L):
        runs = L.K.ask("start", {j: dict(S=L.S, B=L.B) | L.task for j in L.S})
        L.pid = L.net.coins(L.K, L.S, runs)
        L.first = L.turn("list1", lambda j: dict(run=runs[j]))
        L.row = L.mine(L.bad[0]).row if L.bad else L.K.row
        return L

    def toss(L):
        for c in L.bad:
            p = L.mine(c)
            L.net.snap[L.pid, c] = NS(w=p.w.copy(), kd=p.kw[0][TIE:] if p.row.hash else p.kd, khat=[u[:32] for u in p.u] if p.row.hash else None)
        L.entries = {i: x["entry"] for i, x in L.first.items()}
        L.secrets = L.turn("list2", lambda j: dict(entries=L.entries, msgs={i: x["to"][j] for i, x in L.first.items() if j in x["to"]}))
        L.sent = L.turn("tossed", lambda j: dict(secrets=L.secrets))
        return L

    def before(L, j): return sorted(L.S[(L.S.index(j) - t) % len(L.S)] for t in range(1, L.net.T)) if L.row.ring else [i for i in L.S if i != j]

    def check(L):
        own = L.row.form == "own"
        L.links = {i: x["share"] for i, x in L.sent.items()} if own else sum(x["share"] for x in L.sent.values()) % P
        out = L.turn("links", lambda j: dict(links=L.links, keys={i: L.sent[i]["key"] for i in L.before(j) if "key" in L.sent[i]}))
        if not own:
            out = L.turn("check1", lambda j: dict(secrets=out))
            out = L.turn("check2", lambda j: dict(cms=out))
            L.turn("check3", lambda j: dict(opens=out))
        return L

    def make(L): return L.open().toss().check()

    def score(L, b, msg=b"m"):
        """Honest scores, and the honest totals, which the cheaters form with their own shares."""
        [L.p[j].approved.add((L.S, msg)) for j in L.S]
        L.b, L.o = b, L.turn("score", lambda j: dict(b=b, msg=msg))
        q, ks = L.row.link, range(b * L.row.K, (b + 1) * L.row.K)
        L.v = {k: (sum(L.o[j][k] for j in L.good) + sum(int(L.mine(c).coin[k // q, k % q]) for c in L.bad)) % P for k in ks}
        return L.v

    def said(L, c, k): return int(L.mine(c).w[k, -LINK - L.row.link + k % L.row.link])

    def fair(L, c, k, top=True):
        """A cheater's highest true score, or its highest with a slack of zero."""
        s, p = L.p[c], L.mine(c)
        x, row = p.blocks[L.b], p.row
        shell = (int(p.w[k, DIM] + (0 if row.hash else 2 * p.w[k, DIM + 1])) + turn(p.toss, c, k)[2]) % 4
        got = [y for r in (LOW[shell], HIGH[shell]) for y in [s.witness(p, x, k, int(r), (L.K.row.slack - 1) * top)] if y]
        return max(got, key=lambda y: y[1]) if got else None

    def set(L, c, k, late, score):
        x = L.mine(c).blocks[L.b]
        x.late[k], x.o[k] = late, (L.said(c, k) + score) % P
        L.o[c][k] = x.o[k]

    def prove(L, k, who=None):
        L.k = k
        L.pr = L.turn("prove", lambda j: dict(b=L.b, k=k, scores={i: L.o[i][k] for i in L.S}), who)
        return L.pr

    def answer(L, who=None):
        ring = dict(pairs={i: (L.o[i][L.k], next(iter(L.pr[i].values()))["share"]) for i in L.S}) if L.row.ring else {}
        return L.turn("answer", lambda j: dict(b=L.b, msgs={i: L.pr[i][j] for i in L.before(j)}) | ring, who or L.good)

    def sign(L):
        """The honest course: the first attempt in the window, block after block. It gives the count of releases."""
        for b in range(L.B):
            L.score(b)
            [L.set(c, k, *L.fair(c, k, False)) for c in L.bad for k in L.v]
            k = next((k for k in L.v if inside(L.row, sum(x[k] for x in L.o.values()))), None)
            if k is not None:
                L.prove(k), L.answer()
        return len(L.net.released())

    def draw(L, b, j):
        """A call on a false list, which draws the messages of the honest party j on the first attempt of block b."""
        L.score(b)
        k = b * L.row.K
        for c in L.bad:
            L.o[c][k] = (L.row.level - L.o[j][k]) % P if c == L.bad[0] else 0
        return k, L.prove(k, [j])[j]
