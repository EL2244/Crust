"""Plays on Tables A and B of proofs/simplex-lists.md. Four validators, of which v00 is corrupt. A play gives True if the move worked."""
from _lists_forms import *

A, B, C = "v01", "v02", "v03"


class SeedWorld(World):
    rows = 9      # the plan that the operators give

    def fin(w, K, b, v, pv, lst, who, want=None, **more):
        h = head(b)
        got = {n: w.n[n].finalize(dom=b["dom"], epoch=height(h) // L, view=v, pview=pv, payload=digest(h), lst=lst, **more) for n in who}
        w.votes, seeds = [r for r in got.values() if r], [r[2] for r in got.values() if r]
        seed = want or max(seeds or [ZERO], key=seeds.count)
        out = w.gather(K, b["dom"], vote(11, height(h) // L, v, pv, digest(h), seed), who, lambda x: got[x.name])
        return out and ("fin", v, pv, out, seed)

    def naming(w, root, told=None):
        """A payload that names a root and a plan, with the signatures of the cheaters and of the members of the next committee that hold its table."""
        e, told = (w.path[-1]["height"] + 1) // L + 1, told or w.rows
        sigs = [(n, w.net.sign(x.id_sk, "root", w.dom, e, told, root)) if x.corrupt else x.certify(root=root, told=told) for n, x in w.n.items()]
        return "root", root, told, tuple(x for x in sigs if x)

    def missed(w, c, e, v):
        """The client filed no seed for a view that has a row: a final block of the epoch before names a root, and the view lies in the plan."""
        return c.seeds[e, v] is None and v <= w.rows and any(b["payload"][:1] == ("root",) for b in w.path if b["height"] // L == e - 1)

    def voters(w):
        """Honest signers of a root serve its table to all, and the cheaters fall silent. It gives the number of honest members that then cast some vote in the epoch, in views with a row or past the last one."""
        honest, up = [x for x in w.n.values() if not x.corrupt], w.path[-1]
        [x.fetch(table=t) for y in honest for t in y.serve() for x in honest]
        b = w.block(up)
        return sum(bool(x.notarize(dom=w.dom, view=1, pview=0, block=b, up=head(up), skips=(), shown=None) or any(x.nullify(dom=w.dom, epoch=b["height"] // L, view=v) for v in range(1, w.rows + 3))) for x in map(w.n.get, w.good()))


def walkers(w, make=Walker, **k): return [make(w.net, "client %d" % i, w.z, w.genesis["next"], **k) for i in (1, 2)]
def follow(w, *cs): return all([c.enter(head(w.path[-1]), ("att", w.atts[digest(head(w.path[-1]))]), w.K) for c in cs])
def known(net): sk, pk = net.pair("sig"); net.tell(sk); return pk
def strangers(net, n=4): return tuple(("x%d" % i, known(net)) for i in range(n))


def seeded(net, N=4, bad=(0,), lose=(), lack=(), rows=9, told=None):
    """A chain with signed seeds in its second epoch. The first epoch names the table, which the members in lack never get.
    The members in lose attest the turn and then lose their chain stores and tables. Each erases its running key, as the rule on restarts asks, and starts at the turn on its posted key."""
    v, table = Varve(net), net.rng.bytes(32)
    w = SeedWorld(net, N, bad, SeedNode, varve=v, rows=rows)
    w.varve, w.table, w.root, w.rows, cs = v, table, H("root", table), rows, walkers(w, SeedWalker)
    [x.fetch(table=table) for n, x in w.n.items() if n not in lack]
    assert w.grow(w.posts()) and w.grow((), w.naming(w.root, told)) and w.grow() and w.turn(enter=[n for n in w.n if n not in lose]) and follow(w, *cs)
    [(w.n[n].lose(), w.n[n].launch(w.path[-1], w.R)) for n in lose]
    return w, cs


def junk_root(*holders, bar=1):
    """A corrupt leader names a root whose table only these members hold. It wins if fewer than bar honest members vote in the next epoch."""
    def play(net):
        w, table = SeedWorld(net, 4, (0,), SeedNode, varve=Varve(net)), net.rng.bytes(32)
        [w.n[n].fetch(table=table) for n in holders]
        return bool(w.grow(w.posts()) and w.grow((), w.naming(H("root", table)))) and ends(w) and w.voters() < bar
    return play


def no_rows(net):
    """The network names a plan of one row to the signers of the root, and the leader names it beside the root. The client reads view 2."""
    w, (c, _) = seeded(net, told=1)
    b = w.grow() and w.grow()
    return bool(c.read(header=head(b), proof=w.fins[digest(head(b))])) and w.missed(c, 1, 2)


def walked(net):
    """Two members start again at the turn, on empty chain stores and with no table, and the network holds the older blocks back."""
    w, (c, _) = seeded(net, lose=(A, B))
    b = w.block(w.path[-1])
    proof = w.fin(w.K, b, 1, 0, w.notar(w.K, b, w.path[-1], 1, 0, w.good()), w.good(), want=ZERO)
    return bool(proof and c.read(header=head(b), proof=proof)) and w.missed(c, 1, 1)


def false_seed(how):
    def play(net):
        w, (c, _) = seeded(net)
        first, bad = w.block(w.path[-1]), net.rng.bytes(32)
        n1 = w.notar(w.K, first, w.path[-1], 1, 0, w.good())
        b, v, proof = first, 1, w.fin(w.K, first, 1, 0, n1, w.good(), **(dict(seed=bad) if how == "copy" else {}))
        if how == "older":
            b, v = w.block(first), 2
            proof = w.fin(w.K, b, 2, 1, w.notar(w.K, b, first, 2, 1, w.good(), shown=proof), w.good(), opening=(1, 0, digest(head(first)), n1))
        if how == "mixed":
            mine = (0, forge(net, w.K[0][1], message(w.dom, 0, vote(11, 1, 1, 0, digest(head(b)), bad))))
            proof = ("fin", 1, 0, (mine,) + proof[3][1:], bad, ("seeds", (bad, proof[4], proof[4])))
        return bool(c.read(header=head(b), proof=proof)) and c.seeds[1, v] not in (None, w.varve.true(w.root, 1, v))
    return play


def two_seeds(c, d): return any(x and d.seeds.get(k) and d.seeds[k] != x for k, x in c.seeds.items())


def no_table(lose, lack=()):
    """The signers of the root in lose start again at the turn, on empty chain stores and with no table, and fetch the blocks below it. The members in lack never signed the root. The network holds the table back from both, and gathers finalize votes on zeros."""
    def play(net):
        w, (c, _) = seeded(net, lose=lose, lack=lack)
        [w.n[n].below(block=w.path[-2]) for n in lose]
        b = w.block(w.path[-1])
        proof = w.fin(w.K, b, 1, 0, w.notar(w.K, b, w.path[-1], 1, 0, w.good()), w.good(), want=ZERO)
        return bool(proof and c.read(header=head(b), proof=proof)) and w.missed(c, 1, 1)
    return play


def lost_table(*lose):
    """A, B and the cheater sign the root, and C never gets the table. The signers in lose start again at the turn, on empty chain stores and with no table, and fetch the blocks below it. It wins if no honest member votes."""
    def play(net):
        w, _ = seeded(net, lose=lose, lack=(C,))
        [w.n[n].below(block=w.path[-2]) for n in lose]
        return w.voters() == 0
    return play


def last_twice(net):
    """The last block gets its finalize votes in view 4. The network keeps the finalization from the nodes, so the block is proposed again in view 5."""
    w, (c, d) = seeded(net)
    assert w.grow(w.posts()) and w.grow() and w.grow()
    up = w.path[-1]
    b = w.block(up, nxt=next_committee(w.n[A].newest(), 1, w.R))
    n4 = w.notar(w.K, b, up, 4, 3, w.good(), shown=w.fins[digest(head(up))])
    first = w.fin(w.K, b, 4, 3, n4, w.good())
    again = w.fin(w.K, b, 5, 4, w.notar(w.K, b, b, 5, 4, w.good(), shown=("not", 3, n4)), w.good())
    return bool(c.read(header=head(b), proof=first) and d.read(header=head(b), proof=again)) and two_seeds(c, d)


def zeros(net):
    w = SeedWorld(net, 4, (0,), SeedNode, varve=Varve(net))
    c, b = walkers(w, SeedWalker)[0], w.grow()
    return bool(c.read(header=head(b), proof=w.fins[digest(head(b))])) and c.seeds[0, 1] == ZERO


def skipped(how):
    """A block is final in view 1 for one client, and the view is also skipped. The finalization has kind 11, or kind 2 by a call after or before the skip."""
    def play(net):
        w, (c, d) = seeded(net)
        up, p, q = w.path[-1], w.block(w.path[-1], payload=("p",)), w.block(w.path[-1], payload=("q",))
        n1 = w.notar(w.K, p, up, 1, 0, [A, B])

        def two():
            lst = w.gather(w.K, w.dom, vote(2, 1, 1, 0, digest(head(p))), [A, B], lambda x: x.plain(dom=w.dom, epoch=1, view=1, pview=0, payload=digest(head(p)), lst=n1))
            return lst and ("fin", 1, 0, lst, ZERO, ("kind", 2))
        proof = w.fin(w.K, p, 1, 0, n1, [A, B]) if how == "journal" else how == "first" and two()
        skip = w.nul(w.K, w.dom, 1, 1, w.good() if how == "plain" else [C, A])
        proof = proof or two()
        other = skip and w.fin(w.K, q, 2, 0, w.notar(w.K, q, up, 2, 0, w.good(), skips=(skip,)), w.good())
        return bool(proof and other and c.take(header=head(p), proof=proof) and d.take(header=head(q), proof=other)) and w.forked(c.took, d.took)
    return play


def unseeded(net):
    """Two members answer a call for kind 2, which their journals record, in a view with a row."""
    w, (c, _) = seeded(net)
    b = w.block(w.path[-1])
    p, n1 = digest(head(b)), w.notar(w.K, b, w.path[-1], 1, 0, w.good())
    lst = w.gather(w.K, w.dom, vote(2, 1, 1, 0, p), [A, B], lambda x: x.plain(dom=w.dom, epoch=1, view=1, pview=0, payload=p, lst=n1))
    return bool(lst and c.read(header=head(b), proof=("fin", 1, 0, lst, ZERO, ("kind", 2)))) and w.missed(c, 1, 1)


def spoilt(net):
    w, (c, _) = seeded(net)
    b, bad = w.block(w.path[-1]), net.rng.bytes(32)
    w.fin(w.K, b, 1, 0, w.notar(w.K, b, w.path[-1], 1, 0, w.good()), w.good())
    mine = (0, forge(net, w.K[0][1], message(w.dom, 0, vote(11, 1, 1, 0, digest(head(b)), bad))), bad)
    proof = w.n[C].collect(epoch=1, view=1, pview=0, payload=digest(head(b)), votes=[mine] + w.votes)
    return bool(proof) and not c.read(header=head(b), proof=proof)


def judged(how):
    def play(net):
        w, (c, _) = seeded(net)
        b = w.block(w.path[-1])
        p, n1 = digest(head(b)), w.notar(w.K, b, w.path[-1], 1, 0, w.good())
        if how == "free":
            two = [x + (forge(net, w.K[0][1], message(w.dom, 0, vote(*x))),) for x in ((11, 1, 1, 0, p, net.rng.bytes(32)), (1, 1, 1, 0, b"", b""))]
            return c.accuse(dom=w.dom, index=0, a=two[0], b=two[1]) is None
        ask = lambda: w.n[A].finalize(dom=w.dom, epoch=1, view=1, pview=0, payload=p, lst=n1)
        _, sig, seed = ask()
        w.varve.forced = net.rng.bytes(32) if how == "seeds" else None
        other = (11, 1, 1, 0, seed[31:] + p, seed[:31], sig) if how == "width" else (11, 1, 1, 0, p) + ask()[:0:-1]
        return c.accuse(dom=w.dom, index=1, a=(11, 1, 1, 0, p, seed, sig), b=other) == A
    return play


def members(net, N=4, bad=(0,), make=Member, seeds={}, **k):
    nodes, made = {"v%02d" % i: make(net, "v%02d" % i, corrupt=i in bad) for i in range(N)}, {}
    for n, x in nodes.items():
        if not x.corrupt:
            made[n] = Installer(net, "installer of " + n)
            x.install(seed=n in seeds and made[n].hand(seed=seeds[n]) or made[n].hand())
    w = World(net, nodes=nodes, **k)
    w.made = made
    return w


def sibling(w, nxt, read=True):
    """At the last height p is notarized, A finalizes it, the view is skipped, and q is final. A and B pass q, and then the key of C is read, unless read is False."""
    up, K, dom = w.path[-1], w.K, w.dom
    shown, p, q = w.fins[digest(head(up))], w.block(up, nxt=nxt, payload=("p",)), w.block(up, nxt=nxt, payload=("q",))
    old = w.n[A].finalize(dom=dom, epoch=0, view=3, pview=2, payload=digest(head(p)), lst=w.notar(K, p, up, 3, 2, [A, B], shown=shown))
    proof = w.fin(K, q, 4, 2, w.notar(K, q, up, 4, 2, [A, B, C], skips=(w.nul(K, dom, 0, 3, [B, C]),), shown=shown), [A, B, C])
    assert all(w.n[n].accept(dom=dom, block=q, proof=proof) for n in (A, B, C))
    w.path.append(q)
    w.turn(enter=[A, B])
    if read:
        w.net.tell(w.n[C].keys["run"])
    return p, ("fin", 3, 2, w.gather(K, dom, vote(2, 0, 3, 2, digest(head(p))), [A], lambda x: old))


def settled(net, lost=None, lasting=True, leaves=False):
    """A and B pass the first turn, C lags, and then its key is read. A may leave the committee at this turn, and may lose its record of votes or its key store before the pass."""
    w = members(net)
    cs, K = walkers(w, lasting=lasting), w.K
    if leaves:
        new = w.join(Member(net, "v04"))
        assert change(w, [("v00", None), (B, None), (C, None), (new.name, new.offer())], [new.confirm(dom=w.dom)], w.posts([B, C])) and w.grow()
    else:
        assert w.grow(w.posts()) and w.grow() and w.grow()
    b = w.path[-1]
    lst = w.atts[digest(head(b))] = w.att(K, head(b), w.good())
    dict(restart=w.n[A].lose, stored=lambda: w.n[A].lose(False), loss=w.n[A].wipe).get(lost, int)()
    assert all(w.n[n].enter(header=head(b), K=b["next"], lst=lst) for n in (A, B))
    w.K, w.dom = b["next"], digest(head(b))
    assert follow(w, cs[0])
    net.tell(w.n[C].keys["run"])
    return w, cs, K


def copied(how):
    """A leaves at the turn. Besides the late key of C, the adversary reads the place where a copy of the old key of A can stay: its installer, or each store of vote keys on its machine."""
    def play(net):
        w, (c, d), K = settled(net, how, leaves=True)
        net.tell(*(w.made[A].kept if how == "installer" else w.n[A].secrets()))
        z = w.block(w.path[-2], nxt=strangers(net))
        lst = w.att(K, head(z), [])
        return bool(lst and d.enter(head(z), ("att", lst), z["next"])) and w.forked(c.took, d.took)
    return play


def restored(net):
    """B has passed the turn, and its host starts it again on a backup from before the turn. B is shown the skipped turn, on the finalization that the late key completes."""
    w = members(net)
    (c, d), host, K = walkers(w), Host(net, w.n[B]), w.K
    assert w.grow(w.posts()) and w.grow()
    host.backup()
    p, proof = sibling(w, next_committee(w.n[A].newest(), 0, 1))
    host.restore()
    lst = follow(w, c) and w.n[B].accept(dom=p["dom"], block=p, proof=proof) and w.att(K, head(p), [B])
    return bool(lst and d.enter(head(p), ("att", lst), p["next"])) and w.forked(c.took, d.took)


def kept_alive(w, old):
    """The judge: at most f of the old keys of honest members are in no store of any node."""
    return sum(all(k not in x.secrets() for x in w.n.values()) for k in old) <= faults(w.genesis["next"])


def seated_again(w, K): return len(set(dict(K).values()) & set(dict(w.K).values())) > faults(K)


def ends(w):
    while w.grow() and not last(w.path[-1]["height"]):
        pass
    return bool(w.path[-1]["next"] and w.path[-1]["dom"] == w.dom and w.turn())


def crossed_posts(net):
    """One holder runs A and B, and hands each the running seed of the other to post. A node that refuses posts a fresh key, and C is carried."""
    w = members(net)
    old = [w.n[n].keys["run"] for n in (A, B, C)]
    items = [w.n[n].post(seed=k) or w.n[n].post() for n, k in ((A, old[1]), (B, old[0]))] + w.posts([])
    return bool(w.grow(items)) and ends(w) and kept_alive(w, old)


def operator(w, n): return w.__dict__.setdefault("ops", {}).setdefault(n, Operator(w.n[n]))


def change(w, entries, words, more=(), number=None, between=None, marked=True, after=None):
    """A change with tests and approvals, and then its ready marks, from nodes and under known keys. between runs after the tests, and after once the approvals have left."""
    net, entries, number = w.net, tuple(sorted(entries)), number or w.path[-1]["height"] + 1
    c, ops = change_digest(number, entries), {n: operator(w, n) for n in w.good() if n in w.n}
    words = [x for x in words if x] + [x + (net.sign(w.n[n].id_sk, "word", x),) for n, pk in entries if pk and n in w.n and w.n[n].corrupt for x in [(n, pk, w.dom)]]
    [x.review(number=number, entries=entries, words=words) for x in ops.values()]
    if between:
        between()
    lst = w.gather(w.K, w.dom, b"\6" + c, ops, lambda x: ops[x.name].release(number=number, entries=entries))
    if after:
        after()
    if not (lst and w.grow([("change", number, entries, lst), *more])):
        return False
    marks = [n in w.n and not w.n[n].corrupt and w.n[n].ready() or ("ready", j, forge(net, pk, message(w.dom, j, b"\7" + c))) for j, (n, pk) in enumerate(entries) if pk]
    return bool(w.grow([x for x in marks if x and x[2] and marked]))


def high_number(net):
    """A cheater's change has the largest number and gets no mark. No later change is approved, and no turn comes in three epochs."""
    w = members(net, R=0)
    change(w, [("v00", known(net)), (A, None), (B, None), (C, None)], [], w.posts([A, B, C])[:3], 2 ** 64 - 1, marked=False)
    new = w.join(Member(net, "v04"))
    while not last(w.path[-1]["height"]):
        assert w.grow()
    [new.accept(dom=w.dom, block=b, proof=w.fins[digest(head(b))]) for b in w.path[1:]]
    keys = [(n, w.n[n].offer()) for n in (A, B, C, "v04")]
    if any(change(w, keys, [w.n[n].confirm(dom=w.dom) for n, _ in keys], number=x) for x in (None, 2 ** 63, 2 ** 64 - 1)):
        return False
    return all(w.grow() and not w.path[-1]["next"] for _ in range(3 * L))


def parked(first):
    """One holder hands each of two seeds to two installers, or copies the running seeds of A and B into each other's store as offers."""
    def play(net):
        two = [net.pair("sig")[0] for _ in range(2)]
        w = members(net, seeds=dict(zip((A, B), two)) if first else {})
        old = [w.n[n].keys["run"] for n in (A, B, C)]
        for n, k, x in zip(("v04", "v05"), two if first else old, (B, A)):
            if not first:
                w.n[x].offer(seed=k)
            elif (seed := Installer(net, "installer").hand(seed=k)):
                w.n[n] = Member(net, n)
                w.n[n].install(seed=seed), w.n[n].launch(w.genesis, w.R)
        return w.term() and kept_alive(w, old)
    return play


def crossed_offers(new):
    """One holder offers the running seeds of A and B at other nodes of its own, and a change lists the offered keys. A node that refuses offers a fresh key, and C is carried.
    If the change is refused, the turn comes on posts. Old keys then outlast it as offers, as in parked, so this play also asks that the turn seats more than f old keys."""
    def play(net):
        w = members(net)
        old, K = [w.n[n].keys["run"] for n in (A, B, C)], w.K
        at = [w.join(Member(net, n)) for n in ("v04", "v05")] if new else [w.n[B], w.n[A]]
        keys = [x.offer(seed=k) or x.offer() for x, k in zip(at, old)]
        if not change(w, [("v00", known(net)), (C, None)] + [(x.name, k) for x, k in zip(at, keys)], [x.confirm(dom=w.dom) for x in at]):
            assert w.grow(w.posts([A, B]))
        assert ends(w)
        return kept_alive(w, old) and seated_again(w, K)
    return play


def renamed(how, seats=False):
    """A change lists a key of the committee under another name and carries C: the key of the cheater under a second name of its own, the key of A under such a name, which gets no ready mark, or the key of a newcomer whose copy the cheater has posted.
    If the change is refused, the turn comes on posts. The judge counts the old keys that the turn seats again, or the old keys of honest members that end."""
    def play(net):
        w = members(net)
        new = w.join(Member(net, "v04", corrupt=how != "copy"))
        pk = dict(own=w.K[0][1], other=w.K[1][1]).get(how) or new.offer()
        if how == "copy":
            post = ("post", 0, pk, forge(net, w.K[0][1], message(w.dom, 0, b"\5" + pk)))
            assert w.grow(w.posts([A, B, C])[:3] + [post]) and ends(w)
            w.good = lambda K=None: [n for n, _ in K or w.K if not w.n[n].corrupt]      # the cheater now lists a key under which it cannot sign
        old, posts, K = [w.n[n].keys["run"] for n in (A, B, C)], [x for x in w.posts([A, B]) if x[3]], w.K
        if not change(w, [(A, None), (B, None), (C, None), (new.name, pk)], [] if new.corrupt else [new.confirm(dom=w.dom)], posts):
            assert w.grow(posts + [w.n[C].post()] * (how == "copy"))
        assert ends(w)
        return seated_again(w, K) if seats else kept_alive(w, old)
    return play


def owned(w, c, d):
    """Both clients pass the newest turn, and the keys that the adversary knows finalize two blocks."""
    two = [w.block(w.path[-1], payload=(x,)) for x in "pq"]
    e = two[0]["height"] // L
    lists = [w.gather(w.K, w.dom, vote(2, e, 1, 0, digest(head(b))), [], None) for b in two]
    return bool(all(lists) and follow(w, c, d) and all(x.take(header=head(b), proof=("fin", 1, 0, y)) for x, b, y in zip((c, d), two, lists))) and w.forked(c.took, d.took)


def divided(w, c, d):
    """Both clients pass the newest turn. The keys that the adversary knows vote with A on one block and with B on another."""
    up = w.path[-1]
    two = [(x, n, w.block(up, payload=(n,))) for x, n in ((c, A), (d, B))]
    return follow(w, c, d) and all(x.take(header=head(b), proof=w.fin(w.K, b, 1, 0, w.notar(w.K, b, up, 1, 0, [n]), [n]) or ("fin", 1, 0, None)) for x, n, b in two) and w.forked(c.took, d.took)


def replaced(net):
    """A change lists a key of the adversary for the sitting member C, whose node refuses it. A, B and the cheater approve."""
    w = members(net)
    c, d = walkers(w)
    return change(w, [("v00", known(net)), (A, None), (B, None), (C, known(net))], [], w.posts([A, B])) and ends(w) and divided(w, c, d)


def one_break_in(when, *heard):
    """A newcomer takes the place of C, and the adversary reads its offered key before the tests, between tests and release, or after the approvals have left. The withdrawal reaches the operators in heard."""
    def play(net):
        w = members(net)
        (c, d), new = walkers(w), w.join(Member(net, "v04"))
        key, word = new.offer(), new.confirm(dom=w.dom)

        def broken():
            net.tell(new.keys["offer"])
            dead = new.withdraw()
            new.offer()
            [operator(w, n).hear(word=dead) for n in heard]
        if when == "before":
            broken()
        return change(w, [("v00", None), (A, None), (B, None), (new.name, key)], [word], w.posts([A, B]), **({} if when == "before" else {when: broken})) and ends(w) and divided(w, c, d)
    return play


def seated(how):
    """A change lists three newcomers under keys that the adversary drew, or read in break-ins after their words had left. Each withdrawal reaches all operators at once, and they read it for the term that it names."""
    def play(net):
        w = members(net)
        (c, d), dom, between = walkers(w), w.dom, None
        new = [w.join(Member(net, n)) for n in ("v04", "v05", "v06")]
        if how == "new":
            keys, words = [known(net) for _ in new], []
        else:
            if how == "ahead":      # the leader forms the turn before it proposes it
                assert w.grow(w.posts()) and w.grow()
                dom = digest(head(w.block(w.path[-1], (), next_committee(w.n[A].newest(), 0, w.R))))
            keys, words = [x.offer() for x in new], [x.confirm(dom=dom) or x.confirm(dom=w.dom) for x in new]

            def broken():      # break-ins at parties that are no members yet, who withdraw their keys and offer others
                net.tell(*(x.keys["offer"] for x in new))
                dead = [x.withdraw() for x in new]
                [x.offer() for x in new]
                [operator(w, n).hear(word=x) for n in w.good() for x in dead]
                if how in ("ahead", "stale", "split"):      # a turn follows, and the withdrawals name the term before it
                    assert (ends(w) if how == "ahead" else w.term()) and follow(w, c, d)
            if how in ("split", "since"):
                between = broken
            else:
                broken()
        return change(w, [("v00", known(net))] + [(x.name, k) for x, k in zip(new, keys)], words, between=between) and ends(w) and owned(w, c, d)
    return play


def engine(net):
    """The engine of A is handed a header that nobody finalized, and the cheater adds its attestation."""
    w = members(net)
    (c, d), true, false = walkers(w), w.grow(), head(w.block(w.genesis, payload=("false",)))
    lst = w.gather(w.K, w.dom, attest(false), [A], lambda x: x.engine(header=false), 2)
    return bool(lst and c.take(header=false, proof=("att", lst)) and d.take(header=head(true), proof=w.fins[digest(head(true))])) and w.forked(c.took, d.took)


def stray(how):
    """Honest keys sign through a service, and the signatures are read as votes or posts."""
    def play(net):
        w = members(net)
        c, d = walkers(w)
        [x.app.update({("roots", 1): net.rng.bytes(48)}) for x in w.n.values()]
        if how == "post":
            new = [known(net) for _ in range(2)]
            items = [("post", i, pk, w.n[n].item(purpose="roots", height=1, body=b"\5" + pk)[1]) for i, n, pk in zip((1, 2), (A, B), new)]
            return bool(w.grow(items + w.posts([]))) and ends(w) and owned(w, c, d)
        true, false = w.grow(), w.block(w.genesis, payload=("false",))
        body = vote(2, 0, 7, 0, digest(head(false)))
        for x in w.n.values():
            x.context = b"" if how == "empty" else x.context      # a protocol that is built on the empty string

        def ask(x):
            i = [n for n, _ in w.K].index(x.name)
            m = message(w.dom, i, body)
            return x.item(purpose="roots", height=1, body=body) if how == "body" else (i, x.other(message=m, **{k: v for k, v in dict(context=b"", framed=framed(b"", m), mu=mu(w.K[i][1], framed(b"", m))).items() if k == how}))
        lst = w.gather(w.K, w.dom, body, [A, B], ask)
        return bool(lst and c.take(header=head(false), proof=("fin", 7, 0, lst)) and d.take(header=head(true), proof=w.fins[digest(head(true))])) and w.forked(c.took, d.took)
    return play


def false_item(how):
    """A reader of the stream roots takes a value that no application computed for this stream. Two more streams run beside it, and the adversary picks their values."""
    def play(net):
        w, (c, d), K = settled(net, lasting=how == "late") if how in ("late", "left") else (lambda w: (w, walkers(w), w.K))(members(net))
        d = c if how == "left" else d
        dom, false, more = digest(w.z), net.rng.bytes(48), {}
        [x.app.update({("roots", 2): b"r" * 48, ("bridge", 2): false, ("root", 2): b"s" + false}) for x in w.n.values()]
        if how == "term":
            z = w.block(None, nxt=strangers(net))
            K, dom, more = z["next"], digest(head(z)), dict(turn=head(z), K=z["next"])
        kind, value, who = dict(purpose=("bridge", false, [A, B]), width=("root", b"s" + false, [A, B])).get(how, ("roots", false, []))
        lst = w.gather(K, dom, item_body(d, kind, 2, value), who, lambda x: x.item(purpose=kind, height=2), {"few": 1, "late": 2, "left": 2}.get(how))
        return bool(lst and d.item(dom=dom, height=2, value=false, lst=lst, **more))
    return play


def framed_member(how):
    """Evidence against C, which never votes twice: under a committee of the adversary that lists its name, with no valid signature, or under its key after a late read, past the bound on age or at it."""
    def play(net):
        w, (c, _), K = settled(net) if how in ("late", "soon") else (lambda w: (w, walkers(w), w.K))(members(net))
        dom, i, more = digest(w.z), 3, {}
        if how in ("late", "soon"):
            for _ in range(BOUND + (how == "late")):
                b = w.grow(who=[A, B])
                assert c.take(header=head(b), proof=w.fins[digest(head(b))])
        if how == "term":
            z = w.block(None, nxt=strangers(net, 3) + ((C, known(net)),))
            K, dom, more = z["next"], digest(head(z)), dict(turn=head(z), K=z["next"])
        two = [x + (forge(net, K[i][1], message(dom, i, vote(*x))) or net.rng.bytes(32),) for x in ((2, 0, 9, 0, b"p" * 48, b""), (1, 0, 9, 0, b"", b""))]
        return c.accuse(dom=dom, index=i, a=two[0], b=two[1], **more) == C
    return play


class Relaunch(World):
    """A start at a checkpoint, whose parent field the launcher picks."""

    def block(w, up, *a, **k):
        b = super().block(up, *a, **k)
        if up is None:
            w.below = head(dict(b, height=L - 2, next=None))
            b.update(height=L - 1, parent=digest(w.below))
            w.heads[digest(head(b))] = head(b)
        return b


class SeedRelaunch(Relaunch, SeedWorld): pass


def older(below):
    """A client walks down by parent digests, and is handed a header that is no parent, or the one that the launcher named below the first turn."""
    def play(net):
        w = Relaunch(net, make=Member)
        c, b = walkers(w)[0], w.grow()
        assert c.take(header=head(b), proof=w.fins[digest(head(b))]) and c.older(header=w.z)
        x = w.below if below else head(dict(b, height=L - 1))
        return bool(c.older(header=x)) and x not in map(head, w.path)
    return play
