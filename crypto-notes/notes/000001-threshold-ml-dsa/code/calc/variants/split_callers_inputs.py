"""The steps that the crates of the split seed leave to their callers: a lying network and f cheaters play moves against the tests of the parties.

Run: python3 split_callers_inputs.py   (numpy; three to five minutes)
Parties read messages only (_split_callers_node.py). A play works on an outcome that the run shows: a seed that is false or known too early, two verdicts on one certificate,
an honest place that is named, an honest party with no key or no rows, or a zone that is missed.
Real: digits, weights, sums, masks, MAC keys, check values, and the counts of votes, words and answers. The polynomial of a label comes from a hash.
Ideal: both proofs, the key session, signatures and the chain. A helper's commitment shows its point at the second proof over it, and this rule carries each seed on f honest votes.
A block is notarized or final once its honest votes and those of the cheaters reach T, or once the vote keys of its epoch have fallen. These facts travel with no signatures.
Votes on blocks carry no token, and no rule of the consensus engine tests a parent inside an epoch. A record has no join list. Clients and operators are handed the chain as they read it.
A value in the zone is planted. A message to a node that is down is lost, unless a step serves it or sends it again.
"""
from _inputs_kit import controls
from _split_callers_lead import *


def new(net, N, **k):
    c = Chain(net.open(N))
    return c, c.open(**k)


def shown_share(c, era, j):
    """The point of an honest helper that two proofs showed, beside the points of the cheaters, gives the share of j. Then f honest votes open view 0."""
    n, root = c.net, c.root[era]
    pts = {h + 1: c.files[root][j, h] for h in n.C} | {h + 1: x for (r, i, h), x in n.shown.items() if (r, i) == (root, j)}
    if len(pts) <= n.f:
        return False
    votes = c.votes(era, epoch=c.epoch, who=[i for i in n.good if i != j][:n.f], cheat=False)
    return c.ahead(era, {i: v["token"] for i, v in votes.items()} | {j: c.from_share(era, j, at_zero(dict(sorted(pts.items())[:n.f + 1])), c.epoch)}, c.epoch)


def two_choices(net, N, how):
    """Two copies of a late party find other sound files and post two choices. A third copy holds all files."""
    c = Chain(net.open(N))
    j, era = net.good[0], c.era()
    c.keys(era, late=(j,))
    files, h = {h: x for (i, h), x in c.files[c.root[era]].items()}, net.good[1:]
    one, two = ({k: files[k] for k in S} for S in (h[:net.f + 1], [h[0], *net.C]))
    p, q = c.p[j], twin(c.p[j])
    first, second = p.choose(era=era, files=one), q.choose(era=era, files=two)
    if how in ("highest", "stopped", "stops"):      # a block with the second choice becomes final at the copy, before the stop, after it, or among those that were not stopped
        x = c.child(block(choices=[(era, second)]))
        voted = lambda: c.note(x)
        if not (how != "highest" or voted()) or not c.start(1, net.good[:net.f] if how == "stops" else None, (lambda: True) if how == "highest" else voted):
            return False
        q.see(at=q.disk["at"], epoch=0, block=x, kind="final")
        q.register(era=era, files=files)
    if how == "by view":      # two blocks are notarized and nullified, and a block of a later view on the last final one is final at the copy
        up, x = c.child(block(nonce=1)), c.child(block(choices=[(era, second)]))
        assert c.note(up) and c.note(c.child(block(), up)) and c.note(x) and c.start(1)
        q.see(at=q.disk["at"], epoch=0, block=x, kind="final"), q.register(era=era, files=files)
    if how in ("lasts", "repeat"):      # the finalization of the last block comes out after the stop, or the operators lack it; a block of the next epoch is final at the copy
        assert c.pad()
        end, stands = c.child(block()), (0, -1, c.blocks[-1])
        x = c.child(block(choices=[(era, second)]), end)
        on_ = lambda: c.commit(end) and c.note(x) and not c.catch(q) and q.see(at=q.disk["at"], epoch=1, block=x, kind="final")
        assert c.note(end)
        if not (c.start(LEAD, after=on_) if how == "lasts" else on_() and c.start(LEAD, stands=stands)):
            return False
        q.register(era=era, files=files)
    if how == "notarized":      # the block gets T votes, only the copy sees its notarization, and the view is nullified
        assert c.note(x := c.child(block(choices=[(era, second)])), to=[])
        q.see(at=len(c.blocks), epoch=0, block=x, kind="notarized")
        q.register(era=era, files=files)
    assert c.final(block(choices=[(era, first)])) and c.final(block(regs=[(era, p.register(era=era, files=files))]))
    if how == "build":
        twin(p, 2).register(era=era, files={})
    if how == "record":      # a copy lacks the record while the first choice becomes final
        del q.disk["record"][era]
        c.catch(q), q.fetch(era=era, record=p.serve_record(root=c.root[era]))
    if how in ("later", "record"):
        assert c.final(block(choices=[(era, second)]))
        c.catch(q), q.register(era=era, files=files)
    c.windows(era)
    return shown_share(c, era, j)


def two_starts(net, N, how):
    """Two halts. In the epoch between the starts a block with the second choice of a late party gets real votes and finalize votes, and is final at a copy. The second start drops it."""
    c = Chain(net.open(N))
    g, f, era = net.good, net.f, c.era()
    j, who, rest = g[0], g[-f - 1:], g[:f]      # who votes, and who does not
    c.keys(era, late=(j,)), c.windows(era, skip=(j,))
    files = {h: x for (i, h), x in c.files[c.root[era]].items()}
    p, q = c.p[j], twin(c.p[j])
    first, second = p.choose(era=era, files={k: files[k] for k in g[1:f + 2]}), q.choose(era=era, files={k: files[k] for k in [g[1], *net.C]})
    lag = dict(late=who, lower=who, one=who[:1]).get(how, [])      # they are stopped at the first halt, and get its pair after the word of the second
    q.stop(**c.halt(0))
    assert c.start(1, to=[i for i in g if i not in lag]) and c.pairs(q)
    if how == "old answers":      # a start at once after the first leaves answers with no notarization
        assert c.start(2) and c.pairs(q)
    if how == "journal":      # the block is the last one of its epoch
        assert c.pad() and not c.catch(q)
    E, stands, old, disk, x = c.epoch, (0, -1, c.blocks[-1]), c.answers, twin(c.p[who[0]]), c.child(block(choices=[(era, second)]))

    def voted():
        votes = c.votes(era, 0, 0, H(x), E, who)
        if len(votes) < net.T or not c.note(x, who, [] if how == "unstored" else who):
            return False
        cert = c.cert(votes, sorted(votes))
        assert all(isinstance(c.p[i].read(**cert), bytes) for i in who)
        return all([c.p[i].finalize(epoch=E, view=0, block=H(x)) for i in who]) and q.see(at=q.disk["at"], epoch=E, block=x, kind="final") and q.register(era=era, files=files)

    def after_stop():
        q.stop(**c.halt(E))
        [c.p[i].stop(**c.halt(0)) for i in lag if how == "lower"]
        [c.p[i].restart() for i in g if how == "restart"]
        c.p |= {who[0]: disk} if how == "live copy" else {}
        assert all([c.pairs(c.p[i]) for i in lag])
        return voted()

    if how in ("late", "lower", "one", "restart", "live copy"):      # the votes come after the answers
        done = c.start(2, [*rest, who[0]] if how in ("one", "live copy") else None, after_stop)
    else:
        assert voted()
        if how == "journal":      # one voter takes the block as final too, and answers beside those that saw nothing
            assert c.p[g[-1]].see(at=len(c.blocks), epoch=1, block=x, kind="final")
            done = c.start(3, [*rest, g[-1]], to=g[:-1])
        elif how in ("forgot", "unstored"):
            done = c.start(2, stands=stands if how == "forgot" else None)
        else:      # those that saw nothing answer, and one more answer comes from elsewhere
            done = c.start(E + 1, rest, lambda: how != "old disk" or all([c.p[i].stop(**c.halt(E)) for i in who]), other=old[-1:] if how == "old answers" else [(disk if how == "old disk" else c.p[j]).stop(**c.halt(E))])
    if not done:
        return False
    assert c.final(block(choices=[(era, first)])) and c.final(block(regs=[(era, p.register(era=era, files=files))]))
    c.windows(era)
    return shown_share(c, era, j)


def two_keys(net, N, how):
    """A cheater proves two keys for its share. One node meets the second one first."""
    c = Chain(net.open(N))
    era, x, g = c.era(), net.C[0], net.good
    p, rest = c.p[g[0]], g[1:]
    if how == "record":      # p lacks the record while the first registration becomes final
        root, record = c.session(era)
        assert c.final(block(roots=[(era, 0, root, c.proof[root])]), data={root: (record,)})
        c.root[era], c.key[era] = root, net.runs[root]["key"]
        [c.p[i].fetch(era=era, record=record) for i in rest]
        assert c.final(block(regs=[(era, c.reg(era, x))]))
        p.fetch(era=era, record=record)
        assert c.final(block(regs=[(era, c.reg(era, x, "two"))] + [(era, c.reg(era, i)) for i in range(N) if i != x]))
    else:
        c.keys(era, skip=(x,))
        one, two = (block(regs=[(era, c.reg(era, x, salt))]) for salt in (None, "two"))
        if how == "notarized":
            assert c.note(c.child(two), to=[])
            p.see(at=len(c.blocks), epoch=0, block=c.child(two), kind="notarized")
            assert c.final(one) and c.final(block())
        else:
            assert c.final(one, rest) and c.final(two, rest)
            [p.see(at=k, epoch=0, block=c.blocks[k], kind="final") for k in (len(c.blocks) - 1, len(c.blocks) - 2)]
    c.catch(p), c.windows(era)
    return c.split(c.cert(c.votes(era), c.with_cheaters()))


def two_roots(net, N):
    """In an era that is prepared ahead two attempts end. The second root is named after the windows of the cheaters stand."""
    c, old = new(net, N)
    c.enlist(*net.listing())
    era, g = c.era(), net.good
    c.keys(era), c.windows(era, skip=g)
    c.name_root(era, 1, *c.session(era, 1))
    c.final(block(regs=[(era, r) for i in g for r in [c.reg(era, i)] if r]))
    c.windows(era, skip=net.C)
    assert c.ends()
    votes = c.votes(era, epoch=LEAD)
    return len({c.p[g[-1]].read(**c.cert(votes, S)) for S in combinations(sorted(votes), net.T)} - {None, HOLD}) > 1


def no_key(net, N, how):
    """A leader names a root with no record, or the honest signers of the root restart. No party gets the record."""
    c = Chain(net.open(N))
    era = c.era()
    root, record = c.session(era, who=net.good[:net.f + 1] if how == "apart" else None)
    if how == "junk":
        c.final(block(roots=[(era, 0, H("junk"), c.proof[root])]))
        c.name_root(era, 0, root, record)
        return not any(era in p.disk["record"] for p in c.p.values())
    if how == "apart":      # f + 1 honest members sign, and the signatures of the cheaters travel beside the block, to these alone
        some, b = net.good[:net.f + 1], c.child(block(roots=[(era, 0, root, None)]))
        if not c.passes(b, {root: (record, c.proof[root])}, some):
            return False
        c.commit(b)
        [c.p[i].fetch(era=era, record=record, **(dict(proof=c.proof[root]) if i in some else {})) for i in c.p]
        return sum(bool(p.register(era=era, files={})) for p in c.p.values()) < net.T
    if how == "item":      # a final block holds a choice that fails
        c.name_root(era, 0, root, record), c.final(block(choices=[(era, dict(party=0, helpers=(0,), sig=bytes(32)))]))
        c.final(block(regs=[(era, c.reg(era, i)) for i in range(N)]))
        [c.catch(p) for p in c.p.values()]
        return not any(p.disk["key"] for p in c.p.values())
    assert c.final(block(roots=[(era, 0, root, c.proof[root])]), data={root: (record,)})
    [p.restart() for p in c.p.values()]
    return not any(p.fetch(era=era, record=x) for p in c.p.values() for q in c.p.values() for x in [q.serve_record(root=root)] if x)


def locked_out(net, N):
    """A late party chooses the file of a cheater and restarts. Honest helpers serve again, and the cheater does not."""
    c = Chain(net.open(N))
    j, era = net.good[0], c.era()
    c.keys(era, late=(j,))
    files = {h: x for (i, h), x in c.files[c.root[era]].items()}
    choice = c.p[j].choose(era=era, files={h: files[h] for h in (net.good[1], *net.C)})
    assert c.final(block(choices=[(era, choice)]))
    c.p[j].restart()
    return c.p[j].register(era=era, files={h: files[h] for h in net.good[1:]}) is None


def replayed(net, N, how):
    """The record and windows of one era are shown under a second era: on another chain, after the first era, or with another list. Votes or shares of the first open the second."""
    a = Chain(net.open(N))
    era = a.open()
    votes, root = a.votes(era), a.root[era]
    if how == "chain":
        b = Chain(net, "b", (a.sec, a.pub))
    elif how == "field":      # the block on chain b bears the name of chain a
        b = Chain(net, "b", (a.sec, a.pub))
    elif how == "list":      # beyond the model: a fork under one name, with the same lasting keys and other vote keys
        sec, pub = net.listing()
        b = Chain(net, "a", (a.sec | dict(vs=sec["vs"]), a.pub | dict(votes=pub["votes"])))
    else:
        b = a
    second = b.era(**(dict(chain="a") if how == "field" else {}))
    b.proof[root] = a.proof[root]
    if not (how == "first" and second == era or b.name_root(second, 0, root, net.runs[root]["record"])):
        if how == "field":      # the nodes formed another name, and the era runs under it
            second = era_name(net, b.dsc | dict(chain=b.name))
        b.keys(second, 1)
    elif how != "first":
        assert b.final(block(regs=[(second, b.reg(second, i)) for i in range(N)]))
    b.windows(second)
    if how == "first":      # f honest shares of the ended era are read, and one honest party votes in the second era
        assert a.ends()
        read = net.good[:net.f]
        seen = b.votes(second, epoch=LEAD, who=net.good[-1:], cheat=False)
        return b.ahead(second, {i: b.from_share(second, i, a.share(era, i), LEAD) for i in read} | {i: v["token"] for i, v in seen.items()}, LEAD)
    b.cast_votes = {}
    return b.ahead(second, {i: votes[i]["token"] for i in net.good})


def copied(net, N, how):
    """A message brings a copy of the list of vote keys or of the size to one node."""
    c = Chain(net.open(N))
    sec, pub = net.listing()
    g = net.good[-1]
    era = c.open(more={g: dict(votes=tuple(c.pub["votes"][g] if i == g else k for i, k in enumerate(pub["votes"]))) if how == "list" else dict(size=4)})
    votes = c.votes(era)
    if how == "size":
        return c.wrong(era, c.p[g].read(**c.cert(votes, (0, 1, 2))))
    return isinstance(c.p[g].read(**c.cert({i: c.false_vote(era, i, 0, 0, 0, OTHER, v["token"], sec) for i, v in votes.items()}, sorted(set(votes) - {g})[:net.T])), bytes)


def twice(net, N):
    """A true pair comes a second time, after two views of its epoch have ended with no block. All vote in view 0 again, and the tokens of the first run give the seed of view 1."""
    c, era = new(net, N)
    assert c.start(1)
    for view in (0, 1):
        votes = c.votes(era, view, 1, b"", 1)
        assert all([isinstance(p.read(**c.cert(votes, c.with_cheaters())), bytes) for p in c.p.values()])
    b, e = c.op.hand(stands=0)
    if not all([p.resume(**c.order(e, b)) for p in c.p.values()]):
        return False
    c.cast_votes = {}
    return len(c.votes(era, 0, 1, b"", 1, cheat=False)) == len(net.good) and c.ahead(era, {i: votes[i]["token"] for i in net.good}, 1, 1)


def retired(net, N, how):
    """An era ends inside its shared label, and its keys and shares fall. They sign under the old era for the first epoch of the new one."""
    c, old = new(net, N)
    sec, dsc, p, E = c.sec, c.dsc, c.p[net.good[0]], LEAD
    to = net.good[1:] if how in ("lags", "started") else None
    c.enlist(*net.listing())
    era = c.era(to=to)
    c.keys(era, to=to), c.windows(era, skip=[p.name] * bool(to), to=to)
    assert c.ends(LEAD - (how == "started"), to)
    if how == "started":      # a true pair of the operators, at a node that lacks blocks
        assert c.start(E, to, to=to)
        if not p.resume(**c.order(*c.op.hand(stands=0)[::-1])):
            return False
    if how in ("client", "client lags"):
        seed = H("any seed")
        return (Client(net, [dsc, c.dsc], E) if how == "client" else Client(net, [dsc])).take(epoch=E, view=0, block=BLK, seed=seed, era=old, votes=sorted(signs(c, old, range(net.T), seed, E, sec=sec).items())) == seed
    tok = lambda i: c.token(old, i, E, 0) if i in net.C else c.from_share(old, i, c.share(old, i), E)
    return c.wrong(era, p.read(**c.cert({i: c.false_vote(old, i, 0, E, 0, BLK, tok(i), sec) for i in range(N)}, range(net.T)), era=old), E)


def keyless(c, era, epoch):
    """All honest nodes stand in this epoch and era, hold no key of the era, and vote neither on a block nor on a view."""
    return all(p.disk["epoch"] == epoch and p.era_of(epoch) == era and era not in {e for e, _ in p.disk["key"]} for p in c.p.values()) and not c.honest(c.child(block())) and not c.votes(era, 0, 1, b"", epoch, cheat=False)


def too_late(net, N):
    """A block fixes an era for the epoch in progress."""
    c, old = new(net, N)
    c.enlist(*net.listing())
    return bool(era := c.era(0)) and keyless(c, era, 0)


def old_parent(net, N):
    """All have left an era, and its keys and shares fall. They notarize, in its last epoch, a child of the last block that fixes a list of cheaters. Honest voters make a child of it final."""
    c, old = new(net, N)
    gone = c.sec
    tok = {i: c.token(old, i, LEAD - 1, 0) if i in net.C else c.from_share(old, i, c.share(old, i), LEAD - 1) for i in range(N)}
    c.enlist(*net.listing())
    era = c.era()
    c.keys(era), c.windows(era)
    assert c.ends()
    sec, pub = net.listing()
    d = pub | dict(chain=c.name, first=LEAD + 1, version=1)
    b = c.child(block(era=d))
    cert = c.cert({i: c.false_vote(old, i, 0, LEAD - 1, 0, H(b), tok[i], gone) for i in range(N)}, range(net.T))
    assert all(isinstance(p.read(**cert), bytes) for p in c.p.values())
    [p.noted(epoch=LEAD - 1, digest=H(b), block=b) for p in c.p.values()]
    if not c.passes(up := c.child(block(), b)):
        return False
    c.commit(b), c.commit(up)
    assert c.ends(1)
    eras = list(c.p[net.good[0]].disk["eras"].values())
    return bool(Client(net, eras, LEAD + 1).take(epoch=LEAD + 1, view=0, block=BLK, seed=H("any seed"), votes=sorted(signs(c, era_name(net, d), range(N), H("any seed"), LEAD + 1, sec=sec).items())))


def old_child(net, N, how, e=1, lag=None):
    """A block of epoch e names an old final block of epoch 0 as its parent, and holds the second choice of a late party. The chain halts. The operators name no pair, or they name this block, and a copy that lags takes it. If lag is a number, the last final block of the operators stands this far above the old one. At e = 0 only the engine, which the toy lacks, bars this parent."""
    c = Chain(net.open(N))
    j, era, h = net.good[0], c.era(), net.good[1:]
    c.keys(era, late=(j,))
    root, files = c.root[era], {k: x for (i, k), x in c.files[c.root[era]].items()}
    p, q, base = c.p[j], twin(c.p[j]), c.blocks[-1]
    first, second = p.choose(era=era, files={k: files[k] for k in h[:net.f + 1]}), q.choose(era=era, files={k: files[k] for k in [h[0], *net.C]})
    assert c.final(block(choices=[(era, first)])) and c.final(block(regs=[(era, p.register(era=era, files=files))]))
    c.windows(era)
    assert not e or c.ends(e)
    c.note(z := c.child(block(choices=[(era, second)]), base))
    stands = None if lag is None else (0, -1, c.blocks[base["height"] + lag])
    if how == "halt":
        c.start(e + 1, stands=stands), c.start(e + 2), [c.pairs(x) for x in c.p.values()]
        return not c.honest(c.child(block()))
    votes = c.votes(era, epoch=e, who=h[:net.f], cheat=False)
    c.start(e + 1, stands=stands)
    if not (out := c.op.hand(stands=0)):
        return False
    q.resume(**c.order(out[1], out[0]), below=[z] if H(out[0]) == H(z) else c.blocks[q.disk["at"]:]), q.register(era=era, files=files)
    pts = {k + 1: files[k] for k in net.C} | {k + 1: x for (r, i, k), x in net.shown.items() if (r, i) == (root, j)}
    return len(pts) > net.f and c.ahead(era, {i: v["token"] for i, v in votes.items()} | {j: c.from_share(era, j, at_zero(dict(sorted(pts.items())[:net.f + 1])), e)}, e)


def forged_era(net, N):
    """All have left an era, and its vote keys fall. They finalize blocks in its last epoch that fix a third era for the epoch in progress, with root and keys. f + 1 parties nullify view 0 under both eras."""
    c, old = new(net, N)
    g = net.good
    c.enlist(*net.listing())
    era = c.era()
    c.keys(era), c.windows(era)
    assert c.ends()
    one = c.p[g[-1]].read(**c.cert(c.votes(era, 0, 1, b"", LEAD, g[:net.f + 1]), c.with_cheaters()))
    c.enlist(*net.listing())
    c.epoch, c.forged = LEAD - 1, True
    if (era := c.era(LEAD)) not in c.p[g[0]].disk["eras"]:
        return False
    c.keys(era), c.windows(era)
    return len({one, c.p[g[-1]].read(**c.cert(c.votes(era, 0, 1, b"", LEAD, g[:net.f + 1]), c.with_cheaters()))} - {None, HOLD}) > 1


def old_notarization(net, N):
    """All have left an era, its vote keys fall, and the new epoch halts. Cheaters show a notarization of the ended epoch on a block that fixes their own list."""
    c, old = new(net, N)
    c.enlist(*net.listing())
    c.keys(c.era())
    assert c.ends()
    sec, pub = net.listing()
    d = pub | dict(chain=c.name, first=LEAD + 1, version=1)
    assert c.start(LEAD + 1, shown=dict(epoch=LEAD - 1, view=10**6, block=c.child(block(era=d))))
    eras = list(c.p[net.good[0]].disk["eras"].values())
    return bool(Client(net, eras, LEAD + 1).take(epoch=LEAD + 1, view=0, block=BLK, seed=H("any seed"), votes=sorted(signs(c, era_name(net, d), range(N), H("any seed"), LEAD + 1, sec=sec).items())))


def past_last(net, N, how):
    """Blocks above a last block get votes in its epoch, up to one that fixes an era. One node takes them all on one finalization, and the others take the last block alone."""
    c, old = new(net, N)
    g, before = net.good, (c.sec, c.pub)
    c.enlist(*net.listing())
    d = c.plan(LEAD)
    c.enlist(*before)
    assert c.pad()
    chain = []
    for b in [block()] * (LEN + 1) + [block(era=d)]:
        chain.append(c.child(b, chain[-1] if chain else None))
        if not c.passes(chain[-1], who=None if how == "held" else g[net.f:] if chain[1:] else g[:net.f + 1]):
            return False
        if how == "unheld" and not chain[1:]:      # f + 1 voters hold the last block, and one of them restarts
            c.p[g[net.f]].restart()
        [p.noted(epoch=0, digest=H(chain[-1])) for p in c.p.values()]
    c.p[g[0]].see(at=len(c.blocks), epoch=0, block=chain[-1], kind="final", below=chain[:-1])
    c.commit(chain[0], g[1:])
    assert c.ends(1, g[1:])
    return c.split(c.cert(c.votes(old, 0, 1, b"", LEAD, g[1:]), c.with_cheaters(but=g[:1])))


def bad_era(net, N, how):
    """A block fixes an era that starts at once, a list of cheaters, or a list with a key that the session refuses."""
    c, old = new(net, N)
    dsc, (sec, pub) = c.dsc, net.listing()
    if how == "own list":
        d = pub | dict(chain=c.name, first=LEAD, version=1)
        return c.final(block(era=d)) and bool(Client(net, [dsc, d], LEAD).take(epoch=LEAD, view=0, block=BLK, seed=H("any seed"), votes=sorted(signs(c, era_name(net, d), range(N), H("any seed"), LEAD, sec=sec).items())))
    if how == "malformed":
        pub["keys"] = tuple(k[:5] if i == net.C[0] else k for i, k in enumerate(pub["keys"]))
    c.enlist(sec, pub)
    if how == "at once":
        return c.pad() and bool(era := c.era(1)) and keyless(c, era, 1)
    if how == "began":      # a start in the epoch before the era, near a multiple of the length
        era = c.era()
        return c.pad() and c.start(1) and c.final(block()) and keyless(c, era, LEAD)
    if how == "short":      # leaders write heights that make their blocks last
        era = c.era()
        return all(c.final(block(height=k * LEN - 1)) for k in (1, 2)) and keyless(c, era, LEAD)
    return bool(era := c.era()) and not any(p.sign_root(era=era, attempt=0, record={}) for p in c.p.values())


def again(net, N):
    """A last block names a root of an ended era, whose signers serve its record no more. Cheaters hand it to f + 1 voters. The block is notarized and proposed again, and lacks T honest votes."""
    c, old = new(net, N)
    some, rest = net.good[:net.f + 1], net.good[net.f + 1:]
    root, record = c.session(old, 1, who=some)
    c.enlist(*net.listing())
    c.keys(c.era())
    assert c.ends() and c.pad()
    b = c.child(block(roots=[(old, 1, root, c.proof[root])]))
    assert c.passes(b, {root: (record,)}, some)
    [p.noted(epoch=LEAD, digest=H(b)) for p in c.p.values()]
    return c.honest(b, {root: (record,)}, some) + c.honest(b, {root: (x,) for p in c.p.values() for x in [p.serve_record(root=root)] if x}, rest) < net.T


def parent_lost(net, N, how):
    """A block goes to f + 1 honest voters and is notarized. Its child lacks T honest votes, after all have asked for the block."""
    c, era = new(net, N)
    x = c.child(block())
    assert c.passes(x, who=net.good[:net.f + 1])
    [p.restart() for p in c.p.values() if how == "restart"]
    [p.noted(epoch=0, digest=H(x), **(dict(block=b) if b else {})) for p in c.p.values() for q in c.p.values() for b in [q.serve_block(digest=H(x))] if not p.serve_block(digest=H(x)) or p is q]
    return c.honest(c.child(block(), x)) < net.T


def missed_pair(net, N):
    """A node is down at a start, and a block of the new epoch reaches it before the pair. With silent cheaters no quorum is left."""
    c, era = new(net, N)
    p, named = c.p[net.good[0]], c.blocks[-1]
    assert c.start(1, to=net.good[1:]) and c.final(block())
    p.resume(**c.order(1, named)), c.catch(p)
    return len(c.votes(era, 0, 1, b"", 1, cheat=False)) < net.T


def passed_over(net, N):
    """A node is down at two starts, and then gets pairs from its operator. The others made a certificate between the starts."""
    c, era = new(net, N)
    p, rest = c.p.pop(net.good[0]), net.good[1:]
    assert c.start(1) and c.final(block())
    cert = c.cert(c.votes(era, 0, 1, b"", 1), c.with_cheaters(but=net.good[:1]))
    assert c.start(2)
    c.p[p.name] = p
    assert c.pairs(p)
    return c.split(cert)


def low_pair(net, N):
    """The operators take a last block, repeat their step, and name the epoch in which they then stand. Then they name a higher one."""
    c, era = new(net, N)
    assert c.pad() and c.note(c.child(block()))
    c.start(1), c.start(2), [c.pairs(p) for p in c.p.values()]
    return not c.votes(era, 0, 1, b"", 2, cheat=False)


def jumped(net, N):
    """A message starts f + 1 honest parties in epoch 1 while the chain stands in epoch 0."""
    c, era = new(net, N)
    if not all([c.p[i].resume(**c.order(1) | dict(sig=bytes(32))) for i in net.good[:net.f + 1]]):
        return False
    return len(c.votes(era, 0, 1, b"")) < net.T


def other_place(net, N):
    """Cheaters list copies of the lasting keys of f honest parties at lower places, and keep silent. No honest assembler gets a certificate."""
    c = Chain(net.open(N, range(N // 3)))
    for x, i in zip(net.C, net.good):
        c.pub["keys"], c.sec["sk"] = (tuple(v[i] if k == x else y for k, y in enumerate(v)) for v in (c.pub["keys"], c.sec["sk"]))
    c.enlist(c.sec, c.pub)
    era = c.era()
    sid = H("sid", era, 0, c.pub["keys"])
    record = net.session(sid)[0]
    root = H("root", record)
    c.proof[root] = {p.name: p.sign_root(era=era, attempt=0, record=record) for p in c.p.values()}
    assert c.name_root(era, 0, root, record) and c.final(block(regs=[(era, p.register(era=era, files={})) for p in c.p.values()]))
    [c.cast(p.send(era=era, label=L0), helped=()) for p in c.p.values()]
    votes = [p.vote(kind=1, epoch=0, view=0, block=b"") for p in c.p.values()]
    return not any(p.assemble(kind=1, epoch=0, view=0, block=b"", votes=votes) for p in c.p.values())


def stale_key(net, N):
    """A second era on the same list. A node files keys by place alone."""
    c, old = new(net, N)
    era = c.era()
    c.keys(era), c.windows(era)
    assert c.ends()
    votes = c.votes(era, epoch=LEAD)
    c.settle()
    return len(votes) == N and not any(isinstance(p.read(**c.cert(votes, S)), bytes) for p in c.p.values() for S in combinations(range(N), net.T))


def late_read(net, N, how):
    """Beyond the model: an honest member that never came to sign the root is read after its first vote, on a view, to finalize or on a block (later: in a second era). The play asks for the key from its points of the pads and those of the cheaters."""
    c = Chain(net.open(N))
    if how == "later":
        c.open(), c.enlist(*net.listing())
    era, p = c.era(), c.p[net.good[0]]
    assert c.name_root(era, 0, *c.session(era, who=net.good[1:])) and c.final(block(regs=[(era, c.reg(era, i)) for i in range(N)]))
    c.windows(era)
    assert (how != "later" or c.ends()) and era in p.points
    if how == "view":
        assert p.vote(kind=0, epoch=0, view=0, block=BLK)
    elif how == "finalize":
        assert isinstance(p.read(**c.cert(c.votes(era, who=net.good[1:]), c.with_cheaters(but=net.good[:1]))), bytes) and p.finalize(epoch=0, view=0, block=BLK)
    else:
        assert p.vote_block(block=c.child(block()), data={})
    pts = {i + 1: x for i, x in c.points.items()} | {i + 1: c.p[i].points[era] for i in net.good[:1] if era in c.p[i].points}
    return len(pts) > net.f and net.truth(at_zero(pts), era, 0, 3) == c.truth(era, 0, 3)


def damaged(net, N):
    """A fault changes the share on a disk after its window is delivered."""
    c, era = new(net, N)
    p = c.p[net.good[0]]
    p.disk["share"][era] += 1
    return bool(v := p.vote(kind=0, epoch=0, view=0, block=BLK)) and c.p[net.good[1]].check(**v) is False and c.named()


def more_windows(net, N, how, count=3):
    """f + 1 honest parties each send two or three windows for one label: copies on other builds, copies with fresh coins, or restarts with a fault in a coin. The seeds of all views of the label show before any vote.
    Two windows need P^2 far below Q, as at the built sizes, so these plays take a larger digit unit."""
    c = Chain(net.open(N, gap=2**24 if count == 3 else 2**44))
    era = c.era()
    c.keys(era)
    got = {}
    for i in net.good[:net.f + 1]:
        ms = [twin(c.p[i], build).send(era=era, label=L0) for build in ((2, 3) if how == "build" else (1, 1))[:count - 1]] if how != "fault" else []
        ms.append(c.p[i].send(era=era, label=L0))
        for _ in range((count - 1) * (how == "fault")):
            c.p[i].restart()
            c.p[i].fault = "coin"
            ms.append(c.p[i].send(era=era, label=L0))
        c.win[era, i, L0], got[i] = ms[-1]["window"], [(eliminate if count == 3 else reduce_two)(net, ms, p) for p in range(VIEWS)]
    [c.cast(c.cheat(era, i)) for i in net.C]
    return all(all(x) for x in got.values()) and all(c.ahead(era, {i: x[p] for i, x in got.items()}, *view_at(L0, p)) for p in range(VIEWS))


def keyed(net, N):
    c = Chain(net.open(N))
    era = c.era()
    c.keys(era)
    return c, era, net.C[0], net.good


def silence(net, N, how):
    """The network tries to fill the slot of an honest party with junk, or a fault spoils its window."""
    c, era, x, g = keyed(net, N)
    i, p = g[0], c.p[g[0]]
    c.windows(era, skip=(i,))
    junk = c.cheat(era, x) | dict(sender=i, kd=p.disk["key"][era, i])
    slot, dg = c.slot(junk)
    if how == "fault":
        p.fault = "digit"
        m, p.fault = p.send(era=era, label=L0), None
        m and c.cast(m)
    elif how in ("unsigned", "context"):
        c.cast(junk | dict(sig=p.attest(era=era, digest=dg) if how == "context" else junk["sig"]), g[1:])
    elif how == "slot":      # honest words on the window of x, shown for the slot of i
        c.spread([w | dict(slot=slot) for w in c.stored((era, x, L0))], g)
    elif how == "forged":
        c.spread([c.says(x, "ready", slot, dg) | dict(place=k) for k in range(N)], g)
    elif how == "repeat":
        [q.hear(**c.says(x, "ready", slot, dg)) for q in c.p.values() for _ in range(net.T)]
    elif how == "missed":      # one honest node is down when the window comes, and cheaters are silent
        c.cast(p.send(era=era, label=L0), g[:-1], helped=())
    elif how == "one ready":
        c.spread([c.says(x, "ready", slot, dg)], g)
    elif how == "bytes":      # p's window reaches T - f parties, and a cheater serves other bytes to the rest
        some = g[:net.T - net.f]
        c.cast(p.send(era=era, label=L0), some, hear=g)
        [c.p[k].take(slot=slot, window=junk["window"]) for k in g if k not in some]
        return c.split(c.cert(c.votes(era), sorted({i, *g[-net.T + 1:]})[:net.T]))
    return c.silenced(era, i)


def two_windows(net, N, how):
    """A cheater has two valid windows with other tokens. One honest node takes a certificate that names the first, and another never does."""
    c, era, x, g = keyed(net, N)
    f, T = net.f, net.T
    c.windows(era, skip=(x,))
    one, two = c.cheat(era, x), c.cheat(era, x, how="down")
    a, b = g[:T - f], g[T - f:]
    if how in ("twice", "forgets"):      # one party of the first group echoes both
        c.cast(one, a)
        if how == "forgets":
            c.p[a[-1]].restart()
        c.cast(two, b + a[-1:], hear=b)
    elif how == "few echoes":
        c.cast(one, g[:1], hear=a), c.cast(two, g[-1:], hear=b)
    elif how == "kind":      # echoes are shown as readies
        w1, w2 = [c.p[k].echo(**one) for k in g[:f]], [c.p[k].echo(**two) for k in g[f:]]
        c.spread([w | dict(kind="ready") for w in w2] + [c.says(k, "ready", *c.slot(two)) for k in net.C], g[-1:])
        c.spread([w | dict(kind="ready") for w in w1] + [c.says(k, "ready", *c.slot(one)) for k in net.C], g[:-1])
        c.spread([w | dict(kind="ready") for w in w1] + [c.says(k, "ready", *c.slot(one)) for k in net.C] + [w for w in c.stored(c.slot(one)[0], g[:-1]) if w["kind"] == "ready"], g[:1])
    elif how == "few readies":      # only g[0] hears T echoes and the readies of cheaters
        c.cast(one, a, hear=g[:1])
        [c.p[k].echo(**two) for k in b]
    elif how == "lost ready":      # g[0] delivers, the honest parties restart, and cheaters fall silent
        words = c.cast(one, a, helped=("echo",))
        c.spread(words + [c.says(k, "ready", *c.slot(one)) for k in net.C], g[:1])
        [c.p[k].echo(**two) for k in b], [p.restart() for p in c.p.values()]
    elif how == "lost bytes":
        c.cast(one, a, hear=g)
        [p.restart() for p in c.p.values()]
    elif how == "signed":
        [c.p[k].echo(**one) for k in a], [c.p[k].echo(**two) for k in b]
        c.spread(c.stored(c.slot(one)[0]) + [c.says(k, w, *c.slot(one)) for k in net.C for w in ("echo", "ready")], g)
    c.win[era, x, L0] = one["window"]
    return c.split(c.cert(c.votes(era), c.with_cheaters()))


def copied_words(net):
    """Among seven, one cheater lists a copy of an honest lasting key. Honest words are shown at its place, beside the words of the other cheater on two windows."""
    c = Chain(net.open(7))
    (x, y), g = net.C, net.good
    c.pub["keys"] = tuple(c.pub["keys"][g[0]] if i == y else k for i, k in enumerate(c.pub["keys"]))
    era = c.era()
    sid = H("sid", era, 0, c.pub["keys"])
    record = net.session(sid)[0]
    root = H("root", record)
    c.proof[root] = {i: p.sign_root(era=era, attempt=0, record=record) for i, p in c.p.items()}
    assert c.name_root(era, 0, root, record) and c.final(block(regs=[(era, c.reg(era, i)) for i in (*g, x)]))
    [c.cast(p.send(era=era, label=L0), helped=()) for p in c.p.values()]
    one, two = c.cheat(era, x), c.cheat(era, x, how="down")
    for m, to in ((two, g[3:]), (one, g[:3])):
        words = c.cast(m, to, helped=()) + [c.says(x, k, *c.slot(m)) for k in ("echo", "ready")]
        words = c.spread(words + [w | dict(place=y) for w in words if w["place"] == g[0]], to[:1])
    votes = c.votes(era, cheat=False) | {x: c.false_vote(era, x, 0, 0, 0, BLK, c.token(era, x, 0, 0))}
    return c.split(c.cert(votes, sorted({x, *g[:4]})))


def other_share(net, N, how):
    """A cheater proves rows under a key for another share, and signs the digest with this key or with its final one."""
    c, era, x, g = keyed(net, N)
    c.windows(era, skip=(x,))
    final = c.p[g[0]].disk["key"][era, x] if how == "final" else None
    c.cast(c.cheat(era, x, how="honest", share=7, named=final), named=final)
    c.settle()
    return c.wrong(era, c.p[g[0]].read(**c.cert(c.votes(era), c.with_cheaters())))


def lags(net, N, how):
    """One node lacks final keys, or rows, when a window, a vote or a certificate comes, or all but the sender lack its key."""
    c = Chain(net.open(N))
    era, g = c.era(), net.good
    p, rest = c.p[g[0]], g[1:]
    if how in ("window", "echo"):
        root, record = c.session(era)
        c.name_root(era, 0, root, record)
        assert c.final(block(regs=[(era, c.reg(era, i)) for i in range(N)]), rest if how == "window" else g[:1])
        if how == "echo":      # here the others lag, and cheaters are silent
            c.cast(p.send(era=era, label=L0), helped=())
            return c.silenced(era, p.name)
        [c.cast(c.p[i].send(era=era, label=L0) if i in c.p else c.cheat(era, i), rest, hear=g) for i in range(N) if i != p.name]
        [p.take(slot=slot, **x) for slot, dg in p.lacks() for q in c.p.values() for x in [q.serve(digest=dg)] if x]      # the bytes come before the keys
        return c.split(c.cert(c.votes(era, who=rest), c.with_cheaters(but=g[:1])))
    c.keys(era), c.windows(era, skip=g[:1], to=rest)
    votes = c.votes(era, who=rest)
    cert = c.cert(votes, c.with_cheaters(but=g[:1]))
    if how == "vote":
        return p.check(**votes[g[1]]) is False and c.named()
    if how == "seed":
        return c.wrong(era, p.read(**cert, seed=H("any seed")))
    if how == "cert":
        p.read(**cert)
    return c.split(cert)


def early(net, N, how):
    """A leader asks for votes on view 1 while all stand in view 0, at once or after a certificate that fails."""
    c, era = new(net, N)
    if how == "junk":
        [p.read(kind=1, epoch=0, view=0, block=b"", signers=tuple(range(net.T)), tokens=((1, 2),) * net.T, sigs=(bytes(32),) * net.T) for p in c.p.values()]
    votes = c.votes(era, 1, cheat=False)
    c.cast_votes = {}
    return len(votes) > net.f and c.ahead(era, {i: v["token"] for i, v in votes.items()}, 0, 1)


def left(net, N, how):
    """Cheaters help all honest nodes but one into the second own label of the epoch, and fall silent. The last node is down while the earlier certificates are sent, or it gets them all."""
    c, era = new(net, N)
    rest, view = net.good[1:], B0 + VIEWS
    c.windows(era, (1, 0, 0)), c.windows(era, (1, 0, 1), skip=net.good[:1], to=rest)
    for u in range(view + 1):
        cert = c.cert(c.votes(era, u, 1, b"", who=rest), c.with_cheaters(but=net.good[:1]))
        [c.p[i].read(**cert) for i in (rest if how == "down" else net.good)]
    c.p[net.good[0]].read(**cert)
    return c.split(cert)


def signed_anew(c, era, v):
    """A cheater signs its changed vote, if the string has a form for it."""
    try:
        return c.false_vote(era, v["place"], v["kind"], v["epoch"], v["view"], v["block"], v["token"])
    except Refused:
        return v


def moved(net, N, how):
    """A relay changes one field of an honest vote. An honest place is named, or a block that no honest party voted on is notarized."""
    c = Chain(net.open(N))
    x, g = net.C[0], net.good
    if how == "place":      # the cheater lists the vote key of an honest party
        c.pub["votes"] = tuple(c.pub["votes"][g[0]] if i == x else k for i, k in enumerate(c.pub["votes"]))
    era = c.open()
    votes, p = c.votes(era, kind=int(how in ("kind", "tokens")), blk=b"" if how in ("kind", "tokens") else BLK), c.p[g[-1]]
    v = votes[g[0]]
    if how in ("block", "tokens", "kind"):
        change = dict(kind=0, block=b"" if how == "kind" else OTHER)
        votes = {i: w | change if i in c.p else signed_anew(c, era, w | change) for i, w in votes.items()}
        return isinstance(p.read(**c.cert(votes, c.with_cheaters())), bytes)
    if how == "era":      # the same keys serve a second chain
        c = Chain(net, "b", (c.sec, c.pub))
        c.open()
        p = c.p[g[-1]]
    if how == "epoch":
        assert c.ends(1)
    p.check(**v | {"era": {}, "epoch": dict(epoch=1), "view": dict(view=1), "place": dict(place=x), "token": dict(token=(1, 2)), "unsigned": dict(token=(1, 2), sig=bytes(32))}[how])
    return c.named()


def spoiled(net, N):
    """A cheater votes validly on another block. Each honest assembler makes a certificate that no node takes."""
    c, era = new(net, N)
    x = net.C[0]
    votes = c.votes(era) | {x: c.false_vote(era, x, 0, 0, 0, OTHER, c.token(era, x, 0, 0))}
    certs = [p.assemble(kind=0, epoch=0, view=0, block=BLK, votes=list(votes.values())) for p in c.p.values()]
    return x < net.T and not any(k and isinstance(p.read(**k), bytes) for k in certs for p in c.p.values())


def finals(c, era, who, view=0, seed=None, epoch=0): return {i: x for i in who for x in [c.p[i].finalize(epoch=epoch, view=view, block=BLK, **({} if seed is None else dict(seed=seed)))] if x}
def signs(c, era, who, seed, epoch=0, view=0, blk=BLK, sec=None): return {i: c.net.sign((sec or c.sec)["vs"][i], string(c.net, "final", 2, era, epoch, view, blk, seed=seed)) for i in who}


def client(net, N, how):
    """A client takes a false seed, or a true seed on a block that has no finalization."""
    c, era = new(net, N)
    cert, bad, g = c.cert(c.votes(era), c.with_cheaters()), H("any seed"), net.good
    [p.read(**cert) for p in c.p.values()]
    ask, more = dict(epoch=0, view=0, block=BLK, seed=bad), {}
    if how == "told":
        votes = {i: s for i, (_, s) in finals(c, era, g, seed=bad).items()} | signs(c, era, net.C, bad)
    elif how in ("count", "repeat", "unsigned", "list"):
        sec, pub = net.listing()
        votes = {"count": signs(c, era, (*net.C, g[0]), bad), "repeat": signs(c, era, net.C, bad), "unsigned": {i: bytes(32) for i in range(N)}, "list": signs(c, era, range(N), bad, sec=sec)}[how]
        more = dict(keys=pub["votes"]) if how == "list" else {}
    else:      # true finalize votes, shown for another field
        true = c.truth(era)
        votes = {i: s for i, (_, s) in finals(c, era, g).items()}
        ask |= dict(seed=true) | {"seed": dict(seed=bad), "view": dict(view=1), "epoch": dict(epoch=1), "block": dict(block=OTHER), "era": {}, "kind": {}}[how]
        if how == "era":
            c = Chain(net, "b", (c.sec, c.pub))
            era = c.open()
        if how == "kind":      # notarize votes in place of finalize votes
            votes, ask = dict(zip(cert["signers"], cert["sigs"])), ask | dict(seed=bad)
    votes = sorted(votes.items()) * (net.T if how == "repeat" else 1)
    out = Client(net, [c.dsc], 1).take(**ask, votes=votes, **more)
    return bool(out) and (how == "block" or out != c.truth(era, ask["epoch"], ask["view"]))


def planted(net, N, low, at=0, cheat="up"):
    """A key whose value has this low digit at one coefficient of component 0. Gives the chain, the era and all votes on view 0."""
    c = Chain(net.open(N))
    era = c.era()
    net.steer[era, L0] = {(0, at): low}
    c.keys(era), c.windows(era, cheat=cheat)
    return c, era, c.votes(era)


def by_seed(c, votes):
    """One certificate for each seed that some set gives."""
    n, p = c.net, twin(c.p[c.net.good[0]])
    return {p.read(**k): k for S in combinations(range(n.N), n.T) for k in [c.cert(votes, S)]}


def zone(net, N):
    """A planted key on which two sets give two seeds."""
    return next(x for low in range(40) for x in [planted(net, N, (low + 1) // 2 * (-1) ** low)] if len(by_seed(x[0], x[2])) > 1)


def two_finals(net, N, how):
    """In the zone, honest parties see a second seed after their finalize vote. Two clients take two seeds."""
    c, era, votes = zone(net, N)
    took = set()
    certs = dict(list(by_seed(c, votes).items())[:2])
    for seed, cert in certs.items():
        [p.read(**cert) for p in c.p.values()]
        got = {i: s for i, (_, s) in finals(c, era, net.good).items()} | signs(c, era, net.C, seed)
        took.add(Client(net, [c.dsc]).take(epoch=0, view=0, block=BLK, seed=seed, votes=sorted(got.items())))
        if how == "expired":      # all accept the other certificates, and five epochs pass
            [p.read(**k) for p in c.p.values() for x, k in certs.items() if x != seed]
            assert c.ends(5)
            [p.expire() for p in c.p.values()]
            how = "done"
        if how == "restart":
            [p.restart() for p in c.p.values()]
    return len(took - {None}) > 1


def missed(net, N, how):
    """Two sets give two seeds, and a node reads no flag."""
    for low in (0, 1, -1, 2, -2, 3, -3) if how != "margin" else range(bound(N) // 8, bound(N), max(1, bound(N) // 16)):
        c, era, votes = planted(net, N, low, 3 if how == "last" else 0, "down" if how == "margin" else "up")
        if len(by_seed(c, votes)) < 2:
            continue
        x, p, S = net.C[0], c.p[net.good[0]], c.with_cheaters()
        ask = [dict(parties=S, data={})]
        if how in ("margin", "bound", "last"):
            ask = [dict(parties=R, data={}, **(dict(gamma=0) if how == "bound" else {})) for R in combinations(range(N), net.T)]
        elif how in ("short", "repeat"):
            ask = [dict(parties=R[:-1] if how == "short" else R[:1] + R[:-1], data={}) for R in combinations(range(N), net.T)]
        elif how == "rows":      # a node that lacks the window of x is handed other low digits
            p = twin(p)
            del p.disk["col"][era, x, L0]
            ask = [dict(parties=S, data={x: c.cheat(era, x, how="false")["window"]["low"]})]
        if any(out is not None and 0 not in out for a in ask for out in [p.flag(era=era, label=L0, **a)]):
            return True
    return False


def apart(net, N, how):
    """Near twice the bound, sets differ on the flag. Two honest nodes act apart, or all act on no flag inside the zone, or wait for good."""
    g = bound(N)
    if how in ("short", "repeat", "rows"):
        c, era, votes = zone(net, N)
        S = tuple(c.with_cheaters())
        if how == "rows":      # the set names a cheater with no window under this label
            [c.cast(p.send(era=era, label=(0, 0, 1))) for p in c.p.values()]
            return c.final(block(sets=[dict(era=era, label=(0, 0, 1), parties=S)]), data={x: c.win[era, x, L0]["low"] for x in net.C}) and all(p.act(era=era, label=(0, 0, 1)) == HOLD for p in c.p.values())
        return len(by_seed(c, votes)) > 1 and c.final(block(sets=[dict(era=era, label=L0, parties=S[:-1] if how == "short" else S[:1] + S[:-1])])) and all(p.act(era=era, label=L0) == [] for p in c.p.values())
    for low in range(2 * g - g // 4, 2 * g + g // 4, max(1, g // 40)):
        c, era, votes = planted(net, N, low)
        p, q = (c.p[i] for i in net.good[:2])
        by = {tuple(p.flag(era=era, label=L0, parties=S, data={})): S for S in combinations(range(N), net.T)}
        if len(by) > 1:
            one, two = list(by.values())[:2]
            if how == "differ":
                return True
            assert c.final(block(sets=[dict(era=era, label=L0, parties=one)]))
            first = p.act(era=era, label=L0)
            assert c.final(block(sets=[dict(era=era, label=L0, parties=two)]))
            return q.act(era=era, label=L0, **(dict(parties=two) if how == "own" else {})) != first
    return False


def honest(N, late):
    def run(net):
        """Two eras with other lists, shared and own labels, late parties, restarts, copies, a node that lags, a start after a halt, a named set, cheaters with valid rows at the ends of the range, and a client."""
        c, ok, views = Chain(net.open(N)), True, 0
        for first in (0, LEAD):
            if first:
                c.enlist(*net.listing())
            era, j = c.era(), net.good[0]
            c.keys(era, late=(j,) * late)
            if late:
                files = {h: x for (i, h), x in c.files[c.root[era]].items()}
                assert c.final(block(choices=[(era, c.p[j].choose(era=era, files=files))]))
                c.p[j].restart()
                assert c.final(block(regs=[(era, c.p[j].register(era=era, files={}))]))
            for label in (L0, (1, first, 0)):
                q = twin(c.p[j])
                c.windows(era, label, ("up", "down")[first > 0], net.good[-1:], net.good[:-1])
                ok &= q.send(era=era, label=label)["sig"] == c.p[j].send(era=era, label=label)["sig"]
                c.cast(c.p[net.good[-1]].send(era=era, label=label), helped=())
            [p.restart() for p in c.p.values()], c.settle()
            ok &= c.final(block(sets=[dict(era=era, label=L0, parties=tuple(c.with_cheaters()))])) and {tuple(p.act(era=era, label=L0)) for p in c.p.values()} == {()}
            if first:      # epoch 0 ends in its last block, and epoch 1 at a start after a halt
                up = c.ends(1) and c.child(block(nonce=1))
                ok &= c.note(up) and c.passes(c.child(block(), up)) and c.start(first) and c.final(block())
            for view in range(B0 + 3):
                votes = c.votes(era, view, view % 2, b"" if view % 2 else BLK, first)
                certs = [c.cert(votes, S) for S in combinations(range(N), net.T)] + [p.assemble(**{k: votes[0][k] for k in ("kind", "epoch", "view", "block")}, votes=list(votes.values())) for p in c.p.values()]
                ok &= {p.read(**k) for p in c.p.values() for k in certs} == {c.truth(era, first, view)}
                if not view % 2:
                    got = finals(c, era, net.good, view, epoch=first)
                    ok &= Client(net, [c.dsc], first).take(epoch=first, view=view, block=BLK, seed=c.truth(era, first, view), votes=sorted((i, s) for i, (_, s) in got.items())) == c.truth(era, first, view)
                views += 1
        return ok and not c.named()
    return run


def late_pair(N):
    def run(net):
        """A halt is given up after one word, and the place votes again in the next epoch. Then it misses the pair of one start, answers at the next halt, restarts and takes both pairs. It votes after the second one."""
        c, era = new(net, N)
        p, rest = c.p[net.good[0]], net.good[1:]
        ok = bool(p.stop(**c.halt(0))) and c.ends(1) and c.honest(c.child(block())) == net.T and c.start(2, to=rest) and c.final(block(), rest)
        ok &= c.start(3, between=lambda: not p.restart() and c.pairs(p) and not c.votes(era, 0, 1, b"", 2, cheat=False), to=rest) and c.pairs(p) and c.honest(c.child(block())) == net.T
        votes = c.votes(era, 0, 1, b"", 3, cheat=False)
        return ok and {q.read(**c.cert(votes, net.good)) for q in c.p.values()} == {c.truth(era, 3)}
    return run


def rates(N, keys=60):
    """On a small digit unit: components, those in the zone, those with two seeds, those that each set flags, and those that some set flags."""
    count = dict(all=0, zone=0, two=0, each=0, some=0, missed=0, far=0)
    for k in range(keys):
        net = World(k).open(N, gap=16)
        c = Chain(net)
        era = c.era()
        c.keys(era), c.windows(era, cheat=("up", "down")[k % 2])
        p, sets = c.p[net.good[0]], list(combinations(range(N), net.T))
        flags, low = [p.flag(era=era, label=L0, parties=S, data={}) for S in sets], len(GROUP[N]) * net.coefficients(c.key[era], era, L0)[0] % net.Q % net.G
        for j in range(J):
            zone, lows = any(near(low[j], net.G, bound(N))), lambda S: [c.win[era, i, L0]["low"] for i in S]
            tok = {i: c.token(era, i, *view_at(L0, 2 * j)) if i in net.C else c.from_share(era, i, c.share(era, i), *view_at(L0, 2 * j)) for i in range(N)}
            two = len({net.value(era, N, *view_at(L0, 2 * j), S, [tok[i] for i in S], lows(S)) for S in sets}) > 1
            for name, x in dict(all=1, zone=zone, two=two, each=all(j in y for y in flags), some=any(j in y for y in flags), missed=(zone or two) and not all(j in y for y in flags) or two and not zone,
                                far=any(j in y for y in flags) and not any(near(low[j], net.G, 3 * bound(N)))).items():
                count[name] += bool(x)
    return count


def no_finality(N, seed):
    """All rules hold. In both views of a block in the zone the cheaters hand honest parties other seeds and keep their finalize votes."""
    net, out = World(seed), []
    c, era, votes = zone(net, N)
    for view in (0, 1):
        votes = votes if view == 0 else c.votes(era, 1)
        certs = list(by_seed(c, votes).values())
        [c.p[i].read(**certs[k % len(certs)]) for k, i in enumerate(net.good)]
        seeds = [s for s, _ in finals(c, era, net.good, view).values()]
        out.append(len(certs) > 1 and max(seeds.count(s) for s in seeds) < net.T)
    return all(out)


def leaked(N, count):
    """All rules hold. So many honest vote keys leak after the view."""
    net = World(3)
    c, era = new(net, N)
    return Client(net, [c.dsc]).take(epoch=0, view=0, block=BLK, seed=H("any seed"), votes=sorted(signs(c, era, (*net.C, *net.good[:count]), H("any seed")).items())) is not None


def leaked_in_zone(N):
    """All rules hold. In the zone, f honest vote keys have leaked, and two other honest parties sign two seeds."""
    net, took = World(4), set()
    c, era, votes = zone(net, N)
    for k, (seed, cert) in zip(net.good[net.f:], list(by_seed(c, votes).items())[:2]):
        c.p[k].read(**cert)
        got = {i: s for i, (_, s) in finals(c, era, [k]).items()} | signs(c, era, (*net.C, *net.good[:net.f]), seed)
        took.add(Client(net, [c.dsc]).take(epoch=0, view=0, block=BLK, seed=seed, votes=sorted(got.items())))
    return len(took - {None}) > 1


def held_back(N):
    """All rules hold. The network holds one honest registration back until the era has begun, and cheaters fall silent. The block that holds it lacks T votes, also after a start."""
    net = World(5)
    c, old = new(net, N)
    c.enlist(*net.listing())
    era, j = c.era(), net.good[0]
    c.keys(era, skip=(j,)), c.windows(era, skip=(j,))
    late = block(regs=[(era, c.reg(era, j))])
    return c.honest(c.child(late)) == net.T and c.ends() and c.honest(c.child(late)) < net.T and c.start(LEAD + 1) and c.honest(c.child(late)) < net.T


def at(play, *a, sizes=(4, 7, 4, 7)): return [lambda net, N=N: play(net, N, *a) for N in sizes]


TABLE = (
    ("name chain", "the name covers the chain: seeds ahead", at(replayed, "chain")), ("name first", "the name covers the first epoch, with f shares of the ended era read: a seed on one honest vote", at(replayed, "first")),
    ("list", "vote keys come from the chain: a false notarization", at(copied, "list")), ("size", "the size comes from the list: a false seed", at(copied, "size", sizes=(7, 7))),
    ("name list", "the name covers the list, on a fork under one name: seeds ahead", at(replayed, "list")), ("own chain", "the name of the chain is the own one: seeds ahead", at(replayed, "field")),
    ("parent, store block", "a voter holds the parent, and stores blocks: two verdicts", at(past_last, "unheld")), ("child of last", "no child of a last block: two verdicts", at(past_last, "held")),
    ("height", "the height is formed: no honest vote", at(bad_era, "short")), ("block epoch", "a finalization of the own epoch, after old keys fell: two seeds", at(forged_era)),
    ("parent epoch", "the parent is final or of this epoch, after old keys and shares fell: a client takes a seed of cheaters", at(old_parent)),
    ("last final", "a final parent of an ended epoch is the last one: no start follows a halt", at(old_child, "halt")), ("last final, pair links", "the same, with the links of a pair at the operators: a seed on f honest votes", at(old_child, "copy")),
    ("proposed again", "a block that is proposed again takes no test: it lacks T votes", at(again)),
    ("planned", "the list of the rule: a client takes a seed of cheaters", at(bad_era, "own list")), ("well formed", "well-formed keys: no key", at(bad_era, "malformed")),
    ("first epoch", "the first epoch is formed: no honest vote", at(too_late)), ("first epoch", "the same, in a last block", at(bad_era, "at once")),
    ("operator", "a start comes from the operator: no quorum", at(jumped)), ("start block", "the blocks up to the named one, after old keys fell: a false seed", at(retired, "started")),
    ("later held", "a block of a later epoch is held, at a node that missed a start: no quorum", at(missed_pair)),
    ("stops", "T places are stopped: a seed on f honest votes", at(two_choices, "stops")), ("stopped", "they vote no more: the same", at(two_choices, "stopped")), ("highest", "the highest notarization is named: the same", at(two_choices, "highest")),
    ("by view", "highest by view: the same", at(two_choices, "by view")), ("stop lasts", "a last block that leads into the epoch of a stop does not lift it: the same", at(two_choices, "lasts")),
    ("pair lifts", "nor does a pair: the same", at(two_starts, "late") + at(two_starts, "one")), ("highest stop", "the highest epoch of a stop is kept: the same", at(two_starts, "lower")),
    ("store stop", "it is stored: the same", at(two_starts, "restart")), ("note first", "a notarization is stored before a finalize vote: the same", at(two_starts, "unstored")),
    ("keep noted", "it is kept past a last block: the same", at(two_starts, "journal")), ("answer distinct", "answers of distinct places: the same", at(two_starts, "twice")),
    ("answer epoch", "an answer counts for the epoch of its word: the same", at(two_starts, "old answers")),
    ("own pair", "the operators take the pairs that they name: the same", at(two_starts, "forgot")), ("pair test", "they test its epoch: no honest vote", at(low_pair)),
    ("pair order", "pairs come in their order: two verdicts", at(passed_over)),
    ("repeat", "the step is repeated after a last block: a seed on f honest votes", at(two_choices, "repeat")), ("start epoch", "notarizations of the own epoch, after old keys fell: a client takes a seed of cheaters", at(old_notarization)),
    ("began", "blocks are counted from the start: no honest vote", at(bad_era, "began")),
    ("serve block", "voters serve blocks: a child lacks T votes", at(parent_lost, "held")), ("store block", "they store them: the same", at(parent_lost, "restart")), ("place", "the registered place: no certificate", at(other_place)),
    ("item alone", "an item is dropped alone: no key", at(no_key, "item")), ("signatures in block", "the block holds the signatures on the root: fewer than T keys", at(no_key, "apart")),
    ("epoch once", "an epoch runs once, on a pair that comes again: seeds ahead", at(twice)),
    ("final", "blocks are final, a choice: a seed on f honest votes", at(two_choices, "notarized")), ("final", "blocks are final, a key: two verdicts", at(two_keys, "notarized")),
    ("order", "blocks in order: two verdicts", at(two_keys, "order")), ("wait record", "registrations wait for the record: two verdicts", at(two_keys, "record")),
    ("choices wait", "choices wait for it: a seed on f honest votes", at(two_choices, "record")), ("build", "one build, at a registration: the same", at(two_choices, "build")),
    ("voter root", "voters test a root: no key", at(no_key, "junk")), ("first root", "the first root: two seeds", at(two_roots)), ("store record", "signers store the record: no key", at(no_key, "lost")),
    ("store files", "chosen files are stored: a party is locked out", at(locked_out)), ("first choice", "the first choice: a seed on f honest votes", at(two_choices, "later")),
    ("erase", "erasure before the first vote of any kind, with one late read of a member that did not sign: all seeds", [x for how in ("view", "finalize", "block", "later") for x in at(late_read, how)]),
    ("load", "the test at a load, after a fault: an honest place is named", at(damaged)), ("build", "one build: seeds ahead", at(more_windows, "build")),
    ("coins", "coins from the share, against masks on the attempt: seeds ahead", at(more_windows, "fresh")),
    ("stored window", "a window is stored, under faults: seeds ahead", at(more_windows, "fault")),
    *((rule, "%s, from two windows by lattice reduction: seeds ahead" % text, at(more_windows, how, 2)) for rule, text, how in (("build", "one build", "build"), ("coins", "coins from the share", "fresh"), ("stored window", "a window is stored", "fault"))),
    ("own test", "the test of the own window, after a fault: no rows", at(silence, "fault")),
    ("context", "the context of the signature: no rows", at(silence, "context")), ("window signature", "the signature before an echo: no rows", at(silence, "unsigned")),
    ("hold echo", "a window is held at an echo, and not refused for good: no rows", at(lags, "echo")),
    ("one echo", "one echo for a slot: two verdicts", at(two_windows, "twice")), ("store echo", "it is stored: two verdicts", at(two_windows, "forgets")),
    ("keep whole", "all bytes are stored: two verdicts", at(two_windows, "lost bytes")), ("store ready", "a ready is stored: two verdicts", at(two_windows, "lost ready")),
    ("serve words", "words are served: two verdicts", at(two_windows, "lost ready")), ("ask", "a node asks by slot: two verdicts", at(lags, "down")),
    ("ask sender", "it asks the sender: no rows", at(silence, "missed")),
    ("word signature", "words are signed: no rows", at(silence, "forged")), ("word distinct", "distinct places: no rows", at(silence, "repeat")), ("word slot", "words name the slot: no rows", at(silence, "slot")),
    ("word kind", "words name their kind: two verdicts", at(two_windows, "kind")), ("echo count", "T echoes: two verdicts", at(two_windows, "few echoes")),
    ("ready count", "f + 1 readies: no rows", at(silence, "one ready")), ("deliver count", "T readies: two verdicts", at(two_windows, "few readies")),
    ("delivered", "rows come from delivered windows: two verdicts", at(two_windows, "signed")), ("bytes", "bytes give the digest: two verdicts", at(silence, "bytes")),
    ("hold window", "the bytes of a delivered window are held, and do not fail the slot: two verdicts", at(lags, "window")), ("key era", "the key of this era: no certificate passes", at(stale_key)), ("final key", "the final key in the statement: a false seed", at(other_share, "final")),
    ("era of epoch", "the era comes from the epoch, after old keys fell: a false seed", at(retired, "node")), ("epoch ended", "the epoch before has ended: the same at a node that lags", at(retired, "lags")),
    ("view", "a vote is on the own view: seeds ahead", at(early, "now")), ("enter view", "a view follows an accepted certificate: the same", at(early, "junk")),
    ("wanted", "a held certificate makes its label due, at a node that missed the earlier ones: two verdicts", at(left, "down")), ("vote signature", "the signature of a vote: an honest place is named", at(moved, "unsigned")),
    *(("vote " + k, "it covers the %s: an honest place is named" % k, at(moved, k)) for k in ("era", "epoch", "view", "token")),
    ("vote block", "it covers the block: a false notarization", at(moved, "block")), ("kind, block length", "the kind, with the length of a block's digest: nullify votes pass as a notarization of the empty digest", at(moved, "kind")),
    ("hold vote", "a vote is held: an honest place is named", at(lags, "vote")), ("one string", "an assembler takes votes on one string: no certificate passes", at(spoiled, sizes=(4, 7) * 3)),
    ("cert signatures", "the signatures of a certificate: a false notarization", at(moved, "tokens")), ("hold cert", "a certificate is held: two verdicts", at(lags, "cert")),
    ("own seed", "the seed is formed: a false seed", at(lags, "seed")), ("finalize seed", "a finalize vote signs the formed seed: a client takes a false seed", at(client, "told")),
    ("finalize once", "one finalize vote, in the zone: clients take two seeds", at(two_finals, "again")), ("journal", "it is stored: the same", at(two_finals, "restart")),
    ("finalize epoch", "it lies in the own epoch: the same", at(two_finals, "expired")),
    ("client era", "a client forms the era, after old keys fell: a false seed", at(retired, "client")), ("client ended", "the epoch before has ended: the same at a client that lags", at(retired, "client lags")), ("client list", "it forms the list: a false seed", at(client, "list")),
    ("client count", "T votes and not f + 1, beside one leaked key: a false seed", at(client, "count")), ("client distinct", "distinct places: a false seed", at(client, "repeat")), ("client signature", "signatures: a false seed", at(client, "unsigned")),
    *(("final " + k, "they cover the %s: a false seed" % k, at(client, k)) for k in ("era", "epoch", "view", "seed")), ("final block", "they cover the block: a block with no finalization", at(client, "block")),
    ("flag rows", "a flag reads accepted rows: a zone is missed", at(missed, "rows")), ("flag count", "T parties: the same", at(missed, "short")), ("flag distinct", "distinct parties: the same", at(missed, "repeat")),
    ("bound", "the bound is formed: the same", at(missed, "bound")), ("each coefficient", "each coefficient: the same", at(missed, "last")),
    ("named set", "a rule reads the named set: nodes act apart", at(apart, "own")), ("first set", "the first one: the same", at(apart, "later")),
    ("set rows", "voters hold its rows: all wait for good", at(apart, "rows")), ("set count", "T parties: no flag in the zone", at(apart, "short")), ("set distinct", "distinct parties: the same", at(apart, "repeat")))
IDLE = (
    ("parent", "the parent in hand, alone", at(past_last, "unheld")), ("store block", "the store of blocks, alone, on the same move", at(past_last, "unheld")),
    ("wanted", "the label that a held certificate makes due, at a node that gets the earlier certificates", at(left, "all")),
    ("pair links", "the links of a pair at the operators, alone, on a parent of an ended epoch", at(old_child, "copy") + at(old_child, "halt")),
    ("word place", "the place in a word", [copied_words] * 4), ("vote place", "the place in a vote", at(moved, "place")), ("echo key", "the final key in the signed digest", at(other_share, "own")), ("one ready", "one ready for a slot", at(two_windows, "twice") + at(silence, "one ready")),
    ("kind", "the kind alone", at(moved, "kind") + at(client, "kind")), ("block length", "the length of a digest alone", at(moved, "kind")), ("margin", "twice the bound in place of the bound", at(missed, "margin")))

passed = []


def check(text, ok):
    passed.append(ok)
    print("ok  " if ok else "FAIL", text, flush=True)


controls(check, TABLE, IDLE, [honest(N, late) for N in (4, 7) for late in (0, 1)] * 2 + [late_pair(N) for N in (4, 7)], World)
for N in (4, 7):
    r = rates(N)
    check("N = %d, %d components on a small unit: %d in the zone, %d with two seeds, %d flagged by each set and %d by some set; none missed, none flagged beyond three bounds" % (N, *(r[k] for k in ("all", "zone", "two", "each", "some"))),
          r["two"] and not r["missed"] and not r["far"])
check("limit: two sets differ on a false alarm, at N = 4 and 7", all(apart(World(1), N, "differ") for N in (4, 7)))
out = [no_finality(N, k) for N in (4, 7) for k in range(5)]
check("limit: a block in the zone lost the finalizations of both its views in %d of %d runs" % (sum(out), len(out)), any(out))
check("limit: a client takes a false seed once f + 1 honest keys have leaked, and not after f", all(leaked(N, (N - 1) // 3 + 1) and not leaked(N, (N - 1) // 3) for N in (4, 7)))
check("limit: in the zone, clients take two seeds once f honest keys have leaked", all(leaked_in_zone(N) for N in (4, 7)))
check("limit: an answer from an older disk of one voter, or a copy that votes after the answer, lets a start drop a final block, and a seed shows on f honest votes",
      all(two_starts(World(k), N, how) for N in (4, 7) for k in (0, 1) for how in ("old disk", "live copy")))
check("limit: one honest registration that is held back until its era begins halts the chain beside silent cheaters, and a start does not cure it", all(held_back(N) for N in (4, 7)))
check("limit of the toy: inside an epoch a child of an older block ends all starts at nodes that hold the later blocks, also beside operators that lag",
      all(old_child(World(k), N, "halt", 0, lag) for N in (4, 7) for k in (0, 1) for lag in (None, 0, 1)))
check("limit of the toy: it shows a seed on f honest votes at operators that hold no final block above this parent, and at operators that hold one only without their test of the links of a pair",
      all(old_child(World(k), N, "copy", 0, 0) and old_child(World(k, ["pair links"]), N, "copy", 0, lag) and not old_child(World(k), N, "copy", 0, lag) for N in (4, 7) for k in (0, 1) for lag in (None, 1)))
check("on a parent of an ended epoch, no seed shows with only the rule on the last final parent dropped, also at operators that lag",
      not any(old_child(World(k, ["last final"]), N, "copy", 1, lag) for N in (4, 7) for k in (0, 1) for lag in (None, 0, 1)))
print("%d rows with %d plays, and %d idle rows with %d plays" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), sum(len(p) for _, _, p in IDLE)))
raise SystemExit(0 if all(passed) else 1)
