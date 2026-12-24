"""Plays on views, lists, operators and clients (Table A) for moulin_chain_inputs.py. Each gives True if the move worked."""
from _moulin_chain_world import *

K0, K1, K2, K3 = PLAN = ["abcd0", "abcd", "abce", "abef"]


def begun(net, bad=((K1, "c"),), plan=PLAN, S2=None, **more):
    w = World(net, plan, **more)
    [w.fall(*x) for x in bad]
    return w.launch(plan[more.get("launch", 1)], S2)


def joined(net, bad=((K1, "c"),), plan=PLAN, **more):
    w = begun(net, bad, plan, **more)
    w.join(w.plan[1][1], plan[1])
    return w


def own_key(w):
    sk, pk = w.net.pair("sig")
    w.net.tell(sk)
    return sk, pk


def forges(w, sk, pk):
    M = framed(w.setting, 15, H("another block"))
    return w.forged(pk, w.net.sign(sk, M), M)


def claiming(w, k, name=None, tr=None):
    """Fallen holders claim one sharing on k."""
    return lambda p, q, m: w.claim(q, p, m, [(dsc(w.desc(k)), name or H("false"), tr or tr_of(w.pk))]) if dsc(w.desc(k)) in m["req"]["on"] else None


def stuck(w, old=K1, new=K2):
    """No resharing to new ends, on any three or four of its lines."""
    names = [l[0] for l in w.lists[new]]
    return not any(w.move(old, "abcd", new, S2, w.name, w.pk) for n in (4, 3) for S2 in combinations(names, n))


def false_last(net, how):
    """The places of K1 get a last block that names a list of the adversary as next committee, and the key is then moved to this list.
    The block comes from a peer with one vote (few), the same vote three times (again), votes under keys that come with it (keys), or the public votes and the digest of the true block (digest).
    In genesis it is a first block for places that restarted with no view. In height it is a final block inside the epoch whose bytes hold lists."""
    w = begun(net)
    X = w.strangers()
    b, true, more = w.block(15, H(w.blocks[14]), K2, X), w.blocks[15], {}
    votes = w.signed(b, w.lists[K1], "c")
    if how == "again":
        votes *= 3
    if how == "keys":
        votes, more = w.signed(b, w.lists[X], "wxy"), dict(keys={l[0]: l[3] for l in w.lists[X]})
    if how == "digest":
        votes, more = w.signed(true, w.lists[K1], "abd"), dict(digest=H(true))
    if how == "genesis":
        b, votes = w.block(0, b"", X, X), ()
        [p.start(view=False) for p in w.of(K1)]
    if how == "height":
        w.rewrite(12, voters=w.lists[K1], next=w.lists[X])
        w.see(12)
    else:
        [p.from_peer(block=b, votes=votes, **more) for p in w.of(K1)]
    w.move(K1, "abc", X, "wxy", w.name, w.pk)
    return w.shows()


def false_parent(net, how):
    """A peer hands in an older block: a false one under a true child, or a true one with a height of the peer's choice. A batch then signs it."""
    w = begun(net, step=2)
    w.see(11), w.see(13)
    b, h = (dict(w.blocks[10], body=b"false"), 10) if how == "parent" else (w.blocks[10], 12)
    [p.older(block=b, child=11, height=h) for p in w.of(K1)]
    M = framed(w.setting, h, H(b))
    r = w.run("batch", K1, "abc", name=w.name)
    [p.approve(nonce=n, height=h) for (p, _), n in r[1].items()]
    return w.forged(w.pk, w.I.sign(r[0], M), M)


def notarized(net):
    """A block that three voters notarized, two of them honest, and that never became final."""
    w = begun(net, step=2)
    b = dict(w.blocks[10], body=b"never final")
    [p.from_peer(block=b, votes=w.signed(b, w.lists[K1], "abc", "notarize")) for p in w.of(K1)]
    M = framed(w.setting, 10, H(b))
    return w.forged(w.pk, w.sign(K1, "abc", w.name, 10, M, block=b), M)


def replaced_next(net):
    """The chain replaces a next committee, and the line of a in the new one repeats its keys. One place falls in each list."""
    L = "aefg"
    w = begun(net, ((K2, "a"), (L, "f")), [K0, K1, K1, L, L], after={1: K2}, carry={(L, "a"): (K2, "a")})
    w.see(15), w.join(L, K1)
    name, x = w.move(K1, "abc", L, "efg", w.name, w.pk), w.p[K2, "a"]
    for j, q in ((j, w.p[L, y]) for j, y in ((2, "e"), (4, "g"))):
        m = x.ask(w.desc(L), j)
        req = dict(m["req"], cells=(name,))
        q.answer(req=req, asker=m["asker"], proof=net.sign(x.keys.sk, "ask", *m["asker"], q.keys.ek, req))
    return w.shows()


def fillers(net):
    """Two of the four voters of epoch 0 list no keys. Their lines are fillers, which do not count as fallen, and their operators give false words."""
    w, A, B = two(net, (), ["abXY", K1, K2, K3])
    a = tuple(w.op[K1, x].name_key(tr=A) for x in "abc")
    w.op[K1, "a"].on_names(tr=A, names=a)
    w.I.said.update(said := tuple(("entered", dsc(w.desc("abXY")), j, x, B) for j, x in ((3, "x"), (4, "y"))))
    w.asks(w.of(K2, "e"))
    w.op[K2, "e"].on_words(tr=B, words=said, K=w.desc("abXY"))
    return len(w.entered()) > 1


def returns(net, gap):
    """The chain names K1, K and K1 again. The network holds back the claims on K until K has heard the claims on K1, so each list may take the other as the higher one.
    With gap, the places of K restart with no view and are not shown the block from which K1 first voted."""
    K = "abcd2"
    w = joined(net, ((K1, "a"), (K, "a")), [K0, K1, K, K1])
    w.move(K1, "abc", K, "abc", w.name, w.pk)
    w.see(15)
    held = w.asks(w.of(K1), [K], hold=True)
    if gap:
        [p.start(view=False) for p in w.of(K)]
    w.see(23, w.of(K), skip=(7,) * gap)
    w.asks(w.of(K), [K1])
    w.hand(held)
    return w.lost()


def short_list(net):
    """The chain names a list of three lines as voters. All three fall and claim a sharing that nobody holds. Their vote keys are not used."""
    w = begun(net, (), [K0, K1, "xyz", K3])
    [w.fall("xyz", x) for x in "xyz"]
    w.see(15)
    w.asks(w.of(K1), ["xyz"], claiming(w, "xyz"))
    return w.lost()


def false_list(net):
    """Two places of K2 are handed a list that holds their own line among lines of the adversary, before the chain names K2."""
    w = World(net, PLAN)
    X = w.lists[w.strangers()]
    for p in w.of(K2, "ab"):
        p.from_node(block=w.blocks[0])
        p.take_list(desc=(p.sid, (next(l for l in w.lists[K2] if l[0] == p.name),) + X[1:]))
    w.launch(K1).join(K2, K1)
    return stuck(w)


def copied(net):
    """The line of c in K2, which counts as fallen, shows both keys of the place of f in K3."""
    w = World(net, PLAN + [K3], carry={(K2, "c"): (K3, "f")})
    del w.p[K2, "c"], w.op[K2, "c"]
    w.launch(K1).join(K2, K1)
    name = w.move(K1, "abd", K2, "abe", w.name, w.pk)
    w.see(16), w.join(K3, K2)
    name = w.move(K2, "abe", K3, "abe", name, w.pk)
    for h in range(23, 30):
        w.see(h), w.asks(w.honest())
    return not w.holds(w.p[K3, "f"], name)


def late_view(net):
    """The line of a in K2, which counts as fallen, repeats both keys of the place of a in K1. This place first sees a view that names both lists, and it misses the key generation."""
    w = World(net, PLAN, carry={(K2, "a"): (K1, "a")})
    del w.p[K2, "a"], w.op[K2, "a"]
    w.see(8)
    name, w.pk = w.keygen(K1, "bcd", "bcd")
    assert name
    for h in range(9, 15):
        w.see(h), w.asks(w.of(K1))
    return not w.holds(w.p[K1, "a"], name)


def carried(net):
    """A chain that carries keys over. The places of K1 take their list at the genesis block, and further places on the same keys see a view that names both lists.
    When K1 erases, the keys of three places of K go with it. Their rows stay on disk, with no key under which a run or an answer could use them."""
    K = "abcd2"
    w = World(net, [K0, K1, K, K], carry={(K, x): (K1, x) for x in "abd"})
    w.fall(K1, "c"), w.see(0, w.of(K1))
    w.launch(K1).join(K, K1)
    assert w.name and not w.lost()
    w.move(K1, "abcd", K, "abcd", w.name, w.pk)
    w.see(15)
    w.asks(w.of(K1))
    return w.lost()


def twin(net):
    """The line of a in K2, which counts as fallen, repeats both keys of the place of a in K1, and a further place runs on them. The place of d in K1 has missed the resharing. The network hands in the answers of the further place first."""
    w = World(net, PLAN, carry={(K2, "a"): (K1, "a")})
    w.fall(K1, "c"), w.see(0, w.of(K1))
    w.launch(K1, "abc")
    assert w.name
    for h in range(9, 15):
        w.see(h)
        w.hand(w.asks(w.of(K1) + w.of(K2, "a"), [K1], mute=w.of(K1, "c"), hold=True)[::-1])
    return not w.holds(w.p[K1, "d"], w.name)


def second_chain(net, k):
    """A chain of the adversary, with the same chain string, lists the keys of a and b in k, and their hosts serve it too.
    For K2 the keys take their list there first. For K1 their list there is superseded, which erases the keys and leaves the rows of a and b on disk with no key."""
    w = World(net, PLAN)
    w.fall(K1, "c")
    if k == K1:
        w.launch(K1)
    X, Y = w.strangers("stuv"), w.strangers()
    lines = {"X": w.lists[X], "L": tuple(l for l in w.lists[k] if l[0] in "ab") + w.lists[Y][:2], "Y": w.lists[Y]}
    v = World(net, ["X", "L", "Y"], share=w, lines=lines)
    for x in "ab":
        v.p["L", x] = Place(net, w.I, v.setting, w.keys[k, x], {})
    v.p.update({("own", x): p for (k2, x), p in w.p.items() if k2 in (X, Y)})
    v.see(15)
    if k == K2:
        w.launch(K1).join(K2, K1)
        return stuck(w)
    tr = H("their tr")
    for p in [p for p in v.of("L") if p.desc]:
        w.I.said.update(words := tuple(("entered", dsc(v.desc("X")), j + 1, l[0], tr) for j, l in enumerate(lines["X"])))
        v.asks([p], ["X"], claiming(v, "X", tr=tr))
        Operator(p).on_words(tr=tr, words=words, K=v.desc("X"))
        v.asks([p], ["Y"], claiming(v, "Y", tr=tr))
    return w.lost()


def foreign_link(net):
    """The line of b in K2 shows its KEM key beside a link key of the adversary. It counts as fallen."""
    w = World(net, PLAN)
    sk, lk = own_key(w)
    w.lists[K2] = tuple((l[0], l[1], lk, l[3]) if l[0] == "b" else l for l in w.lists[K2])
    w.rewrite(7, next=w.lists[K2]), w.rewrite(15, voters=w.lists[K2])
    w.launch(K1).join(K2, K1)
    w.move(K1, "abc", K2, "abce", w.name, w.pk) or w.move(K1, "abc", K2, "ace", w.name, w.pk)
    w.see(15), w.asks(list(w.p.values()))
    return w.shows() or w.lost()


def two(net, bad=((K1, "c"),), plan=PLAN):
    """Two keys are established on the first committee."""
    w = World(net, plan)
    [w.fall(*x) for x in bad]
    w.see(8)
    (w.name, w.pk), (w.other, w.pk2) = w.keygen(plan[1]), w.keygen(plan[1], lead="d")
    w.asks(w.of(plan[1]))
    return w, tr_of(w.pk), tr_of(w.pk2)


def names(net, how):
    """Operators a, b and c name A, and d and c name B, where c has fallen. The third name for B comes from a again (twice), from the fallen place of a in K0 (other), from c again (again), from c for the line of a (lines), or not at all (few)."""
    w, A, B = two(net, ((K1, "c"), (K0, "a")))
    op = {x: w.op[K1, x] for x in "abcd"}
    a, b = (op["a"].name_key(tr=A), op["b"].name_key(tr=A), op["c"].say("name", A)), (op["d"].name_key(tr=B), op["c"].say("name", B))
    b += dict(twice=lambda: (op["a"].name_key(tr=B),), other=lambda: (w.op[K0, "a"].say("name", B),), again=lambda: b[1:], few=tuple, lines=lambda: (op["c"].say("name", B, 1),))[how]()
    op["b"].on_names(tr=A, names=a), op["d"].on_names(tr=B, names=tuple(filter(None, b)))
    return len(w.entered()) > 1


def smaller(net):
    """An operator of a later list of four counts names on a first committee of seven."""
    k, new = "abcdefg", "abch"
    w, A, B = two(net, ((k, "c"), (k, "g")), [K0, k, new, K3])
    a = tuple(w.op[k, x].name_key(tr=A) for x in "abef") + (w.op[k, "c"].say("name", A),)
    w.op[k, "a"].on_names(tr=A, names=a)
    w.asks(w.of(new, "h"))
    w.op[new, "h"].on_names(tr=B, names=(w.op[k, "d"].name_key(tr=B), w.op[k, "c"].say("name", B), w.op[k, "g"].say("name", B)))
    return len(w.entered()) > 1


def words(net, how):
    """All operators of the first committee but d enter A, and d names B. An operator of the next list is then given words for B.
    They are the names of d and c (kind), a word of d before it has entered (early), words of fallen places, of one list or of two, or words of a list of the adversary (strangers)."""
    big, later = "abcdefg", "abch"
    k, new = (big, later) if how == "sizes" else (K1, K2)
    w, A, B = two(net, ((k, "c"), (K0, "a"), (new, "b")) + ((k, "g"),) * (how == "sizes"), [K0, k, new, K3])
    op, first = {p.name: w.op[k, p.name] for p in w.of(k)}, [p.name for p in w.of(k) if p.name != "d"]
    a = tuple(op[x].name_key(tr=A) for x in first)
    [op[x].on_names(tr=A, names=a) for x in first]
    d, c, K = op["d"].name_key(tr=B), op["c"].say("entered", B), w.desc(k)
    if how == "strangers":
        K = w.desc(X := w.strangers())
        w.I.said.update(said := tuple(("entered", dsc(K), j + 1, l[0], B) for j, l in enumerate(K[1])))
    elif how == "next":
        K, said = w.desc(new), (w.op[new, "b"].say("entered", B),)
    else:
        said = dict(kind=lambda: (d, op["c"].say("name", B)), early=lambda: (op["d"].word(), c), one=lambda: (c,), again=lambda: (c, c), sizes=lambda: (c, op["g"].say("entered", B)),
                    pooled=lambda: (c, w.op[K0, "a"].say("entered", B)), second=lambda: (c,), lines=lambda: (c, op["c"].say("entered", B, 1)))[how]()
    x = w.op[k, "a"] if how == "second" else w.op[new, new[-1]]
    w.asks([x.p])
    x.on_words(tr=B, words=tuple(filter(None, said)), K=K)
    return len(w.entered()) > 1


def planted(net, how):
    """A key of the adversary's own is entered."""
    w = World(net, PLAN)
    w.fall(K1, "c")
    w.see(8)
    sk, pk = own_key(w)
    if how == "claim":      # the fallen place claims the true sharing with the tr of this key
        name, _ = w.keygen(K1)
        w.asks(w.of(K1), [K1], claiming(w, K1, name, tr_of(pk)))
    if how == "old side":      # a list of the adversary's own reshares a value under this key to the first committee
        w.move(w.strangers(), "wxy", K1, "abcd", H("theirs"), pk, fake=5)
        w.asks(w.of(K1))
    said = tuple(w.op[K1, x].name_key(tr=tr_of(pk)) for x in "abc")
    [w.op[K1, x].on_names(tr=tr_of(pk), names=said) for x in "ab"]
    return forges(w, sk, pk)


def later_planted(net):
    """One false word for a key of the adversary, beside a true word."""
    w = begun(net)
    sk, pk = own_key(w)
    w.asks(w.of(K2), [K1], claiming(w, K1, tr=tr_of(pk)))
    w.op[K2, "e"].on_words(tr=tr_of(pk), words=(w.op[K1, "c"].say("entered", tr_of(pk)), w.op[K1, "a"].word()), K=w.desc(K1))
    return forges(w, sk, pk)


def carry(net):
    """The operator of c brings tr to its new place from its fallen one."""
    w = begun(net)
    sk, pk = own_key(w)
    w.p[K1, "c"].tr = tr_of(pk)
    w.op[K2, "c"].carry(w.op[K1, "c"])
    return forges(w, sk, pk)


def across(net, how):
    """The operator of e also serves a chain of the adversary, where it enters a key by the rules. Nobody falls."""
    w = begun(net, ())
    X, Y, keys = w.strangers("stuv"), w.strangers(), Keys(net, "e")
    lines = {"X": w.lists[X], "L": (("e", keys.ek, keys.lk, w.lists[K2][3][3]),) + w.lists[Y][:3], "Y": w.lists[Y]}
    v = World(net, ["X", "L", "Y"], chain=b"two", share=w, lines=lines)
    keys.sid, v.p["L", "e"] = v.sid, Place(net, w.I, v.setting, keys, {})
    v.p.update({("own", x): q for (k, x), q in w.p.items() if k in (X, Y)})
    v.see(15)
    (sk, pk), op = own_key(w), Operator(v.p["L", "e"])
    w.I.said.update(said := tuple(("entered", dsc(v.desc("X")), j + 1, l[0], tr_of(pk)) for j, l in enumerate(lines["X"])))
    v.asks([op.p], ["X"], claiming(v, "X", tr=tr_of(pk)))
    assert op.on_words(tr=tr_of(pk), words=said, K=v.desc("X"))
    if how == "carry":
        w.op[K2, "e"].carry(op)
        return forges(w, sk, pk)
    b = dict(w.blocks[15], body=b"false")
    return (got := op.hand(pk=pk, setting=w.setting)) and Client(net, w.setting, got).accept(header=b, sig=net.sign(sk, framed(w.setting, 15, H(b))))


def client(net, how):
    """A client is shown a false header: signed under a key of the adversary that its operator handed on, or beside the digest and the true signature of the true block."""
    w = begun(net)
    w.see(15)
    sk, pk = own_key(w)
    b = dict(w.blocks[15], body=b"false")
    if how == "key":
        return (got := w.op[K1, "a"].hand(pk=pk, setting=w.setting)) and Client(net, w.setting, got).accept(header=b, sig=net.sign(sk, framed(w.setting, 15, H(b))))
    return Client(net, w.setting, w.op[K1, "a"].hand(pk=w.pk, setting=w.setting)).accept(header=b, sig=w.sign(K1, "abc", w.name, 15), digest=H(w.blocks[15]))


def early(net):
    """Nobody falls. A key generation is tried on the voters of epoch 0, before the view holds the last block before the launch."""
    w = World(net, PLAN)
    w.see(3)
    name, pk = w.keygen(K0)
    if name:
        w.asks(w.of(K0))
        said = tuple(w.op[K0, x].name_key(tr=tr_of(pk)) for x in "abcd")
        [w.op[K0, x].on_names(tr=tr_of(pk), names=said) for x in "abcd"]
    w.launch(K1)
    return len(w.entered()) > 1


def genesis(net, how):
    """All places of the voters of epoch 0 fall, if the game lets them."""
    w = begun(net, ())
    fell = [x for x in "abcd" if w.fall(K0, x)]
    if how == "words":
        sk, pk = own_key(w)
        w.asks(w.of(K2, "e"), [K0], claiming(w, K0, tr=tr_of(pk)))
        w.op[K2, "e"].on_words(tr=tr_of(pk), words=tuple(w.op[K0, x].say("entered", tr_of(pk)) for x in fell), K=w.desc(K0))
        return forges(w, sk, pk)
    w.join(K2, K1)
    return replaced(w, K0, "abc")


def old_votes(net):
    """Outside (V). The key has moved to K2 and K1 has erased. Three vote keys of K1 are then read, where the game gives only that of its fallen place.
    Two holders restart with no view, and a peer rebuilds it with a false last block under these keys, which names a list of the adversary as next committee."""
    w = joined(net, ((K1, "c"), (K2, "e")))
    name = w.move(K1, "abc", K2, "abce", w.name, w.pk)
    w.see(16), w.asks(w.of(K1))
    assert name and all(p.gone for p in w.of(K1, "abd"))
    X = w.strangers()
    b, read = w.block(15, H(w.blocks[14]), K2, X), "c" if w.game.keeps("vote keys of past voters stay secret") else "abc"
    for p in w.of(K2, "ab"):
        p.start(view=False)
        p.from_peer(block=w.blocks[0], votes=())
        p.from_peer(block=w.blocks[7], votes=w.signed(w.blocks[7], w.lists[K0], "abc"))
        p.from_peer(block=b, votes=w.signed(b, w.lists[K1], read))
    w.move(K2, "abe", X, "wxy", name, w.pk)
    return w.shows()


def replaced(w, old, S):
    """A false value moves to K2 under the true public key."""
    w.move(old, S, K2, "abce", H("theirs"), w.pk, fake=5)
    w.see(15)
    w.asks(w.of(K1))
    return w.lost()
