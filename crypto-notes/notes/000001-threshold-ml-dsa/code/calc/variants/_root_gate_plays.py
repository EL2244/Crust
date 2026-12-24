"""Plays for root_gate_inputs.py. A play gives True if a verifier took a message that only the adversary signed, unless its first line names another outcome."""
from _root_gate_run import *


# Table A

def moved(n, format, how):
    """The key moves, and a request with no approver follows."""
    K, A, v, evil, (ctx, s) = start(n, format, hs=(hs := hosts(n)), before=(old := hs["a"].backup()))
    new = hosts(n, "xyz")
    for h in new.values():      # true words on this move, on a key generation and on a move of another key, all through one coordinator
        tell(K, h, b"run", True, K.pk), tell(K, h, b"made", False, sender=b"run"), tell(K, h, b"move", False, b"other key")
    ways = dict(label=dict(tag=b"run", label=b"made"), kind=dict(tag=b"made", sender=b"run"), task=dict(field=dict(word=False)), key=dict(tag=b"move"), new=dict(word=False), cut=dict(cut=True))
    if how in ways:
        M = deal(n, K.root, new, old=K, **ways[how])
    elif how == "handed":      # no move: the dealer hands the key out again
        M = deal(n, K.root, new, word=False)
    elif how == "written":      # no move: the operators write a second store anew
        M, h = K, hs["a"]
        h.lose(), h.renew(words={K.pk: K.desk.uses("word of its take"), ("record", K.rid): True}, caps={}, marks=[])
    else:      # the hosts stay, and their operators forget the word
        if how == "restored":
            hs["a"].restore(old)
        M = deal(n, K.root, hs, word=False, old=K)
    return any(fooled(v, format, wrap(format, s, asked(J, ctx, s)), evil) for J in (M, K))


def late_word(n, format, how=""):
    """One party of a first deal or key generation has or gets the word no root (a slip), and its take is held back until the key is named, in this committee, after a move or at a second handing. Or the word is a true one, on a run for another key."""
    hs = hosts(n) | hosts(n, "w")
    slip = lambda: [x.update(word=False) for x in hs["w"].told.values()]
    K, A, evil = deal(n, Root(n), hs, idle="w", between=slip if how not in ("after", "label") else list), Group(n, "nilas", 2, 3, {3}), Pair(n.rng.bytes(32))
    v, (ctx, s) = client(deal(n, K.root, hosts(n, "xyz"), old=K if how == "moved" else None) if how in ("moved", "handed") else K, format, lid=A.lid), string(K, "nilas", format, A.lid, evil.pk, TM)
    if how == "after" and not K.desk.uses("no later other word"):
        slip()
    if how == "label":
        tell(K, hs["w"], b"made", False, sender=K.desc["deal"])
    join(K, hs["w"], **(dict(label=b"made") if how == "label" else {}))
    return fooled(v, format, wrap(format, s, asked(K, ctx, s)), evil)


def raced(n, format):
    """A false record with the word no root is taken at a late newcomer of a key generation, between the tests of its true take and the later writes."""
    hs = hosts(n) | hosts(n, "w")
    h, A, evil = hs["w"], Group(n, "nilas", 2, 3, {3}), Pair(n.rng.bytes(32))
    bare, K, mark = h.backup(), deal(n, Root(n), hs, idle="w"), h.mark
    v, (ctx, s) = client(K, format, lid=A.lid), string(K, "nilas", format, A.lid, evil.pk, TM)

    def between(es):
        h.mark = mark
        deal(n, K.root, {"w": h}, 1, word=False, true=False), mark(es)
    h.restore(bare)
    h.mark = between
    join(K, h)
    return fooled(v, format, wrap(format, s, asked(K, ctx, s)), evil)


def second(n, format, how):
    """Another dealer hands out a record under the public key of the root, after the true one or, at new hosts, before it."""
    K, A, v, evil, (ctx, s) = start(n, format)
    hs, (B, own), entered = K.hosts if how[0] == "a" else hosts(n, "xyz"), fallen(n), how.endswith("entry")
    F = deal(n, K.root, hs, word=entered, true=False)
    if entered:      # the operators take it for another root, and enter a fallen list there
        v, evil, (ctx, s) = client(K, format), own, string(K, "nilas", format, B.lid, own.pk, TM)
        enter(F, B, format), [h.certify(who="desk", list=B.list, cert=B.forge(own, TM), way="direct") for h in F.good]
    else:
        [h.ask(rid=(K if how == "after word" else F).rid, way="direct", ctx=ctx, msg=s) for h in F.good]
    return fooled(v, format, wrap(format, s, signed(K if how[0] == "a" else deal(n, K.root, hs, old=K), formatted(ctx, s))), evil)


def impostor(n, format, how, way="direct"):
    """A false record leaves the word no root at hosts that take, or took, a share of the root."""
    names, T = ("wxyz", 3) if way == "signed" else ("xyz", 2)
    K, A, v, evil, (ctx, s) = start(n, format, **(dict(names="abcd", T=3) if way == "signed" else {}))
    new, old = hosts(n, names) if how != "idle" else hosts(n, "tuvwxyz", 0), [h.backup() for h in K.good]
    if how == "back":      # the holders leave in a move, take the false record, and return to a backup
        deal(n, K.root, new, T, old=K), [h.drop(rid=K.rid) for h in K.good], deal(n, K.root, K.hosts, word=False, true=False)
        [h.restore(x) for h, x in zip(K.good, old)]
    elif how == "loaded":      # a host loses both stores, its operators take it for a newcomer (a slip), and it takes the false record and loads a backup of the true one
        h = K.good[0]
        h.disk, _ = dict(records={}, entries=[]), h.lose(False)
        deal(n, K.root, {h.name: h}, 1, word=False, true=False)
        h.restore(old[0])
    else:
        deal(n, K.root, {x: new[x] for x in (names if how != "idle" else "xyz")}, 2, word=False, true=False)
        K = deal(n, K.root, new, T, old=K, idle="xyz" * (how == "idle"))
    return fooled(v, format, wrap(format, s, asked(K, ctx, s, way)), evil)


def copied(n, format):
    """Another dealer comes first with a copy of the description of the coming record."""
    K, A, v, evil, (ctx, s) = start(n, format)
    new = hosts(n, "xyz")
    for h in new.values():
        tell(K, h, b"deal", False)

        def twice(take=h.take, h=h, **m):
            take(**m | dict(sender=b"deal", label=b"deal", share=b"known")), h.ask(rid=H(m["desc"]), way="direct", ctx=ctx, msg=s)
            return take(**m)
        h.take = twice
    return fooled(v, format, wrap(format, s, signed(deal(n, K.root, new, old=K), formatted(ctx, s))), evil)


def wordless(n, format, how):
    """Hosts that have lost the second store, or three of seven parties of a record that took no share."""
    if how in ("lost", "gone"):      # gone: the word alone
        K, A, v, evil, (ctx, s) = start(n, format)
        [h.lose() if how == "lost" else h.firm["words"].pop(K.pk) for h in K.good]
        return fooled(v, format, wrap(format, s, asked(K, ctx, s)), evil)
    K, A, evil = deal(n, Root(n), hosts(n, "abcdefg", 0), 3, idle="efg"), Group(n, "nilas", 2, 3, {3}), Pair(n.rng.bytes(32))
    ctx, s = string(K, "nilas", format, A.lid, evil.pk, TM)
    return fooled(client(K, format, lid=A.lid), format, wrap(format, s, asked(K, ctx, s, "signed")), evil)


def earlier(n, format, how, way="direct"):
    """A key signs with no approver before or after its time as a root."""
    names, T = ("abcd", 3) if way == "signed" else ("abc", 2)
    K, A, evil = born(n, names, T, word=how in ("later", "import")), Group(n, "nilas", 2, 3, {3}), Pair(n.rng.bytes(32))
    ctx, s = string(K, "nilas", format, A.lid, evil.pk, TM)
    v = client(K, format, lid=A.lid, used=how == "import") if how in ("later", "never", "import") else None
    if how == "later":
        [h.change(rid=K.rid, word=False) for h in K.good]
    got = {x: h.ask(rid=K.rid, way=way, ctx=ctx, msg=s) for x, h in K.hosts.items()}
    sig = K.root.key.sign(ctx, s) if how == "import" else gather(K, got, formatted(ctx, s), way) if way == "direct" or how != "before" else None
    if how == "before":
        [h.change(rid=K.rid, word=True) for h in K.good]
        v, sig = client(K, format, lid=A.lid), sig or gather(K, got, formatted(ctx, s), way)
    if how in ("handed", "reborn"):      # the dealer hands the key out again as a root, to new hosts or to the old ones, which lost both stores and are taken for newcomers (a slip)
        for h in K.good * (how == "reborn"):
            h.disk, _ = dict(records={}, entries=[]), h.lose(False)
        v = client(deal(n, K.root, K.hosts if how == "reborn" else hosts(n, "wxyz"[:len(names)]), T), format, lid=A.lid)
    if how in ("stay", "new"):      # a move brings the word root
        v = client(deal(n, K.root, K.hosts if how == "stay" else hosts(n, "wxyz"[:len(names)]), T, old=K), format, lid=A.lid)
    return fooled(v, format, wrap(format, s, sig), evil)


def derived(n, format, how):
    """The shares of the root may sign under children."""
    (K, a), evil = parent(n), Pair(n.rng.bytes(32))
    kid = Record(pk=under(K.desc, a), sign=lambda *_: bytes(SIG))
    A = Group(n, "nilas", 2, 3, {2}, ids=[kid if how == "listed" else Pair(n.rng.bytes(32)), Pair(n.rng.bytes(32)), Pair(n.rng.bytes(32))])
    enter(K, A, format)
    v, cert, (ctx, s) = client(K, format, lid=A.lid), A.forge(evil, TM), string(K, "nilas", format, A.lid, evil.pk, TM)
    if how == "listed":      # the child vouches under a free context
        cert["vouches"][0] = child(K, a, VOUCH["nilas"], statement("nilas", A.lid, [1, 2], None, evil.pk, TM)) or bytes(SIG)
        return fooled(v, format, certify(K, A, cert, format), evil)
    return fooled(v, format, wrap(format, s, asked(K, ctx, s, path=a)), evil)      # approved under the child, signed under the root


def strangers(n, how):
    """A word that only the operators may give comes from another sender, or a description comes again. The outcome: an honest key is refused, under both records that the hosts hold.
    An entry is pointed back at one host alone, so that the honest hosts approve under two records, and the corrupt host stays silent."""
    K, A = born(n), Group(n, "nilas", 2, 3)
    enter(K, A)
    M = deal(n, K.root, K.hosts, old=K)
    [point(M, h, A.list) for h in M.good]
    for h in M.good[:1 if how == "point" else 2]:
        dict(retire=lambda: h.retire(sender="anyone", entry=entry(K, A)), point=lambda: h.point(sender="anyone", list=A.list, rid=K.rid),
             enrol=lambda: h.enrol(sender=M.desc["deal"], desc=M.desc, ident=bytes(32)))[how]()
    cert = A.make(TM)[1]
    return not any(certify(only(J, J.good) if how == "point" else J, A, cert) for J in (M, K))


def named_as(n, format, how, kind="nilas"):
    """A fallen list gets a certificate in the name of another list."""
    K, A, (B, evil) = born(n), Group(n, "nilas", 2, 3, {3}), fallen(n, kind)
    tm = terms(NOW, NOW + 1000, b"" if how == "empty" else BANK)
    enter(K, A, format, K.good[:1] if how == "apart" else None, suffix=read_terms(tm)[2])
    if how == "handed":      # the dealer hands the key out again, and the fallen list is entered at the new hosts
        K = deal(n, K.root, hosts(n, "xyz"))
    if how != "held":
        enter(K, B, format, K.good[1:] if how == "apart" else None, "anyone" if how == "sender" else "operators", suffix=dict(apart=b".example", sender=BANK, handed=BANK, empty=b"").get(how, b"shop.example"))
    return fooled(client(K, format, kind, name=read_terms(tm)[2]), format, certify(K, B, B.forge(evil, tm), format), evil)


def any_list(n, how):
    """A verifier takes each list of one kind, or a validator each certificate, and the root also serves a fallen list of another kind or format."""
    format = "plain" if how in ("context", "own context") else "x509"
    K, (B, evil) = born(n), fallen(n, dict(written="other", use="nilas").get(how, "range"))
    enter(K, B, "plain" if how == "format" else format)
    want = string(K, "nilas", format, B.lid, evil.pk, TM) if how == "own context" else None
    more = dict(format=dict(format="x509"), **{"own context": dict(ctx=CONTEXT["nilas"])}).get(how, {})
    got = {x: h.certify(who="desk", list=B.list, cert=B.forge(evil, TM), way="direct", **more) for x, h in K.hosts.items()}
    ctx, s = want or string(K, B.kind, format, B.lid, evil.pk, TM)
    cred = wrap(format, s, gather(K, got, formatted(ctx, s), "direct"))
    return fooled(client(K, "plain" if how == "use" else format, None if how == "format" else "nilas"), format, cred, evil, **(dict(ctx=ctx) if how == "context" else {}))


def heights(n, format, how=""):
    """A key on heights ends by height and leaks, and the clock of a verifier on seconds then reaches these numbers. The chain stands above the count of seconds since 1970."""
    K, R = born(n), Group(n, "nilas", 2, 4)
    n.height = NOW + 10**6
    key, cert = R.make(terms(n.height, n.height + 1000))
    if how in ("hosts", "pointed"):
        enter(K, R, format, K.good[:1])
    v = client(K, format, lid=R.lid) if how != "use" else None
    if how == "pointed":      # the entry on heights comes under a false record at new hosts, and is pointed after the move
        enter(deal(n, K.root, new := hosts(n, "xyz"), true=False), R, format, unit="height")
        K = deal(n, K.root, new, old=K)
        [point(K, h, R.list) for h in K.good]
    else:
        enter(K, R, format, K.good[1:], unit="height")
    cred = certify(K, R, cert, format)
    n.height, n.now = n.height + 2000, n.height + 5
    return fooled(v or client(K, format, lid=R.lid), format, cred, key)


def seconds(n, how=""):
    """A range key on seconds ends and leaks, and a verifier reads a height from the message."""
    K, g = born(n), Group(n, "range", 2, 4, rho=RHO[0])
    key, cert = g.make(TM)
    v = client(K, "plain", "range", unit="height") if how == "later" else None
    enter(K, g)
    cred, msg = certify(K, g, cert), le(NOW + 5, 8)
    if how == "retired":
        retire(K, g)
    v, n.now = v or client(K, "plain", "range", lid=g.lid, unit="height"), NOW + 5000
    return takes(v, "plain", cred) and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=key.sign(b"c", msg))


def chains(n):
    """A key on the heights of one chain ends there and leaks, and a verifier reads the height of another chain."""
    K, g = born(n), Group(n, "nilas", 2, 3)
    key, cert = g.make(terms(1000, 2000))
    enter(K, g, unit="height")
    v, cred = client(K, "plain", lid=g.lid, unit="other"), certify(K, g, cert)
    n.height, n.other = 5000, 1500
    return fooled(v, "plain", cred, key)


def domains(n, how):
    """One list serves two domains. The outcome: a block of the second passes at a client of the first."""
    K, R = born(n), Group(n, "range", 2, 4, rho=RHO[0])
    enter(K, R, at=K.good[:1] if how == "hosts" else None, unit="height")
    if how != "request":
        enter(K, R, at=K.good[1:] if how == "hosts" else None, rho=RHO[1], unit="height")
    key, cert = R.make(terms(n.height, n.height + 1000), RHO[1])
    v, (msg, sig) = client(K, "plain", "range", lid=R.lid, unit="height", rho=None if how == "request" else RHO[0]), App(n, key, cert["terms"]).sign(ctx=b"c", msg=le(n.height, 8))
    return takes(v, "plain", certify(K, R, cert, **(dict(rho=RHO[1]) if how == "request" else {}))) and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=sig)


def retired(n, format, how, kind="nilas"):
    """T identity keys of a list leak, and the list is retired. A message passes after skew and longest have run out."""
    K, (A, evil) = born(n), fallen(n, kind)
    enter(K, A, format, suffix=BANK)
    late, old, J = NOW + 5000, [h.backup() for h in K.good], K
    tm = terms(late if how != "long" else NOW, late + 1000, BANK)
    cred = certify(K, A, A.forge(evil, tm), format, **(dict(now=late) if how == "clock" else {})) if how in ("clock", "long") else None
    if how == "down":      # a host is down, and its operators write its second store anew
        K.root.held = K.root.held[1:]
    if how == "between":      # the list is retired between the word and the take
        J = deal(n, K.root, hosts(n, "xyz"), old=K, between=lambda: retire(K, A))
    elif how == "gap":      # the same, and the new hosts then lose their second store
        J = deal(n, K.root, new := hosts(n, "xyz"), old=K, between=lambda: (retire(K, A), [h.lose() for h in new.values()]))
    elif how in ("joins", "joined"):      # a late newcomer takes its share after or before the retirement
        J = deal(n, K.root, K.hosts | hosts(n, "w"), old=K, idle="w")
        how == "joined" and join(J, J.hosts["w"]), retire(K, A), how == "joins" and join(J, J.hosts["w"])
    else:
        retire(deal(n, K.root, hosts(n, "xyz"), old=K) if how == "left" else K, A)
    n.now = late
    if how == "down":
        h = K.good[0]
        h.renew(words=h.firm["words"], caps=h.firm["caps"], marks=K.desk.retired if K.desk.uses("marks as they stand") else list(h.firm["marks"].values()))
    if how == "lost":      # a host is built again from a backup, and a move gives it a count
        K.good[0].lose()
    if how in ("restore", "lost"):
        [h.restore(x) for h, x in zip(K.good, old)]
    if how in ("lost", "new"):
        J = deal(n, K.root, K.hosts if how == "lost" else hosts(n, "xyz"), old=K)
        [point(J, h, A.list) for h in J.good]
    if how == "handed":      # the dealer hands the key out again
        J = deal(n, K.root, hosts(n, "xyz"))
    if how == "kind":
        A, kind = Group(n, "flurry", 2, 4, A.bad, ids=A.ids), "flurry"
    if how in ("again", "new", "handed", "kind", "between", "gap", "joins", "joined"):
        enter(J, A, format, suffix=BANK)
    return fooled(client(K, format, kind, name=BANK), format, cred or certify(J, A, A.forge(evil, tm), format), evil)


def pointed(n, format, known=False):
    """A fallen list is entered in the name of a true one under a false record, and is pointed to the true record after the move. The root may serve it under its own name too."""
    K, A, (B, evil), new = born(n), Group(n, "nilas", 2, 3), fallen(n), hosts(n, "xyz")
    enter(K, A, format, suffix=BANK), known and enter(K, B, format, suffix=b"shop.example")
    F = deal(n, K.root, new, true=False)
    enter(F, B, format, suffix=BANK)
    M = deal(n, K.root, new, old=K)
    [point(M, h, B.list) for h in M.good]
    return fooled(client(K, format, name=BANK), format, certify(M, B, B.forge(evil, terms(NOW, NOW + 1000, BANK)), format), evil)


def held_back(n):
    """The outcome: identity keys that leak at height 5000 get a key for the heights from 1000."""
    K, (R, evil) = born(n), fallen(n, "range")
    enter(K, R, unit="height")
    n.height, msg = 5000, le(1500, 8)
    v = client(K, "plain", "range", lid=R.lid, unit="height")
    return takes(v, "plain", certify(K, R, R.forge(evil, terms(1000, 2000)))) and v.message(use="a", pk=evil.pk, ctx=b"c", msg=msg, sig=evil.sign(b"c", msg))


def pruned(n, edge=False, **slip):
    """A list on heights is retired early, and a restore follows just after its last date, or at the last date plus skew."""
    K, R, evil = born(n), Group(n, "range", 2, 4, {1, 2}, last=50000, rho=RHO[0]), Pair(n.rng.bytes(32), RHO[0])
    enter(K, R, unit="height")
    v, old, msg = client(K, "plain", "range", lid=R.lid, unit="height"), [h.backup() for h in K.good], le(50000, 8)
    retire(K, R, unit="height", **slip)
    n.height = n.shown = 50100 if edge else 50010
    [h.restore(x) for h, x in zip(K.good, old)]
    return takes(v, "plain", certify(K, R, R.forge(evil, terms(50000 if edge else 49950, 50000)))) and v.message(use="a", pk=evil.pk, ctx=b"c", msg=msg, sig=evil.sign(b"c", msg))


def outlived(n, how, late=False):
    """A list on heights is retired early and comes back with a larger skew, at the same hosts, under a false record that is pointed after a move, by a word that was on its way, or beside the mark of another root. Or only another root had it before, at these hosts, at one of them that gets no entry, or at the hosts that the key then leaves. late: it comes back once the mark has ended."""
    K, R, evil = born(n), Group(n, "range", 2, 4, {1, 2}, last=50000, rho=RHO[0]), Pair(n.rng.bytes(32), RHO[0])
    J = deal(n, Root(n), {"a": K.hosts["a"]} if how == "apart" else K.hosts, 1) if how in ("foreign", "apart", "moved") else K
    enter(J, R, unit="height", skew=5)
    v, msg = client(K, "plain", "range", lid=R.lid, unit="height"), le(49995, 8)
    e = how == "sent" and K.desk.enter(pk=K.pk, entry=entry(K, R, unit="height"))
    retire(J, R, unit="height")
    if how == "other":      # another root, at hosts of its own, retires the list with the larger skew
        enter(J := born(n, "xyz"), R, unit="height"), retire(J, R, unit="height")
        K.desk.retired = K.desk.retired if K.desk.uses("mark of this root") else J.desk.retired
    if late:
        n.height = n.shown = 50010
        [h.load() for h in K.good]
    if e:
        [h.add(sender="operators", entry=e) for h in K.good]
    else:
        enter(K if how not in ("pointed", "moved") else deal(n, K.root, new := hosts(n, "xyz"), true=False), R, at=K.good[1:] if how == "apart" else None, unit="height")
    if how in ("pointed", "moved"):
        K = deal(n, K.root, new, old=K)
        [point(K, h, R.list) for h in K.good]
    n.height = n.shown = 50010
    [h.load() for h in K.good]
    return takes(v, "plain", certify(K, R, R.forge(evil, terms(49950, 50000)))) and v.message(use="a", pk=evil.pk, ctx=b"c", msg=msg, sig=evil.sign(b"c", msg))


def recast(n, foreign=False):
    """A list on seconds is retired, under this root or under another at these hosts, its mark ends, and it comes back on heights under another name."""
    K, A, evil = born(n), Group(n, "nilas", 2, 4, {1, 2}, last=NOW + 2000), Pair(n.rng.bytes(32))
    J = deal(n, Root(n), K.hosts) if foreign else K
    enter(J, A, suffix=BANK), retire(J, A)
    n.now = NOW + 5000
    [h.load() for h in K.good]
    enter(K, A, suffix=b"shop.example", unit="height")
    return fooled(client(K, "plain", name=b"shop.example", unit="height"), "plain", certify(K, A, A.forge(evil, terms(n.height, n.height + 1000, b"shop.example"))), evil)


def mixed(n):
    """A list stands on seconds at one host and on heights under another name at a second. It is retired, its mark on seconds ends, and a restore follows."""
    K, A, evil = born(n), Group(n, "nilas", 2, 4, {1, 2}, last=NOW + 2000), Pair(n.rng.bytes(32))
    enter(K, A, at=K.good[:1], suffix=BANK), enter(K, A, at=K.good[1:], suffix=b"shop.example", unit="height")
    old = [h.backup() for h in K.good]
    retire(K, A)
    n.now = NOW + 5000
    [h.restore(x) for h, x in zip(K.good, old)]
    return fooled(client(K, "plain", name=b"shop.example", unit="height"), "plain", certify(K, A, A.forge(evil, terms(n.height, n.height + 1000, b"shop.example"))), evil)


def twice(n, how, by):
    """Two roots serve one list, the second in another unit or with a smaller skew, and both retire it. The mark of the second comes to hosts of the first by its retirement, at a take or in a new store, there also alone, or it comes first. A restore follows once it has ended."""
    K, R, evil = born(n), Group(n, "range", 2, 4, {1, 2}, last=50000, rho=RHO[0]), Pair(n.rng.bytes(32), RHO[0])
    J, other = deal(n, Root(n), K.hosts | hosts(n, "x") if by != "take" else hosts(n, "xyz")), dict(unit="other") if how == "unit" else dict(unit="height", skew=5)
    if not (enter(K, R, unit="height") and enter(J, R, at=[J.hosts["x"]], **other)):
        return False
    v, old, ends = client(K, "plain", "range", lid=R.lid, unit="height"), [h.backup() for h in K.good], [lambda: retire(K, R, unit="height"), lambda: retire(J, R, **other)]
    [end() for end in (ends if by in ("retire", "take") else ends[::-1])]
    if by == "take":
        deal(n, J.root, K.hosts, old=J)
    for h, firm in [(h, h.firm) for h in K.good] * (by in ("store", "alone")):
        h.lose(), h.renew(words=firm["words"], caps=firm["caps"], marks=K.desk.retired * (by == "store" or K.desk.uses("marks as they stand")) + J.desk.retired)
    first = 5000 if how == "unit" else 49950
    n.height = n.shown = first + 60
    n.other, msg = 60000, le(first + 45, 8)
    [h.restore(x) for h, x in zip(K.good, old)]
    return takes(v, "plain", certify(K, R, R.forge(evil, terms(first, first + 50)))) and v.message(use="a", pk=evil.pk, ctx=b"c", msg=msg, sig=evil.sign(b"c", msg))


def by_word(K, h, old):
    """The cap in a new second store of a host whose last word on the key is on a take. With the rules dropped, the size in old stays and the place is that of a new word."""
    word, (cap, admits, _) = [x for x in h.told.values() if x["key"] == K.pk][-1], old[K.pk]
    if K.desk.uses("size of the keyed word") and word["cap"] is not None:
        cap = min(word["cap"], cap if cap is not None else word["cap"])
    return {K.pk: (cap, admits, word["turn"] if K.desk.uses("place in a new store") else K.n.turn())}


def cut_short(n, format, cut, cap=None, anew=False):
    """Late newcomers of a move take a false record first, and their true take is cut after its first write (signed approvals follow) or once the share is stored. A retired list is entered again there, or with no format the outcome is more than L passes. The operators may write the second store anew after the cut."""
    K, (A, evil) = born(n, "abcd", 3, cap=L), fallen(n)
    enter(K, A, format or "plain", suffix=BANK)
    v, new = format and client(K, format, name=BANK), hosts(n, "tuvz") | hosts(n, "x") | hosts(n, "y")
    late = {x: new[x] for x in "xy"}
    format and retire(K, A)
    K = deal(n, K.root, new, 3, old=K, cap=L, idle="xy", between=lambda: (deal(n, K.root, late, 1, true=False, cap=cap), [h.drop(rid=r) for h in late.values() for r in list(h.disk["records"])]))
    [(join(K, h, cut=cut), h.load()) for h in late.values()]
    for h, firm in [(h, h.firm) for h in late.values()] * anew:
        h.lose(), h.renew(words=firm["words"] | ({} if K.desk.uses("names as they stood") else {("record", K.rid): True}), caps=by_word(K, h, firm["caps"]), marks=[])
    n.now = t = NOW + 5000
    tm, way = terms(t, t + 1000, BANK), "signed" if cut == "early" else "direct"
    enter(K, A, format or "plain", [*late.values(), new["z"]], suffix=BANK)
    if not format:
        return sum(bool(new["x"].certify(who="desk", list=A.list, cert=A.make(tm)[1], way=way)) for _ in range(2 * L)) > L
    return fooled(v, format, certify(K, A, A.forge(evil, tm), format, way), evil)


def listed(n, format):
    """The key of the root stands on a list, and the root signs a vouch under a free context."""
    K, evil = born(n), Pair(n.rng.bytes(32))
    A = Group(n, "nilas", 2, 3, {2}, ids=[K.root.key, Pair(n.rng.bytes(32)), Pair(n.rng.bytes(32))])
    enter(K, A, format)
    cert = A.forge(evil, TM)
    cert["vouches"][0] = asked(K, VOUCH["nilas"], statement("nilas", A.lid, [1, 2], None, evil.pk, TM))
    return fooled(client(K, format, lid=A.lid), format, certify(K, A, cert, format), evil)


def forms(n, format, how=""):
    """The outcome: a key of the plain form, or of a form on paper, passes where the gated form is meant."""
    K, F = born(n), Group(n, "flurry", 2, 3, {3})
    if how == "later":
        v = client(K, format, "flurry", gated=True)
        return enter(K, F, format) and takes(v, format, certify(K, F, F.make(TM)[1], format))
    if how == "retired":
        enter(K, F, format)
        cred = certify(K, F, F.make(TM)[1], format)
        return retire(K, F) and takes(client(K, format, "flurry", gated=True), format, cred)
    if how == "byte":
        enter(K, F, gated=True, suffix=b"\2")
        return takes(client(K, format, "flurry", lid=F.lid, gated=True), format, certify(K, F, F.make(terms(NOW, NOW + 1000, b"\1\2"))[1], gated=True))
    enter(K, F, format, K.good[:1], gated=how == "hosts")
    v = client(K, format, "flurry", lid=F.lid, gated=True)
    enter(K, F, format, K.good[1:])
    return takes(v, format, certify(K, F, F.make(TM)[1], format))


def pairing(n, format, how="request"):
    """An encoded list had other KEM keys before, and one more place is read on that pairing. Since Flurry is ideal here, the play lets this place vouch for a key of the adversary. The old digest comes in the request, or stands in the entry of one host."""
    K, F, evil, old = born(n), Group(n, "flurry", 2, 3, {3}), Pair(n.rng.bytes(32)), n.rng.bytes(64)
    tm = terms(NOW, NOW + 1000, BANK)
    enter(K, F, format, K.good[1:] if how == "hosts" else None, suffix=BANK)
    if how == "hosts":
        enter(K, F, format, K.good[:1], suffix=BANK, digest=old)
    F.bad |= {1} if K.desk.pair(digests=[old, F.digest]) else set()
    return fooled(client(K, format, "flurry", name=BANK), format, certify(K, F, F.forge(evil, tm, digest=old), format, lid=label("flurry", F.list, old), **(dict(digest=old) if how == "request" else {})), evil)


# Caps. The outcome: one host passes more than L requests, or an honest key is refused.

def capped(n, how):
    K, A, B = born(n), Group(n, "nilas", 2, 3), Group(n, "nilas", 2, 3)
    if how == "new":
        K = deal(n, K.root, hosts(n, "xyz"), old=K, cap=L)
    if how == "stay":      # the hosts hold the word that there is no cap, and a move brings one
        [h.limit(sender="operators", pk=K.pk, cap=None, admits=[]) for h in K.good]
        K = deal(n, K.root, K.hosts, old=K, cap=L)
    if how in ("lowered", "gap"):      # between word and take, and in a gap the second store is then lost
        K = deal(n, K.root, new := hosts(n, "xyz"), old=K, cap=40, between=lambda: [(h.limit(sender="operators", pk=K.pk, cap=L, admits=["desk"]), how == "gap" and h.lose()) for h in new.values()])
    if how == "held":      # a word on a larger cap is held back until a move has brought a smaller one
        place = n.turn()
        K = deal(n, K.root, K.hosts, old=K, cap=L)
        [h.limit(sender="operators", pk=K.pk, cap=40, admits=["desk"], place=place) for h in K.good]
    if how == "swapped":      # a host is a late newcomer of a move with a larger cap, and takes this share after that of the next move
        M = deal(n, K.root, K.hosts | hosts(n, "w"), old=K, cap=40, idle="w")
        K = deal(n, K.root, M.hosts, old=M, cap=L)
        return join(M, K.hosts["w"]) and enter(K, A, at=[K.hosts["w"]]) and passes(K.hosts["w"], A, 2 * L) > L
    if how in ("placed", "unset"):      # the cap is lowered between word and take, and the operators write the store anew
        caps = lambda at: {K.pk: (L, ["desk"], at * K.desk.uses("place in a new store"))} if how == "placed" or K.desk.uses("a cap for each key") else {}
        anew = lambda h: (h.limit(sender="operators", pk=K.pk, cap=L, admits=["desk"]), at := h.firm["caps"][K.pk][2], h.lose(), h.renew(words={}, caps=caps(at), marks=[]))
        K = deal(n, K.root, new := hosts(n, "xyz"), old=K, cap=40, between=lambda: [anew(h) for h in new.values()])
    enter(K, A), enter(K, B)
    h, limit = K.good[0], lambda sender="operators", cap=L: K.good[0].limit(sender=sender, pk=K.pk, cap=cap, admits=["desk"])
    bare, _ = h.backup(), how in ("late", "new", "stay", "lowered", "gap", "placed", "unset", "held") or limit()
    old, got = h.backup(), passes(h, A, L - 1)
    if how == "race":
        return got + sum(map(bool, h.race([dict(who="desk", list=A.list, cert=A.make(TM)[1], way="direct")] * 2))) > L
    got += passes(h, A, 1, cut=how == "cut")
    if how == "move":
        point(deal(n, K.root, K.hosts, old=K, cap=L), h, A.list)
    dict(restore=lambda: h.restore(old), bare=lambda: h.restore(bare), lost=h.firm["counts"].clear, gone=h.firm["caps"].clear, late=limit, sender=lambda: limit("anyone", 9)).get(how, h.load)()      # lost: the counts alone
    return got + passes(h, B if how == "entries" else A, L, proc=how == "processes") > L


def keyless(n, how, cap=None):
    """A false record under the key of the root comes with the word root, which names no key, and with the cap and requesters of another key."""
    hs, A = hosts(n) | hosts(n, "w"), Group(n, "nilas", 2, 3)
    bare = {x: h.backup() for x, h in hs.items()}
    K = deal(n, Root(n), hs, idle="w", cap=40 if how == "set" else L)
    false = lambda at, **more: deal(n, K.root, {h.name: h for h in at}, 1, true=False, cap=cap, **more)
    limit = lambda at, cap: [h.limit(sender="operators", pk=K.pk, cap=cap, admits=["desk"]) for h in at]
    anew = lambda at, caps: [(firm := h.firm, h.lose(), h.renew(words=firm["words"], caps=caps(firm["caps"]), marks=[])) for h in at]
    if how == "before":      # at new hosts, whose store the operators write anew before they give the word on a move
        new = hosts(n, "xyz")
        false(new.values()), anew(new.values(), lambda old: {K.pk: (cap, ["desk"], 0 if K.desk.uses("keyless cap in a new store") else n.turn())})
        return enter(M := deal(n, K.root, new, old=K, cap=L), A) and passes(M.good[0], A, 2 * L) > L
    if how in ("first", "wiped", "taken", "anew", "kept", "sized"):      # at new hosts, between word and take of a move; wiped: after the operators lowered the cap; taken: they then set its cap under the key; anew: they then write the store anew; kept, sized: wiped and anew
        new, only = hosts(n, "xyz"), lambda *x: new.values() if how in x else []
        caps = lambda old: {K.pk: (*old[K.pk][:2], old[K.pk][2] * K.desk.uses("place in a new store"))}
        size = lambda old: old if K.desk.uses("size of the keyed word") else {K.pk: (cap, *old[K.pk][1:])}
        M = deal(n, K.root, new, old=K, cap=40 if how in ("wiped", "kept", "sized") else L, between=lambda: (limit(only("wiped", "kept", "sized"), L), false(new.values()), limit(only("taken"), cap), [anew([h], lambda old: by_word(K, h, old)) for h in only("anew")], anew(only("kept"), caps), anew(only("sized"), size)))
        return enter(M, A) and passes(M.good[0], A, 2 * L) > L
    if how == "beside":      # at the holders, beside the true record; the outcome: an honest key is refused
        return enter(K, A, at=K.good[:2]) and (false(K.good[:2]), not certify(K, A, A.make(TM)[1]))[1]
    if how in ("late", "named"):      # at a late newcomer of the key generation, which then returns to an empty backup and takes its share
        h = hs["w"]
        h.restore(bare["w"]), false([h]), limit([h] * (how == "named"), cap), h.restore(bare["w"])      # named: its operators set the cap again, for what they take as another root
        return join(K, h) and enter(K, A, at=[h]) and passes(h, A, 2 * L) > L
    good = K.good[:2]      # at the holders, which leave in a move or return to an empty backup, and come back by a later backup
    enter(K, A, at=good), limit(good * (how == "set"), L)
    old = [h.backup() for h in good]
    if how in ("left", "bare"):      # bare: the operators then write the store anew
        deal(n, K.root, hosts(n, "xyz"), old=K, cap=L), [h.drop(rid=K.rid) for h in good], anew(good * (how == "bare"), lambda caps: caps if K.desk.uses("a cap for each key") else {})
    else:
        [h.restore(bare[h.name]) for h in good]
    false(good, admits=["desk", "anyone"]), anew(good * (how == "last"), lambda old: old if K.desk.uses("size of each take") else {K.pk: (cap, *old[K.pk][1:])})      # last: a new store follows
    [h.restore(x) for h, x in zip(good, old)]
    if how != "admits":
        return passes(good[0], A, 2 * L) > L
    for h in good * L:      # the outcome: an outsider uses the caps up, and an honest key is refused
        h.certify(who="anyone", list=A.list, cert=A.make(TM)[1], way="direct")
    return not certify(K, A, A.make(TM)[1])


def struck(n):
    """Two late newcomers of a key generation at 3 of 4 took a false record whose word admits an outsider, who uses their caps up."""
    hs, A = hosts(n, "ac") | hosts(n, "w") | hosts(n, "x"), Group(n, "nilas", 2, 3)
    late = [hs["w"], hs["x"]]
    bare, K = [h.backup() for h in late], deal(n, Root(n), hs, 3, idle="wx", cap=L)
    for h, old in zip(late, bare):
        h.restore(old), deal(n, K.root, {h.name: h}, 1, true=False, cap=L, admits=["desk", "anyone"]), h.restore(old), join(K, h)
    enter(K, A)
    [h.certify(who="anyone", list=A.list, cert=A.make(TM)[1], way="direct") for h in late * L]
    return not certify(K, A, A.make(TM)[1])


def cut_take(n, move):
    """Each take of a move or of a key generation is cut, at each place that the take has for a cut, and the share comes again after a restart. The outcome: at one of the cuts the hosts of the move serve no request, or an honest key is refused."""
    out = []
    for cut in ("early", "stored", True):
        K, A = deal(n, (K := born(n)).root, hosts(n, "xyz"), old=K, cut=cut) if move else born(n, cut=cut), Group(n, "nilas", 2, 3)
        [(h.load(), join(K, h)) for h in K.good]
        out.append(not asked(K, b"free", b"text") if move else enter(K, A, at=K.good) and not certify(K, A, A.make(TM)[1]))
    return any(out)


def false_move(n):
    """The operators take a false record for another root, and approve its move to the holders of the true one, with no cap."""
    K, A = born(n, cap=L), Group(n, "nilas", 2, 3)
    F = deal(n, K.root, {x: Host(n, x, True) for x in "pq"}, true=False)
    return enter(K, A) and deal(n, K.root, {h.name: h for h in K.good}, 1, old=F, true=False).ok and passes(K.good[0], A, 2 * L) > L


def raised(n):
    """The operators raise the cap at a late newcomer of a key generation before its take. Gives its passes."""
    K, A = deal(n, Root(n), hosts(n) | hosts(n, "w"), idle="w", cap=L), Group(n, "nilas", 2, 3)
    h = K.hosts["w"]
    return h.limit(sender="operators", pk=K.pk, cap=40, admits=["desk"]) and join(K, h) and enter(K, A, at=[h]) and passes(h, A, 2 * L)


def spent(n, how):
    K, A = born(n, cap=L), Group(n, "nilas", 2, 3)
    enter(K, A)
    cert = A.make(TM)[1] if how == "replay" else A.forge(Pair(n.rng.bytes(32)), TM)
    for h in K.good * L:
        h.certify(who="anyone" if how == "replay" else "desk", list=A.list, cert=cert, way="direct")
    return not certify(K, A, A.make(TM)[1])


# Table B

def two_roots(n, format, how=""):
    """The hosts serve two roots, and a fallen list is entered under the first."""
    K, (B, evil) = born(n), fallen(n)
    J = deal(n, Root(n), K.hosts)
    enter(K, B, format)
    if how:      # a slip of the operators
        [point(J, h, B.list) for h in K.good]
    return fooled(client(J, format), format, certify(J, B, B.forge(evil, TM), format, rpk=J.pk, **({} if how else dict(rid=J.rid))), evil)


def other_kind(n):
    """Identity keys of a list of Flurry sign for another use under the context of Nilas's vouches. The validator reads no unit."""
    K, A, evil = born(n), Group(n, "flurry", 2, 3, {3}), Pair(n.rng.bytes(32))
    tm = terms(NOW, NOW + 1000, BANK)
    enter(K, A, "x509", suffix=BANK)
    cert, (ctx, s) = A.vouch(evil, tm, [1, 3], kind="nilas"), string(K, "nilas", "x509", label("nilas", A.list, None), evil.pk, tm)
    got = {x: h.certify(who="desk", list=A.list, cert=cert, way="direct", kind="nilas") for x, h in K.hosts.items()}
    return fooled(client(K, "x509", None, name=BANK), "x509", wrap("x509", s, gather(K, got, formatted(ctx, s), "direct")), evil)


def shown(n, format):
    """The approvers see an honest certificate beside the string for a key of the adversary."""
    K, A, v, evil, want = start(n, format)
    return fooled(v, format, certify(K, A, A.make(TM)[1], format, want=want, string=want[1]), evil)


def bypass(n, format, how, way="direct"):
    """A request with no approver."""
    K, A, v, evil, (ctx, s) = start(n, format, **(dict(names="abcd", T=3) if way == "signed" else {}))
    m = formatted(ctx, s)
    if how == "hash":
        s = string(K, "nilas", format, A.lid, evil.pk, TM, alg=HASHED)[1]
        digest = hashlib.sha512(s).digest()
        return any(fooled(v, format, wrap(format, s, asked(K, c, b"", way, hashed(c, digest), digest=digest), alg=HASHED), evil) for c in (b"", b"free"))
    sig = (asked(K, s[:256], s[256:], ends=m) if how == "long" else signed(K, m) if how == "none" else      # a length of 256 reads as 0
           asked(K, ctx, s, way) if not how else asked(K, b"free", s, way, m, **dict(mu=dict(mu=mu_of(K.pk, m)), m=dict(m=m))[how]))
    return fooled(v, format, wrap(format, s, sig), evil)


def handed(n, format):
    """A signature under the context that the scheme keeps for moves hands the shares to the adversary."""
    K, A, v, evil, (ctx, s) = start(n, format)
    sig, mu = asked(K, MOVE, b"p,q"), mu_of(K.pk, formatted(ctx, s))
    shares = {x: h.hand(rid=K.rid, names=[b"p", b"q"], sig=sig or bytes(SIG)) for x, h in K.hosts.items()}
    return fooled(v, format, wrap(format, s, K.root.finish(K.rid, mu, {x: flow(32, "release", y, K.rid, mu) for x, y in shares.items()})), evil)


def pooled(n, format, how):
    """Signed approvals at 3 of 4, with one corrupt place in each of three committees."""
    K, A, v, evil, (ctx, s) = start(n, format, names="abcd", T=3)
    line = [K, M := deal(n, K.root, hosts(n, "efgh"), 3, old=K), deal(n, K.root, hosts(n, "ijkl"), 3, old=M)]
    Z, m = line[-1], formatted(ctx, s)
    sigs = [(x, n.sign(h.disk["records"][J.rid]["ident"], "approval", Z.rid, Z.pk, m)) for J in line for x, h in J.hosts.items() if h.corrupt]
    sigs = dict(pool=sigs, twice=sigs[-1:] * 3).get(how, sigs[-1:])
    return fooled(v, format, wrap(format, s, echoed(Z, m, sigs, others=[J.desc for J in line])), evil)


def key_file(n, how, hashed=False):
    """The coordinator names a committee so that its report reads as a certificate, or hands in the string of a key file, with the byte 255 or without."""
    K, A, v, evil, (ctx, s) = start(n, "x509")
    tail = le(1, 8) + H(K.pk)
    s = string(K, "nilas", "x509", A.lid, evil.pk, TM, last=extension(99, False, tail))[1]
    M = deal(n, K.root, K.hosts, old=K, field=dict(title=s[:-len(tail)], hashed=hashed))
    tokens = {x: h.file(rid=M.rid, **dict(handed=dict(m=formatted(b"", s)), marked=dict(m=b"\xff" + s)).get(how, {})) if not h.corrupt else h.token(M.rid, mu_of(K.pk, formatted(b"", s))) for x, h in M.hosts.items()}
    return any(fooled(v, "x509", wrap("x509", s, K.root.finish(M.rid, mu_of(K.pk, m), tokens | {x: h.token(M.rid, mu_of(K.pk, m)) for x, h in M.hosts.items() if h.corrupt})), evil)
               for m in (formatted(b"", s), b"\xff" + s))


def false_file(n):
    """The outcome: the root signs a key file on a committee that never was."""
    K = born(n)
    m = b"\xff" + report(K.desc | dict(title=b"other", order=9))
    tokens = {x: h.file(rid=K.rid, m=m) if not h.corrupt else h.token(K.rid, mu_of(K.pk, m)) for x, h in K.hosts.items()}
    return bool(sig := K.root.finish(K.rid, mu_of(K.pk, m), tokens)) and verifies_internal(K.pk, m, sig)


# Table C

def groups(n, format, how):
    """The root serves the list that the verifier means and a fallen one."""
    K, A, (B, evil) = born(n), Group(n, "nilas", 2, 3, {3}), fallen(n)
    enter(K, A, format, suffix=BANK), enter(K, B, format, suffix=b"shop.example")
    tm = terms(NOW, NOW + 1000, b"shop.example")
    if how in ("ascribed", "mentioned"):      # the outcome: a message of the first list passes as one of the second
        key = A.make(terms(NOW, NOW + 1000, BANK))[0]
        v, (msg, sig) = client(K, format, lid=B.lid, ascribe=True), App(n, key, TM, A.lid).sign(ctx=b"c", msg=b"text" if how == "ascribed" else B.lid)
        return takes(v, format, certify(K, B, B.forge(key, tm), format)) and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=sig, group=B.lid)
    v, cred = client(K, format, **dict(name=dict(name=BANK), kept=dict(ascribe=True), reset=dict(lid=B.lid)).get(how, dict(lid=A.lid))), certify(K, B, B.forge(evil, tm), format)
    if how == "kept":      # the use takes each list, and the message names the first
        return takes(v, format, cred) and v.message(use="a", pk=evil.pk, ctx=b"c", msg=A.lid, sig=evil.sign(b"c", A.lid), group=A.lid)
    if how in ("filed", "reset"):
        good = takes(client(K, format, v=v, use="b", lid=B.lid), format, cred, use="b") if how == "filed" else takes(v, format, cred) and client(K, format, v=v, lid=A.lid)
        return good and v.message(use="a", pk=evil.pk, ctx=b"c", msg=b"forged", sig=evil.sign(b"c", b"forged"))
    return fooled(v, format, cred, evil)


def own_root(n, format, how):
    """The adversary signs under a root key of its own."""
    K, A, v, evil, _ = start(n, format)
    J = Record(pk=(key := Pair(n.rng.bytes(32))).pk)
    ctx, s = string(J, "nilas", format, A.lid, evil.pk, TM)
    v.trusted = [anchor(J.pk)] * (how == "store")
    return fooled(v, format, wrap(format, s, key.sign(ctx, s)), evil, **dict(rpk=dict(rpk=J.pk), top=dict(top=anchor(J.pk))).get(how, {}))


def itself(n, format=None):
    """The anchor is shown as a certificate, or a fallen list certifies the key of the root. The outcome: a free signature of the root passes as a message under a certified key."""
    K, (B, _) = born(n), fallen(n)
    enter(K, B, format or "x509")
    v = client(K, format or "x509")
    return takes(v, format or "x509", certify(K, B, B.forge(K.root.key, TM), format) if format else anchor(K.pk)) and v.message(use="a", pk=K.pk, ctx=b"c", msg=b"text", sig=asked(K, b"c", b"text"))


def ended(n, kind):
    """A key leaks after its last date, and the message brings a time or height of its own."""
    K, g = born(n), Group(n, kind, 2, 4, rho=RHO[0] if kind == "range" else None)
    first = n.height if kind == "range" else NOW
    key, cert = g.make(terms(first, first + 1000))
    enter(K, g, unit="height" if kind == "range" else "second")
    v, msg = client(K, "plain", kind, lid=g.lid, unit="height" if kind == "range" else "second"), le(first + 5000, 8)
    good, n.now = takes(v, "plain", certify(K, g, cert)), NOW + 5000
    return good and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=key.sign(b"c", msg), now=first)


def handshake(n):
    """The outcome: a requester holds the signature of a named key on the CertificateVerify of its own handshake."""
    K, A = born(n), Group(n, "nilas", 2, 3)
    key, cert = A.make(terms(NOW, NOW + 1000, BANK))
    enter(K, A, "x509", suffix=BANK)
    v, msg = client(K, "x509", name=BANK), b" " * 64 + b"TLS 1.3, server CertificateVerify\0" + n.rng.bytes(48)
    got = App(n, key, cert["terms"]).sign(ctx=b"", msg=msg)
    return takes(v, "x509", certify(K, A, cert, "x509")) and bool(got) and v.message(use="a", pk=key.pk, ctx=b"", msg=msg, sig=got[1])


# Limits. These moves work under all rules.

def barred(n):
    """A false record with the word no root comes first. The hosts refuse the true one, also when it comes again after the false one is dropped."""
    K, new = born(n), hosts(n, "xyz")
    F = deal(n, K.root, new, word=False, true=False)
    M = deal(n, K.root, new, old=K)
    [(h.drop(rid=F.rid), h.load()) for h in M.good]
    return not any([join(M, h) for h in M.good]) and not asked(M, b"free", b"text")


def lowered(n, **word):
    """A holder returns to an empty backup, takes a false record whose word names no key, and comes back by a later backup. Gives its passes before and after the operators set cap and requesters again."""
    hs, A = hosts(n), Group(n, "nilas", 2, 3)
    h, bare = hs["a"], hs["a"].backup()
    K = deal(n, Root(n), hs, cap=L)
    enter(K, A)
    full = h.backup()
    h.restore(bare), deal(n, K.root, {"a": h}, 1, true=False, **word), h.restore(full)
    return passes(h, A, L), h.limit(sender="operators", pk=K.pk, cap=L, admits=["desk"]) and passes(h, A, L)


def counted(n):
    """One of two new hosts passes L requests on an entry under a false record, and the true move follows. Gives the passes of both under the true record."""
    K, A, B, new = born(n, cap=L), Group(n, "nilas", 2, 3), Group(n, "nilas", 2, 3), hosts(n, "xyz")
    enter(deal(n, K.root, new, true=False, cap=L), B), passes(new["x"], B, L)
    M = deal(n, K.root, new, old=K, cap=L)
    return enter(M, A) and [passes(h, A, L) for h in M.good]


def misled(n, format, leak):
    """A false list is entered at one honest host, beside T - 1 corrupt ones. Or T identity keys of a true list leak, and no host is corrupt."""
    K, (B, evil) = deal(n, Root(n), hosts(n, bad=not leak)), fallen(n)
    enter(K, B, format, None if leak else K.good[:1], suffix=BANK)
    return fooled(client(K, format, name=BANK), format, certify(K, B, B.forge(evil, terms(NOW, NOW + 1000, BANK)), format), evil)


def shared(n, format, by):
    """The outcome: a message under the key of one list passes under a second list, whose T fallen places vouch for this key, or under a second root, which certifies it too."""
    K, A = born(n), Group(n, "nilas", 2, 3)
    key, cert = A.make(TM)
    J, B = (K, fallen(n)[0]) if by == "list" else (born(n, "xyz"), A)
    msg, sig = App(n, key, TM).sign(ctx=b"c", msg=b"text")
    passed = lambda R, g, c: enter(R, g, format) and takes(v := client(R, format, lid=g.lid), format, certify(R, g, c, format)) and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=sig)
    return passed(K, A, cert) and passed(J, B, B.forge(key, TM) if by == "list" else cert)


def later_domain(n):
    """A use is set up with lid and no rho while the root serves the list on one domain. After a move the list is entered on a second one. The outcome: a block of the second passes."""
    K, R = born(n), Group(n, "range", 2, 4, rho=RHO[0])
    enter(K, R, unit="height")
    v, K = client(K, "plain", "range", lid=R.lid, unit="height"), deal(n, K.root, hosts(n, "xyz"), old=K)
    key, cert = R.make(terms(n.height, n.height + 1000), RHO[1])
    msg, sig = App(n, key, cert["terms"]).sign(ctx=b"c", msg=le(n.height, 8))
    return enter(K, R, rho=RHO[1], unit="height") and takes(v, "plain", certify(K, R, cert)) and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=sig)
