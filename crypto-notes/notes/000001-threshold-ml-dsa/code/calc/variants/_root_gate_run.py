"""The network of root_gate_inputs.py: committees, entries, requests and verifiers, through a coordinator that may lie."""
from types import SimpleNamespace as Record

from _root_gate_parties import *

TM, L, BANK = terms(NOW, NOW + 1000), 3, b"bank.example"
RHO = [bytes([x]) * 32 for x in (1, 2)]


def hosts(n, names="abc", bad=1): return {x: Host(n, x, len(names) > 1 and x in names[len(names) - bad:]) for x in names}
def tell(K, h, tag, word, move=None, sender=None, cap=None, key=None, admits=("desk",)): h.told[tag] = dict(word=word, move=move, key=move or key, sender=sender or tag, marks=list(K.desk.retired), cap=cap, admits=list(admits), turn=K.n.turn())


def deal(n, root, hs, T=2, word=True, old=None, true=True, cap=None, admits=("desk",), tag=None, idle="", field={}, between=lambda: None, **more):
    """A sharing under the key of root. A false one comes from a key generation of an unfit committee or from another dealer, under a word that the operators gave for another key, and its shares sign nothing. A move needs the consent of T old holders. The word names the key in a move and in a second handing."""
    ids, shares, own = {x: n.pair("sig") for x in hs}, {x: n.rng.bytes(32) for x in hs}, n.rng.bytes(8)
    desc = dict(pk=root.key.pk, T=T, members=[(x, ids[x][1]) for x in hs], order=old.desc["order"] + 1 if old else 0, title=b"root", hashed=False, deal=tag or own, t=None, chain=root.chain) | field
    K = Record(n=n, root=root, pk=root.key.pk, hosts=hs, desc=desc, rid=H(desc), good=[h for h in hs.values() if not h.corrupt], desk=old.desk if old else root.desk if true else Desk(n), ok=False)
    if old and sum(bool(h.agree(rid=old.rid, word=word)) for h in old.hosts.values()) < old.desc["T"]:
        return old
    if true and root.held and not (old or word) and K.desk.uses("handed on as root"):      # a dealer that still holds the key
        return K
    for h in hs.values():
        tell(K, h, own, word, old and old.pk, cap=cap, key=K.pk if true and root.shares else None, admits=admits)
    root.waiting = root.waiting + [(h, own) for h in K.good] * true
    between()
    took = {x: h.take(**dict(sender=desc["deal"], desc=desc, share=shares[x], ident=ids[x][0]) | more) if x not in idle else h.enrol(sender=desc["deal"], desc=desc, ident=ids[x][0]) for x, h in hs.items()}
    if true:
        root.shares[K.rid] = T, shares
        root.held += [held(h, desc) for x, h in hs.items() if took[x] and x not in idle and not h.corrupt]
    K.ok, root.waiting, K.ids = all(took.values()), [(h, x) for h, x in root.waiting if x != own or h.name in idle or not took[h.name]], ids
    return K


def held(h, desc): return h, desc, h.firm["words"].get(h.filed(desc))      # a host, its record and the word that its take left


def join(K, h, **more):
    """A late newcomer takes its share."""
    if ok := h.take(sender=K.desc["deal"], desc=K.desc, share=K.root.shares[K.rid][1][h.name], ident=K.ids[h.name][0], **more):
        K.root.held.append(held(h, K.desc)), K.root.waiting.remove((h, K.desc["deal"]))
    return ok


def born(n, names="abc", T=2, **more): return deal(n, Root(n), hosts(n, names), T, **more)
def only(K, few): return Record(**vars(K) | dict(hosts={h.name: h for h in few}))      # the other hosts stay silent


def signed(K, m, path=b"", mu=None):
    end = mu or mu_of(under(K.desc, path), m)
    token = lambda h: (h.token(K.rid, end) if K.rid in h.disk["records"] else None) if h.corrupt else h.release(rid=K.rid, m=m, path=path, mu=mu)
    return K.root.finish(K.rid, end, {x: token(h) for x, h in K.hosts.items()})


def echoed(K, m, sigs, **more):
    return K.root.finish(K.rid, mu_of(K.pk, m), {x: h.echo(rid=K.rid, m=m, sigs=sigs, **more) for x, h in K.hosts.items()})


def gather(K, got, m, way, mu=None):
    """The signature of the root on m, after the replies got of all hosts."""
    return signed(K, m, mu=mu) if way != "signed" else echoed(K, m, [(x, y) for x, y in got.items() if y][:K.desc["T"]])


def entry(K, g, format="plain", **change):
    return dict(list=g.list, kind=g.kind, format=format, rid=K.rid, longest=2000, skew=100, suffix=b"", gated=False, digest=g.digest if g.kind == "flurry" else None, rho=g.rho, unit="second") | change


def given(K, at):
    """The marks that operators gave to the hosts of the root to which K belongs, in earlier committees too."""
    return [x for h in [*at, *K.good, *[h for h, *_ in K.root.held + K.root.waiting] * (K.desk is K.root.desk)] for x in h.given]


def enter(K, g, format="plain", at=None, sender="operators", **change):
    e = entry(K, g, format, **change)
    return (sender != "operators" or K.desk.enter(pk=K.pk, entry=e, there=given(K, at or []))) and all([h.add(sender=sender, entry=e) for h in at or K.hosts.values()])


def point(K, h, list):
    """The operators point the entry that h holds for a list to the record of K. It must meet the duties of an added one again."""
    again = [e for e in h.disk["entries"] if e["list"] == list] * K.desk.uses("duties at pointing")
    return all(K.desk.enter(pk=K.pk, entry=e, there=given(K, [h])) for e in again) and h.point(sender="operators", list=list, rid=K.rid)


def retire(K, g, **change):
    """The operators retire a list at each host that took a share of the key or has a word for a take."""
    e = entry(K, g, **change)
    if K.desk.uses("largest skew"):      # over all words that the operators gave, or with the next rule dropped over the entries that have arrived
        had = [x for _, x in K.desk.ever] if K.desk.uses("skew of words on the way") else [x for h, *_ in K.root.held for x in h.disk["entries"]]
        e["skew"] = max(x["skew"] for x in had if x["list"] == g.list)
    K.desk.retired.append(e)
    K.desk.entries = [x for x in K.desk.entries if x[1]["list"] != g.list]
    return all([h.retire(sender="operators", entry=e) for h in ([h for h, *_ in K.root.held] if K.desk.uses("retired at all hosts") else K.good) + [h for h, _ in K.root.waiting] * K.desk.uses("retired before a take")])


def string(K, kind, format, lid, pk, tm, gated=False, **more):
    """Context and string, as anyone forms them from public data."""
    first, last, note, _ = read_terms(tm)
    return (CONTEXT[kind], lid + pk + tm) if format == "plain" else (b"", x509_string(K.pk, UNIT.get(kind, b""), lid, pk, terms(first, last, note[gated:]), **more))


def wrap(format, s, sig, **more): return sig and (s + sig if format == "plain" else certificate(s, sig, **more))


def certify(K, g, cert, format="plain", way="direct", kind=None, lid=None, gated=False, want=None, who="desk", **more):
    """All hosts are asked. The coordinator wants the string for the certificate, or want."""
    ctx, s = want or string(K, kind or g.kind, format, lid or g.lid, cert["pk"], cert["terms"], gated)
    got = {x: h.certify(who=who, list=g.list, cert=cert, way=way, **more) if not h.corrupt else h.ask(rid=K.rid, way=way, ctx=ctx, msg=s) for x, h in K.hosts.items()}
    return wrap(format, s, gather(K, got, formatted(ctx, s), way))


def asked(K, ctx, msg, way="direct", ends=None, **more):
    """A request with no approver. ends is the string that the root then signs."""
    got = {x: h.ask(rid=K.rid, way=way, ctx=ctx, msg=msg, **more) for x, h in K.hosts.items()}
    return gather(K, got, ends or formatted(ctx, msg), way, more.get("mu"))


def client(K, format, kind="nilas", used=False, v=None, use="a", **settings):
    """A verifier, once the operators have named the key as a root."""
    word = lambda now: [x if K.desk.uses("named from the take") else held(h, d)[2] for h, d, x in K.root.held if (H(d) == K.rid) == now]
    v, rpk = v or Verifier(K.n), K.desk.name_root(pk=K.pk, words=word(True) + [h.told[x]["word"] for h, x in K.root.waiting] * K.desk.uses("named with late words"), earlier=word(False), used=used)
    if u := rpk and K.desk.settle(settings=dict(rpk=rpk, format=format, kind=kind) | settings):
        v.set(use=use, settings=u)
    return v


def takes(v, format, cred, use="a", **more): return bool(cred) and (v.plain(use=use, cred=cred, **more) if format == "plain" else v.x509(use=use, cert=cred, **more))


def fooled(v, format, cred, key, **more):
    """The verifier takes the credential, and then a message that only the adversary signed."""
    return takes(v, format, cred, **more) and v.message(use="a", pk=key.pk, ctx=b"c", msg=b"forged", sig=key.sign(b"c", b"forged"))


def start(n, format, hs=None, before=None, **more):
    """A root at 2 of 3 and a list of Nilas at 2 of 3, each with one corrupt place, a verifier for this list, a key of the adversary and the string for it."""
    K, A, evil = deal(n, Root(n), hs) if hs else born(n, **more), Group(n, "nilas", 2, 3, {3}), Pair(n.rng.bytes(32))
    enter(K, A, format)
    return K, A, client(K, format, lid=A.lid), evil, string(K, "nilas", format, A.lid, evil.pk, TM)


def fallen(n, kind="nilas"):
    """A list of which the adversary holds T places, with a key of its own."""
    return Group(n, kind, 2, 4, {1, 2}, rho=RHO[0] if kind == "range" else None), Pair(n.rng.bytes(32), RHO[0] if kind == "range" else None)


def passes(h, g, count, **more):
    """Requests to one host on an honest certificate. Gives the number that passed."""
    cert = g.make(TM)[1]
    return sum(bool(h.certify(who="desk", list=g.list, cert=cert, way="direct", **more)) for _ in range(count))


def life(n, names, T, way):
    """Each kind in each format, with restarts, three moves, a key file, free messages and a retired list. Gives the number of messages that passed, or None."""
    K, count = deal(n, Root(n), hosts(n, names, 0), T, cap=40), 0
    cases = [(k, f, g, x) for k in UNIT for f in ("plain", "x509") for g in ((False, True) if k == "flurry" else (False,)) for x in (b"", b"%s-%s-%d.example" % (k.encode(), f.encode(), g))]
    for turn, (kind, format, gated, note) in enumerate(cases):
        unit = "height" if format == "plain" and (kind == "range" or not note) else "second"
        g, first = Group(n, kind, 2, 4, rho=RHO[0] if kind == "range" else None), n.height if unit == "height" else NOW
        tm = terms(first, first + 1000, b"\1" * gated + note)
        key, cert = g.make(tm)
        if not (enter(K, g, format, suffix=note, gated=gated, unit=unit) and all([h.load() for h in K.good])):
            return None
        v = client(K, format, kind, lid=g.lid, rho=g.rho, gated=gated, unit=unit, ascribe=kind != "range", **(dict(name=note) if note else {}))
        app = App(n, key, tm, b"" if kind == "range" else g.lid)
        msg, sig = app.sign(ctx=b"c", msg=le(first + 5, 8) + b"block")
        cred = certify(K, g, cert, format, way, gated=gated)
        if not (takes(v, format, cred) and v.message(use="a", pk=key.pk, ctx=b"c", msg=msg, sig=sig, group=g.lid)) or v.message(use="a", pk=key.pk, ctx=b"c", msg=msg + b"!", sig=sig, group=g.lid):
            return None
        if format == "x509" and note:      # the profile of the Web PKI, and a handshake by the holder of the key
            app.lid, app.own = b"", {b"hello"}
            web = PolicyBuilder().store(Store([x509.load_der_x509_certificate(anchor(K.pk))])).time(datetime(1970, 1, 1) + timedelta(seconds=NOW)).build_server_verifier(x509.DNSName(note.decode()))
            if not (web.verify(x509.load_der_x509_certificate(cred), []) and verifies(key.pk, b"", *app.sign(ctx=b"", msg=b"hello"))):
                return None
        count += 1
        if turn in (5, 10):      # two moves in which all hosts but one stay; old records stay through the first, and go before the entries are pointed in the second
            old, stay = K, list(K.hosts.items())[len(names) > 1:]
            K = deal(n, old.root, dict(stay) | (hosts(n, "yz"[turn // 10]) if len(names) > 1 else {}), T, old=old, cap=40, field=dict(hashed=True))
            if not (K.ok and all([h.drop(rid=r) for h in K.good for r in list(h.disk["records"]) if r != K.rid and turn == 10])):
                return None
            for h in K.good:
                for e in stay[0][1].disk["entries"]:
                    if not (point(K, h, e["list"]) if h in old.good else h.add(sender="operators", entry=dict(e, rid=K.rid))):
                        return None
    late = deal(n, K.root, K.hosts | hosts(n, "w"), T, old=K, cap=40, idle="w")      # a late newcomer, and a second store that is written anew
    h, w, firm = K.good[0], late.hosts["w"], K.good[0].firm
    h.lose()
    if not (late.ok and join(late, w) and h.renew(words=firm["words"], caps=firm["caps"], marks=K.desk.retired)):
        return None
    if not (all([point(late, x, g.list) for x in K.good]) and enter(late, g, format, [w], suffix=note, gated=gated, unit=unit) and takes(v, format, cred)):
        return None
    for few in ([w, *K.good[1:T]], K.good[:T]):      # the last key again, under the last record: T signers with the newcomer, and T with the new store
        if not takes(v, format, certify(only(late, few), g, cert, format, way)):
            return None
    K = late
    m, text = b"\xff" + report(K.desc), formatted(b"other use", b"text")
    file = K.root.finish(K.rid, mu_of(K.pk, m), {x: h.file(rid=K.rid) for x, h in K.hosts.items()})
    for h in K.good:
        h.told[b"y", b"z"] = True
    given = all([h.give(rid=K.rid, names=[b"y", b"z"]) for h in K.good]) and signed(K, formatted(MOVE, b"y,z"))
    ended = retire(K, g) and not certify(K, g, cert, format, way)
    free = all(verifies(K.pk, b"other use", b"text", asked(K, b"other use", b"text", way, **x)) for x in ({}, dict(m=text, mu=mu_of(K.pk, text))))
    return count if ended and free and verifies_internal(K.pk, m, file) and K.good[0].hand(rid=K.rid, names=[b"y", b"z"], sig=given) else None


def child(K, a, ctx, msg):
    """A signature under the child of the label a."""
    for _ in range(40):
        [h.ask(rid=K.rid, way="direct", ctx=ctx, msg=msg, path=a) for h in K.good]
        if not (sig := signed(K, formatted(ctx, msg), a)) or (sig := shifted(K.pk, *derive(K.pk, K.desc["t"], K.desc["chain"], a), sig)):
            return sig


def parent(n, word=True):
    """A key whose shares may sign under children, and a label that is not void."""
    root = Root(n)
    K = deal(n, root, hosts(n), word=word, field=dict(t=root.t()))
    return K, next(a for a in (b"%d" % k for k in range(99)) if derive(K.pk, K.desc["t"], root.chain, a))
