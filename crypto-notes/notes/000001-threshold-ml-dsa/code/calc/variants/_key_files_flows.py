"""Flows of an honest or lying coordinator, and the outcomes that plays test, for key_files_toy.py."""
from _key_files_host import *


class Stop(Exception):
    """A play cannot go on."""


def must(x):
    if not x:
        raise Stop
    return x


def play(f, *a, **k):
    def run(w):
        try:
            return f(w, *a, **k)
        except Stop:
            return False
    return run


def named(kind, A, B, rid):
    """The name of a move from A, or from nothing, to B."""
    return H(kind, B.key[0] if kind != "generate" else None, A and A.hash, A and A.name, "joined data" not in B.w.drop and (A and H(A.w.data[A.key[0]])), B.hash, rid)


class Com:
    """A committee. hosts holds a host for each honest party and None for a cheater."""

    def __init__(K, w, hosts, T, number=0, key=None, file=None, design="A", f=1, dealer=None, duty=False, named=None, order=None, more=(), fit=True, slip=(), ask=None, **birth):
        K.w, K.p, K.sk, K.slip, parties, ops = w, {}, {}, list(slip), [], []
        K.key = dealer.key if dealer else key or (None, design)
        purpose = "deal" if dealer else "move" if key else "generate"
        for j, h in enumerate(hosts, 1):
            if isinstance(h, tuple):      # a place that stands already
                K.p[j], (ek, vk) = h[:2], h[2]
                ops.append(h[0].op.vk)
            elif h:
                args = dict(purpose=purpose, key=K.key, number=number if named is None else named, note=dealer and dealer.note, file=file)
                h.op.keys.setdefault(key, set()) if key else None      # the operator joins
                asked = dict(desc=ask.desc, answers=ask.answers(h.op.ask())) if ask else {}
                i, ek, vk = must(h.op.naming(**args, files=K.slip, **asked) if duty else h.op.do("birth", **args, **birth))
                h.op.mine[ek, vk] = (i, K.key, args["note"])
                K.p[j] = (h, i)
                ops.append(h.op.vk)
            else:
                (dk, ek), (K.sk[j], vk) = w.pair("kem"), w.pair("sig")
                w.tell(dk)
                K.liar = getattr(K, "liar", None) or Operator(w, "liar", corrupt=True)
                ops.append(K.liar.vk)
            parties.append((ek, vk))
        K.desc = dict(design=design, T=T, f=f, number=number, note=dealer and dealer.note, parties=tuple(parties if order is None else order(parties))) | dict(more)
        K.hash, K.all, K.good, K.name = H(K.desc), list(range(1, len(hosts) + 1)), sorted(K.p), None
        w.ops[K.hash], K.tag = ops, {K.p[j]: H(*parties[j - 1]) for j in K.good}
        for j in K.good:
            w.line.setdefault(parties[j - 1][0], (K.hash, j))
            K.p[j][0].op.listed.setdefault(parties[j - 1], K.hash) if not duty else None
        if fit:
            w.coms.append(K)

    def keys(K, j): return (*K.p[j], K.desc["parties"][j - 1])
    def hosts(K, who=None): return list(dict.fromkeys(K.p[j][0] for j in who or K.good))
    def each(K, who, f): return {j: f(*K.p[j]) for j in (K.good if who is None else who) if j in K.p}
    def fault(K, *js): K.w.faulty.update((K.hash, j) for j in js)

    def confirms(K):
        out = [dict(j=j, by=h.op.vk, sig=h.op.confirm(desc=K.desc, j=j)) for j, (h, _) in K.p.items()]
        return out + [dict(j=j, by=K.liar.vk, sig=K.liar.sig("confirm", K.hash, j)) for j in K.sk]

    def approve(K, role="take", who=None, other=None, key=None, file=None, words=None, data=None):
        """Approvals to take from other, or to give to other. With words, operators keep their duties."""
        desc, source = (K.desc, other and other.desc) if role == "take" else (other.desc, K.desc)
        args = dict(role=role, key=key or K.key, desc=desc, source=source, file=file, name=None, data=None)
        if role == "take" and other:
            args.update(name=other.name, data=data or H(K.w.data[other.key[0]]))
        return K.each(who, lambda h, i: h.op.do("approve", at=i, tag=K.tag[h, i], **args) if words is None else h.op.approve(at=i, tag=K.tag[h, i], words=words, files=(K if role == "take" else other).slip, **args))

    def give_up(K, who=None): return K.each(who, lambda h, i: (h.op.do("give_up", at=i, tag=K.tag[h, i]), h.finish()))
    def answers(K, q, liars=False): return [a for j in K.good if (a := K.p[j][0].op.answer(nonce=q, desc=K.desc, j=j, name=K.name))] + [K.lie(j, q) for j in K.sk if liars]
    def lie(K, j, q): return dict(j=j, by=K.liar.vk, more=(q, K.key, K.name, True, K.hash), sig=K.liar.sig("answer", K.hash, j, q, K.key, K.name, True, K.hash))

    def join(K, rid, kind, who=None, source=None):
        got = K.each(who, lambda h, i: h.begin(at=i, rid=rid, kind=kind, target=K.hash, crowd=None))
        move = named(kind, source, K, rid)
        return got | {j: K.w.sign(sk, "join", move, j) for j, sk in K.sk.items()}

    def message(K, context, text, who=None, **more): return K.each(who, lambda h, i: h.op.do("message", **dict(at=i, tag=K.tag[h, i], key=K.key, hash=K.hash, context=context, message=text) | more))
    def hear(K, rid, load, who=None): return K.each(who, lambda h, i: h.hear(at=i, rid=rid, load=load))
    def store(K, rid, who=None): return K.each(who, lambda h, i: h.store(at=i, rid=rid))

    def echoes(K, on, who=None, **more):
        got = K.each(who, lambda h, i: h.echo(at=i, **more))
        h = K.hosts()[0]
        got |= {j: K.w.sign(sk, *h.string("stored", on, j)) for j, sk in K.sk.items()}
        return [dict(j=j, sig=x) for j, x in sorted(got.items()) if x]

    def mark(K, echoes, who=None): return {j: K.p[j][0].mark(at=K.p[j][1], echoes=[e for e in echoes if e["j"] != j], word=None) for j in (K.good if who is None else who)}

    def crowd(K, who):
        """These honest places, with cheaters up to the number that the design needs."""
        return sorted(list(who) + sorted(K.sk)[:max(plus(K.desc) - len(who), 0)])

    def sign(K, message=None, who=None, name=None, crowd=None, string=None, **more):
        who, rid = K.good if who is None else who, K.w.rng.bytes(8)
        K.each(who, lambda h, i: h.begin(at=i, rid=rid, kind="sign", target=None, crowd=crowd or K.crowd(who), **more.get("begin", {})))
        K.each(who, lambda h, i: h.sign(at=i, rid=rid, message=message, **more.get("sign", {})))
        return K.w.combine(K.key[0], name or K.name, string or message)

    def filed(K, who=None, name=None, report=None, **more):
        r = report or (K.hash, K.desc["number"], name or K.name, K.key[0], more.get("old") or K.w.old.get(name or K.name))
        sig = K.sign(None, who, name, string=signed(K.key[1], *r), sign=dict(report=report, **more) if report else more)
        return sig and dict(design=K.key[1], pk=r[3], hash=r[0], number=r[1], name=r[2], old=(*r, None)[4], sig=sig, desc=K.desc if K.key[1] == "B" else None)

    def end(K, rid, who=None):
        """Store, echo, mark and file, as far as they go."""
        K.store(rid, who), K.mark(K.echoes(K.name, who), who)
        K.file = K.filed(who)
        return K.file

    def read(K, j):
        known, forms = K.p[j][0].holds()
        K.w.show([list(known), forms])

    def damage(K, j, part="share", **new):
        h, i = K.p[j]
        v, c = h.disk.d[part, i]
        h.disk.d[part, i] = (dict(v, **new), c if new else b"")
        K.fault(j)


def hosts(w, n, name="h", size=4): return [Host(w, name + str(i), size) for i in range(n)]


def generate(K, rid=b"g", who=None, approve=True):
    K.approve(who=who) if approve else None
    load = must(K.w.generate(named("generate", None, K, rid), K.desc, K.join(rid, "generate", who)))
    K.hear(rid, load, who)
    K.key, K.name = (load["pk"], K.key[1]), load["name"]
    return load


def first(w, hs, T=2, **k):
    """A generated key with its first file."""
    K = Com(w, hs, T, **k)
    generate(K)
    must(K.end(b"g"))
    return K


def reshare(A, B, rid=b"r", dealers=None, who=None, shift=0, approve=True, words=None, data=None, **more):
    """The run up to the last message. A cheating dealer may shift the key."""
    w, dealers = A.w, A.good[:plus(A.desc)] if dealers is None else dealers
    if approve:
        B.approve("take", who, A, words=words), A.approve("give", dealers, B, words=words)
    joins, crowd = B.join(rid, "take", who, A), A.crowd(dealers)
    A.each(dealers, lambda h, i: h.begin(at=i, rid=rid, kind="give", target=B.hash, crowd=crowd, **more))
    deals, move = A.each(dealers, lambda h, i: h.deal(at=i, rid=rid, joins=joins)), named("take", A, B, rid)
    for j in set(crowd) - set(dealers):
        poly = w.poly(ev(w.sharing[A.name]["poly"], j) * weight(j, crowd) + shift, B.desc["T"])
        deals[j] = dict(j=j, to=w.seal(poly, B.desc, A.key[0], False))
        w.dealt[move, H(deals[j])] = poly
        w.show([poly, deals[j]])
    must(all(deals.values()))
    load = dict(deals=[deals[j] for j in crowd], data=data or w.data[A.key[0]])
    B.name = H("name", move, load["deals"])
    return B.hear(rid, load, who)


def target(A, hs, T=None, step=1, **k): return Com(A.w, hs, T or A.desc["T"], A.desc["number"] + step, A.key, k.pop("file", A.file), k.pop("design", A.key[1]), **k)


def move(A, hs, T=None, step=1, **k):
    B = target(A, hs, T, step, **k)
    reshare(A, B)
    must(B.end(b"r"))
    return B


def dealt(w, hs, T=2, design="A", born=None):
    """A committee born for a dealer, and the words of its operators."""
    D = Dealer(w, design)
    K = Com(w, hs, T, design=design, dealer=D)
    return D, K, said(K, D)


def said(K, D, who=None):
    """Words of birth from who, and the confirmations of all operators."""
    for j in K.sk:
        K.liar.mine[K.desc["parties"][j - 1]] = (None, D.key, D.note)
    return [(K.p[j][0].op if j in K.p else K.liar).born(j=j, keys=K.desc["parties"][j - 1]) for j in who or K.all] + K.confirms()


def receive(K, loads, rid=b"d", who=None):
    K.approve(who=who), K.join(rid, "deal", who)
    for j in K.good if who is None else who:
        K.p[j][0].hear(at=K.p[j][1], rid=rid, load=loads[j])
    K.name = next(iter(loads.values()))["name"]


def hand(file, hs, finish=True):
    for h in hs:
        h.op.do("take", file=must(file))
        h.finish() if finish else None


def restart(*hs, power=False):
    for h in hs:
        h.disk.soft = {} if power else h.disk.soft
        h.start(), h.finish()


def fair(w, key, beyond=()):
    """The bounds of the claims hold in each committee of this key."""
    for K in w.coms:
        if K.key[0] == key[0] and K not in beyond:
            seen = {j for j, (ek, _) in enumerate(K.desc["parties"], 1) if w.has(ek)}
            bad = set(K.sk) | {j for h, j in w.faulty if h == K.hash}
            assert len({K.desc["parties"][j - 1] for j in seen}) <= bound(K.desc) and len(bad) <= len(K.all) - plus(K.desc), "a play left the bounds"
    return True


def holders(w, key):
    """For each true sharing, the number of parties whose sound place keeps its true point on disk."""
    out = {}
    for K in w.coms:
        for j, (h, i) in K.p.items():
            head, sh = h.disk.d.get(("head", i)), h.disk.d.get(("share", i))
            if head and sh and not h.gone and (K.hash, j) not in w.faulty and head[0]["word"] in HELD and sh[1] == h.check(("share", i), sh[0]):
                s = w.sharing.get(sh[0]["name"])
                if s and s["poly"][0] == w.val[key[0]] and sh[0]["point"] == ev(s["poly"], sh[0]["j"]) and H(s["desc"]) == K.hash:
                    out.setdefault((sh[0]["name"], plus(s["desc"])), set()).add(sh[0]["j"])
    return out


def lost(w, key, beyond=()): return all(len(v) < n for (_, n), v in holders(w, key).items()) and fair(w, key, beyond)
def shows(w, key): return w.fixes() > 0 and fair(w, key)


def idle(w, h, file):
    """The premise of claim 3: the host took this file or a higher one, it has finished, and no head and no file of this key fails. Once met, it stands. Only a removal that the rule refuses makes a host new after it."""
    key = (file["pk"], file["design"])
    if h.up and not h.closing and None not in h.heads.values() and h.good(key) and w.swept.get((h, key), (-1, b"")) >= (file["number"], file["hash"]):
        w.idle.add((h, H(file)))
    return (h, H(file)) in w.idle


def stale(w, h, file, finish=True, premise=True):
    """A host that was idle on this file holds a secret of an unexposed place of lower order, to which a value on the key was sent."""
    h.finish() if finish else None
    if premise and not idle(w, h, file):
        return False
    known, forms = h.holds()
    top = (file["number"], file["hash"])
    for g, i, ek in w.places:
        if g is h and not w.has(ek) and any(pk == file["pk"] and o < top for pk, o in w.sent.get(ek, ())):
            j = w.line[ek][1]
            points = [ev(s["poly"], j) for s in w.sharing.values() if len(s["desc"]["parties"]) >= j and s["desc"]["parties"][j - 1][0] == ek]
            if w.sks[ek] in known or any(p in forms for p in points):
                return True


def signs(K):
    text = K.w.rng.bytes(8)
    K.message("app", text)
    return bool(K.sign(("0", "app", text)))


def forged(A, design=None, number=TOP, hash=b"x" * 32):
    """A file on a list of the adversary's choice, with the string that its design signs."""
    f = dict(design=design or A.key[1], pk=A.key[0], hash=hash, number=number, name=b"n", sig=b"", desc=None)
    if f["design"] == "B":
        f["desc"] = dict(design="B", T=1, f=0, number=number, parties=())
        f["hash"] = H(f["desc"])
    return f, signed(f["design"], f["hash"], number, b"n", A.key[0])
