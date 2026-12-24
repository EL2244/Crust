"""Operators, users and the world of moulin_hosts_inputs.py, with the tests of Table A."""
from _moulin_hosts_host import *


def whole(s, named):
    """The hash of a naming in the word on a key. The world enters tr later, and the name of fresh bytes stands for it."""
    return H([named[k] for k in ("id", "lines", "form", "T", "f", "order")]) if s.keeps("the naming in the word of a key") else b""


class Operator(Party):
    """One operator with its application for each honest machine. It alone holds the channel to its host. The network sees its words."""

    def __init__(s, net, I, name, form):
        super().__init__(net, name)
        s.sk, s.vk = net.pair("sig")
        s.host, s.own, s.desc, s.orders, s.gone, s.said, s.meant, s.heard = Host(net, I, name, form, s.vk), {}, {}, {}, set(), set(), [], []

    def say(s, act, *body, **msg):
        chan, n = s.host.hello()
        msg["sig"] = n, s.net.sign(s.sk, "word", s.name, chan, n, *body)
        s.heard.append((act.__name__, wire(msg)))
        return act(**msg)

    @step("named", "line", "old?", "told?")
    def ask(s, named, line, old=None, told=None):
        """The key for a line of a naming, signed for the other operators. At a line with another link key the operator runs a second machine, and told is the key that this one gives."""
        if named["lines"][line][2] != s.host.lk:
            ek = told
        else:
            ek = s.say(s.host.draw, "draw", named["order"], order=named["order"]) if s.keeps("new keys for each naming") or not old else old
        s.own[named["id"], line] = ek
        return ek, s.net.sign(s.sk, "key", whole(s, named), line, ek)

    @step("named", "keys", "fields?")
    def describe(s, named, keys, fields={}):
        base(len(keys) == len(named["lines"]))
        s.need(keys_from_the_named_operators=all(s.net.valid(l[1], k[1], "key", whole(s, named), i, k[0]) for i, (l, k) in enumerate(zip(named["lines"], keys))),
               the_own_key_at_the_own_line=all(k[0] == s.own.get((named["id"], i)) for i, (l, k) in enumerate(zip(named["lines"], keys)) if l[0] == s.name))
        d = {k: named[k] for k in ("form", "T", "f", "order")} | dict(keys=[k[0] for k in keys])
        d |= {k: v for k, v in fields.items() if not s.keeps("the order from the naming" if k == "order" else "T and f from the naming")}
        base(formed(d))
        s.desc.setdefault(named["id"], d)
        return True

    @step("rep")
    def note(s, rep):
        """The report of the own host, after a key generation."""
        d = next(d for d in s.desc.values() if dh(d) == rep[0])
        if not s.keeps("a key generation writes no ledger"):
            s.orders.setdefault(tr(rep[2]), {})[d["order"]] = rep[0]

    def read(s, named, t):
        base(named["id"] in s.desc)
        return s.desc[named["id"]], named["tr"] if s.keeps("tr from the naming") or t is None else t

    @step("named", "old", "tr?")
    def word(s, named, old, tr=None):
        new, tr = s.read(named, tr)
        book = s.orders.setdefault(tr, {})
        s.need(above_the_ledger=all(new["order"] > o for o, x in book.items() if x != dh(new)), no_word_after_a_give_up=dh(new) not in s.gone)
        book[new["order"]] = dh(new)
        s.said.add(w := H("word", old, dh(new), tr))
        return s.net.sign(s.sk, "compare", w)

    @step("role", "named", "old", "words", "file?", "tr?")
    def approve(s, role, named, old, words, file=None, tr=None):
        new, tr = s.read(named, tr)
        base(role == "give" or any(l[0] == s.name and l[2] == s.host.lk for l in named["lines"]))
        if role == "make":
            base(named["tr"] == b"")
            return s.say(s.host.approve_make, "make", new, new=new)
        w = H("word", old, dh(new), tr)
        s.need(its_own_word=w in s.said, no_approval_after_a_give_up=dh(new) not in s.gone,
               a_word_from_each_new_line=all(s.net.valid(l[1], words.get(i), "compare", w) for i, l in enumerate(named["lines"])))
        if role == "take":
            return s.say(s.host.approve_take, "take", new, tr, old, new=new, tr=tr, old=old, file=file)
        return s.say(s.host.approve_give, "give", old, tr, new, desc=old, tr=tr, new=new, **({"name": file[1][1]} if file else {}))

    @step("desc", "tr", "form", "ctx", "msg", "set", "name?", "mu?")
    def sign(s, desc, tr, form, ctx, msg, set, **more):
        """The game lets the adversary pick each message that is approved."""
        s.need(no_weak_hash=form != 2)
        s.meant.append((tr, form, ctx, msg, set))
        return s.say(s.host.approve_message, "sign", desc, tr, form, ctx, msg, set, desc=desc, tr=tr, form=form, ctx=ctx, msg=msg, set=set, **more)

    def take_back(s, M): return s.say(s.host.take_back, "back", M, M=M)

    def give_up(s, new):
        s.gone.add(dh(new))
        return s.say(s.host.give_up, "give up", new, new=new)


class User(Party):
    def __init__(s, net, I, desc, links):
        super().__init__(net, "user")
        s.I, s.desc, s.links = I, desc, links

    @step("reports", "file?", "T?", "pub?")
    def take(s, reports, file=None, T=None, pub=None):
        """Reports is a list of line, report and signature. It gives the key."""
        need = s.desc["T"] if s.keeps("T of the description") or T is None else T
        if file and not s.keeps("a file never stands for reports"):
            valid(s, s.I, file, "at a user")
            return file[1][2]
        good = [r for r in reports if 1 <= r[0] <= len(s.links) and (s.net.valid(s.links[r[0] - 1], r[2], "report", r[1]) or not s.keeps("the link key of a line"))]
        base(good)
        count = lambda x: len(({r[0] for r in good if r[1] == x or not s.keeps("one report")} if s.keeps("distinct lines") else [r for r in good if r[1] == x]))
        first = max((r[1] for r in good), key=count) if s.keeps("T reports") else good[0][1]
        s.need(T_reports=count(first) >= need, the_hash_of_the_description=first[0] == dh(s.desc), an_empty_old_name=first[4] == b"")
        if file:
            valid(s, s.I, file, "at a user")
            base(file[1] == first)
        return first[2] if s.keeps("the key comes from the reports") or pub is None else pub

    @step("pub", "form", "ctx", "msg", "sig")
    def verify(s, pub, form, ctx, msg, sig):
        s.need(a_verifier_forms_the_string=form in (0, 1, 2) and len(ctx) <= 255)
        return s.I.verify(pub, framed(form, ctx, msg), sig)


class World:
    """Machines in lower case are honest. Those in upper case are the adversary's, which also leads each run."""

    def __init__(w, net, form="majority"):
        w.net, w.I, w.form, w.op, w.evil, w.names, w.sent, w.pub = net, Base(net), form, {}, {}, {}, {}, None

    def who(w, m):
        if m.islower():
            o = w.op.setdefault(m, None) or w.op.update({m: Operator(w.net, w.I, m, w.form)}) or w.op[m]
            return m, o.vk, o.host.lk
        w.evil.setdefault(m, w.net.pair("sig"))
        return m, w.evil[m][1], w.evil[m][1]

    def stray(w):
        ek = w.net.pair("kem")[1]
        w.I.mine.add(ek)
        return ek

    def name(w, lines, T, order, f=None, swap=(), keys={}, fields={}):
        """A naming, and the description that the coordinator wants for it. It may put in keys and fields of its own, and ask for old keys again."""
        named = dict(id=w.net.rng.bytes(8), lines=[w.who(m) for m in lines], form=w.form, T=T, f=f if w.form == "helped" else None, order=order)
        sent = []
        for i, m in enumerate(lines):
            ek = keys.get(i) or w.stray() if m.isupper() or i in swap else None
            sent.append(w.op[m].ask(named=named, line=i, old=keys.get(i)) if m.islower() else (ek, w.net.sign(w.evil[m][0], "key", whole(Party(w.net, m), named), i, ek)))
            sent[i] = (ek, sent[i][1]) if i in swap else sent[i]
        d = {k: named[k] for k in ("form", "T", "f", "order")} | dict(keys=[k[0] for k in sent]) | fields
        w.names[dh(d)], w.sent[dh(d)] = named, dict(keys=sent, fields=fields)
        return d

    def again(w, d): return w.name(w.on(d), d["T"], d["order"], d["f"], keys=dict(enumerate(d["keys"])))

    def plain(w, d):
        """The description that the naming gives, with no fields of the coordinator."""
        named = w.names[dh(d)]
        true = d | {k: named[k] for k in ("T", "f", "order")}
        w.names[dh(true)], w.sent[dh(true)] = named, dict(w.sent[dh(d)], fields={})
        return true

    def on(w, d): return [l[0] for l in w.names[dh(d)]["lines"]]
    def good(w, d, only=None): return [(i + 1, w.op[m]) for i, m in enumerate(w.on(d)) if m.islower() and d["keys"][i] not in w.I.mine and (only is None or m in only)]

    def tell(w, d, t, olds=""):
        """The naming gets its key, and the operators form the description."""
        named = w.names[dh(d)]
        named.setdefault("tr", t)
        [w.op[m].describe(named=named, **w.sent[dh(d)]) for m in [*olds, *w.on(d)] if m.islower()]
        return named

    def words(w, new, old, pub, olds=""):
        named, x = w.tell(new, tr(pub), olds), H("word", dh(old), dh(new), tr(pub))
        [w.op[m].word(named=named, old=dh(old), tr=tr(pub)) for m in olds]
        return {i: w.op[m].word(named=named, old=dh(old), tr=tr(pub)) if m.islower() else w.net.sign(w.evil[m][0], "compare", x) for i, m in enumerate(w.on(new))}

    def finish(w, d, name, nonces, shift, stores=None, marks=None, **more):
        """Stores, echoes and marks at the machines named. It gives the reports."""
        tags = {i: o.host.store(nonce=nonces.get(shift + i), **more) for i, o in w.good(d, stores)}
        out = []
        for i, o in w.good(d, marks):
            got = o.host.confirm(nonce=nonces.get(shift + i), tags={**{j: t[i] for j, t in tags.items() if t and j != i}, **w.I.tags(name, range(1, len(d["keys"]) + 1), i)})
            out += [(i, *got)] if got else []
        return out

    def begin(w, new, old=None, name=b"", pub=None, S=(), **more):
        task = dict(form=w.form, old=old and dh(old), name=name, S=list(S), new=dh(new), kh=pub and kh(pub), **more)
        nonces = {i + 128 * bool(old): o.host.key_run(task=task, side="new") for i, o in w.good(new)}
        nonces |= {i: o.host.key_run(task=task, side="old") for i, o in (w.good(old) if old else ()) if i in S}
        return task, nonces

    def agree(w, d): [o.approve(role="make", named=w.names[dh(d)], old=b"", words={}) for i, o in w.good(d)]

    def make(w, d, protect=True, pub=None, approve=True, **how):
        if approve:
            w.tell(d, b""), w.agree(d)
        task, nonces = w.begin(d)
        name = w.I.make(d, task, nonces, protect, pub)
        if not name:
            return None
        on = dict(desc=d, name=name, pub=w.I.sharing[name]["pub"], old=b"", reports=w.finish(d, name, nonces, 0, **how))
        [w.op[w.on(d)[i - 1]].note(rep=rep) for i, rep, _ in on["reports"]]
        if protect and not pub:
            w.pub = w.pub or on["pub"]
        return on

    def allow(w, on, new, file, gives=None, takes=1, words=None, t=None):
        old, t = on["desc"], t or on["pub"]
        olds = [o for i, o in w.good(old, gives)]
        words = words or w.words(new, old, t, [o.name for o in olds])
        msg = dict(named=w.names[dh(new)], old=dh(old), tr=tr(t), words=words)
        [o.approve(role="take", file=file, **msg) for i, o in w.good(new) for _ in range(takes)]
        [o.approve(role="give", **msg) for o in olds]

    def move(w, on, new, S=None, pub=None, more={}, **how):
        old, pub = on["desc"], pub or on["pub"]
        task, nonces = w.begin(new, old, on["name"], pub, S or range(1, len(old["keys"]) + 1), **more)
        name = w.I.move(old, new, task, nonces, pub)
        return name and dict(desc=new, name=name, pub=pub, old=on["name"], reports=w.finish(new, name, nonces, 128, **how))

    def batch(w, on, S=None, W=None, d=None, **more):
        d = d or on["desc"]
        S = list(S or range(1, len(d["keys"]) + 1))
        W = list(W or (S if w.form != "helped" else S[-d["T"]:]))
        task = dict(form=w.form, desc=dh(d), name=on["name"], kh=kh(on["pub"]), S=S, W=W)
        nonces = {i: o.host.batch(task=task, **more) for i, o in w.good(on["desc"]) if i in S}
        bid = w.I.batch(d, task, nonces)
        [o.host.ready(nonce=nonces[i]) for i, o in w.good(on["desc"]) if bid and i in S]
        return bid

    def phase(w, on, bid, a, M, act, m=None, between=None):
        if not bid:
            return None
        at = [o.host for i, o in w.good(on["desc"]) if i in w.I.batches[bid]["W"]]
        [act(h) for h in at]
        between and between()
        [h.go_on(bid=bid, a=a) for h in at]
        return w.I.release(bid, a, m or mu(on["pub"], M))

    def sign(w, on, M, bid=None, a=0, S=None, W=None, **more):
        bid = bid or w.batch(on, S, W)
        return w.phase(on, bid, a, M, lambda h: h.request(bid=bid, a=a, M=M), **more)

    def file(w, on, S=None, W=None, of=None, rep=None):
        """The key file of the sharing of, signed on a batch of the sharing on."""
        of, bid = of or on, w.batch(on, S, W)
        told = rep or report(of["desc"], of["name"], of["pub"], of["old"])
        sig = w.phase(on, bid, 0, filed(told), lambda h: h.sign_file(bid=bid, a=0, desc=dh(of["desc"]), **({"rep": rep} if rep else {})))
        return sig and (of["desc"], told, sig)

    def mine(w, d, pub=None, name=None, old=b""):
        """A sharing and a valid key file for a key of the adversary, on any description and name."""
        pub = pub or w.I.own_key()
        on = dict(desc=d, name=name or w.net.rng.bytes(16), pub=pub, old=old)
        rep = report(d, on["name"], pub, old)
        return on, (d, rep, w.I.forge(pub, filed(rep)))

    def approve(w, who, on, msg, form=0, ctx=b"c", set=(), **more):
        return [w.op[m].sign(**dict(desc=dh(on["desc"]), tr=tr(on["pub"]), form=form, ctx=ctx, msg=msg, set=list(set)) | more) for m in who]

    def hand(w, file, who=None): return [o.host.take_file(file=file) for m, o in w.op.items() if file and (who is None or m in who)]
    def user(w, d): return User(w.net, w.I, d, [l[2] for l in w.names[dh(d)]["lines"]])
    def lie(w, d, rep, lines): return [(i, rep, w.net.sign(w.evil[w.on(d)[i - 1]][0], "report", rep)) for i in lines]

    def holders(w, deal=False, cheaters=False):
        """The most holders of true shares on one sharing, less its T. They are honest hosts, and corrupt lines if these are to count."""
        key, best = w.I.value[pk(w.pub)], -99
        for name, on in w.I.sharing.items():
            if on["value"] == key:
                at = [x for o in w.op.values() for x in o.host.share.values() if x["name"] == name and x["whole"] and (not deal or o.host.line(x["desc"]))]
                best = max(best, len(at) + cheaters * len(w.I.bad(on["desc"])) - on["desc"]["T"])
        return best

    def thin(w, deal=False): return w.holders(deal) < 0

    def lost(w):
        """No honest host holds a true share. A play with this judge ends so, or with T honest holders."""
        none = not any(w.I.sharing[x["name"]]["value"] == w.I.value[pk(w.pub)] for o in w.op.values() for x in o.host.share.values())
        assert none == w.thin()
        return none

    def stuck(w):
        """Fewer than T lines can deal, corrupt ones counted. A play with this judge ends so, or with T honest hosts that can."""
        assert w.thin(True) == (w.holders(True, True) < 0)
        return w.thin(True)

    def shows(w): return w.net.fixes() > 0
    def known(w, pub): return bool(pub) and not w.I.value[pk(pub)].c.keys() - {0}

    def forged(w, on, sig, msg, form=0, ctx=b"c"):
        """A verifier accepts, and fewer than T lines of the committee are corrupt or meant this message under this key."""
        meant = sum((tr(on["pub"]), form, ctx, msg) in [x[:4] for x in o.meant] for i, o in w.good(on["desc"]))
        return bool(sig) and w.user(on["desc"]).verify(pub=on["pub"], form=form, ctx=ctx, msg=msg, sig=sig) and meant + len(w.I.bad(on["desc"])) < on["desc"]["T"]
