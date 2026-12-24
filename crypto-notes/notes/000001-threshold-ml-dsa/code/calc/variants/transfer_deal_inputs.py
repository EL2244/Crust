"""A deal on transfers (proofs/nunatak-ot-as-specified.md): holders, a dealer and takers of a key that take messages, and the plays of Tables 2a to 2c on rules of the deal.

Run:  python3 transfer_deal_inputs.py   (a few seconds)

The parties are in _transfer_deal_parties.py. Keys are 2 of 3 or 3 of 5, and the last T - 1 holders cheat unless a play says that none does.
The network sees all messages but those on the links of a batch, and may hold or repeat them. A play on progress ends with an honest network and cheaters that report truly.
A slip puts another string into the one send on a link. A stray string leaves the dealer outside all steps, beside the sends.
The key shows if a taker holds it and the view fixes it. It is lost if a taker holds it and no T honest holders sign after a restart, while the cheaters stay away. A release is false if the shares under its MACs do not rebuild the key.
"""
import sys
from itertools import combinations

from _transfer_deal_parties import *


class Land(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tries, n.links, n.under, n.out, n.true = {}, {}, {}, [], {}

    def key(n, tr): return next(k for p, k in n.keys.items() if H("tr", p) == tr)
    def fits(n, tr, at): return total(v * weight(list(at), j) for j, v in at.items()) == n.key(tr)
    def false(n): return any(o["honest"] and not n.fits(o["tr"], n.under.get((o["inst"], o["by"])) or n.under[o["inst"]]) for o in n.out)

    def signed(n, tr, msg):
        """The runs that give a signature, each with its signers."""
        runs = {}
        [runs.setdefault((o["inst"], o["a"], o["c"]), []).append(o) for o in n.out if (o["tr"], o["msg"]) == (tr, msg)]
        return [r for r in runs.values() if {o["j"] for o in r} == set(r[0]["S"]) and n.fits(tr, {o["j"]: o["s"] for o in r})]


class List:
    def __init__(c, n, T, N, bad=None, form=1, source="engine", values=False):
        c.n, c.T, c.N, c.bad = n, T, N, list(range(N - (T - 1 if bad is None else bad), N))
        c.h = [Holder(n, "h%d" % j, j in c.bad, values) for j in range(N)]
        c.good, c.D, c.values = [j for j in range(N) if j not in c.bad], Dealer(n, "dealer"), values
        c.terms = dict(list=[h.vk for h in c.h], T=T, N=N, form=form, source=source, use="first")
        c.taker, c.z = Taker(n, c.D.vk, c.terms), N - 1

    def expect(c, D=None, who=None, terms=None): [c.h[j].expect(dealer=(D or c.D).vk, terms=terms or c.terms) for j in (range(c.N) if who is None else who)]

    def start(c, words=True, D=None, **o):
        tr = (D or c.D).start(**dict(terms=c.terms) | o)
        tr and words and c.expect(D)
        return tr

    def string(c, tr, j, number=None, D=None, hello=None):
        D = D or c.D
        hello = hello or c.n.show(c.h[j].hello(dealer=D.vk))
        number = c.h[j].vk in (at := D.disk["deals"].get(tr, {}).get("terms", c.terms)["list"]) and at.index(c.h[j].vk) if number is None else number
        return c.n.show(D.send(tr=tr, number=number, **hello))

    def hand(c, tr, who=None, tell=True, D=None):
        out = {j: m and c.h[j].take(**m) for j in (range(c.N) if who is None else who) for m in [c.string(tr, j, D=D)]}      # words on the link are private
        [(D or c.D).hear(**a) for a in out.values() if a and tell]
        return out

    def grab(c, tr, number, j=None):
        m = c.string(tr, c.z if j is None else j, number)
        return m and c.h[c.z if j is None else j].take(**m)

    def stray(c, tr, number, j): return c.h[j].take(**c.n.show(c.D.stray(tr, number, **c.n.show(c.h[j].hello(dealer=c.D.vk)))))

    def ask(c, tr, number, sk, vk):
        """The adversary opens a handing under a key that it holds."""
        dk, e = c.n.pair("kem")
        c.n.tell(dk, sk), c.n.show(c.D.send(tr=tr, number=number, e=e, key=vk, sig=c.n.sign(sk, "hello", vk, c.D.vk, e)))

    def forget(c, tr, j=None): c.h[c.z if j is None else j].disk.pop((c.D.vk, tr), None)      # a cheater's own store

    def end(c, tr):
        m = c.n.show(c.D.finish(tr=tr) or tr in c.D.tested and c.D.finish(tr=tr))
        m and c.taker.take(**m)
        return bool(m)

    def ready(c, **o):
        tr = c.start(**o)
        c.hand(tr), c.end(tr)
        return tr

    def run(c, tr=None):
        """The honest course, up to the cap, where the operator gives up a deal that does not end. The name of the deal that ends."""
        for _ in range(DEALS + 1):
            if tr := tr or c.start(count=c.D.started):
                c.expect(), c.hand(tr)
                if c.end(tr):
                    return tr
                c.D.give_up(tr=tr)
            tr = None

    def batch(c, tr, S, tries=1, form=None, lie=None, D=None, number=1, old=None):
        vs = old or c.n.show([c.h[j].setup(dealer=(D or c.D).vk, tr=tr, S=S, **({} if form is None else dict(form=form))) for j in S])
        at = [c.h[j].join(v=v, values=vs, batch=number, tries=tries) for j, v in zip(S, vs)] if all(vs) else [None]
        if not all(at):
            return None
        lie and lie(at[0])
        c.vs = vs
        return at[0] if all([c.h[j].passes(v=v, inst=at[0]) for j, v in zip(S, vs)]) else None

    def message(c, inst, i, j, D=None):
        D = D or c.D
        hello = c.n.show((c.h[j].lasting if c.values else c.h[j].hello)(dealer=D.vk))
        return c.n.show(D.part(inst=inst, place=i, **hello))

    def dealt(c, tr, S, tries=1, D=None, values=True, **o):
        vs = dict(values=values) if isinstance(values, list) else dict(values=c.n.show([c.h[j].value() for j in S])) if c.values and values else {}
        if inst := (D or c.D).session(tr=tr, S=S, tries=tries, **vs | o):
            c.sent = [c.message(inst, i, j, D) for i, j in enumerate(S)]
            return inst if all([m and c.h[j].part(**m) for j, m in zip(S, c.sent)]) else None

    def prepare(c, tr, S, **o): return (c.batch if c.terms["source"] == "engine" else c.dealt)(tr, S, **o)
    def approve(c, tr, S, inst, msg, consent=None, D=None): [c.h[j].approve(dealer=(D or c.D).vk, tr=tr, msg=msg, consent=consent or c.n.rng.bytes(8), inst=inst) for j in S]
    def answer(c, S, inst, ch, a=0): return c.n.show([c.h[j].sign(inst=inst, a=a, c=ch) for j in S])

    def sign(c, tr, S, msg="m", **o):
        if inst := c.prepare(tr, S, **o):
            c.approve(tr, S, inst, msg), c.answer(S, inst, int(c.n.rng.integers(2, PRIME)))
        return bool(c.n.signed(tr, msg))

    def lost(c, tr):
        """A taker holds this key, and after a restart no set of honest holders signs, while the cheaters stay away."""
        if not (tr and c.taker.pk and H("tr", c.taker.pk) == tr):
            return False
        [h.restart() for h in c.h], c.D.crash()
        x = c.D.disk["deals"][tr]
        return not (c.terms["source"] == "engine" and x["strings"]) and not any(c.sign(tr, list(S), "late") for S in combinations(c.good, c.T))

    def shown(c): return bool(c.taker.pk) and c.n.reads(c.n.keys[c.taker.pk])
    def mixed(c): return [0] + c.bad      # one honest signer beside all cheaters

    def twice(c, tr, inst, again, close=True):
        """The honest signer answers two challenges, if the part comes to it again."""
        S = c.mixed()
        c.approve(tr, [0], inst, "m"), c.answer([0], inst, 5)
        c.h[0].close(inst=inst) if close else None
        inst = again() or inst
        c.approve(tr, [0], inst, "m"), c.answer([0], inst, 7)
        return c.shown()

    def other(c, tr=None, **change):
        """A dealer of the cheaters, with a false deal under this name."""
        Z = Dealer(c.n, "other", True)
        own = Z.start(terms=c.terms)
        if tr:
            x = Z.disk["deals"][tr] = Z.disk["deals"].pop(own)
            pk = c.h[c.z].disk[c.D.vk, tr]["pk"]
            x.update(pk=pk, state="open")
            [y.update(pk=pk, kept=H("kept", tr, j, c.T, c.N, y["s"]), **change) for j, y in enumerate(x["strings"])]
        return Z


def tear(h, at, **change): h.disk[at].update(change)
def zero(A, tr, j): return lambda inst: A.n.links.update({(inst, A.z, j): (A.h[A.z].vk, Lin(1), Lin(0))})


def planted(n, T, N, how):
    """A cheater knows the name from its own string, and deals falsely under it to holder 0."""
    A = List(n, T, N)
    tr = A.start(words=how != "no word")
    A.expect(who=A.bad), A.hand(tr, A.bad)
    Z = A.other(tr, **(dict(dealer=A.D.vk) if how != "no word" else {}))
    m = A.string(tr, 0, D=Z)
    A.h[0].take(**m)
    A.expect(), A.hand(tr), A.end(tr)
    if how != "release":
        return A.D.disk["deals"][tr]["state"] == "dropped"
    def lie(inst):      # the false shares of this deal pass under its keys
        for j in A.bad:
            y = Z.disk["deals"][tr]["strings"][j]
            n.links[inst, j, 0] = A.h[j].vk, y["s"], y["macs"][0]
    A.sign(tr, A.mixed(), lie=lie)
    return bool(A.taker.pk) and n.false()


def crossed(n, T, N, how):
    """After the key is given out, a second dealer that the host serves deals under the same name. A word for its record reaches the true one."""
    A = List(n, T, N)
    tr = A.ready()
    Z, S = A.other(tr), A.mixed()
    A.expect(Z, [0]), A.hand(tr, [0], False, Z)
    if (Z.vk, tr) not in A.h[0].disk:      # its application gives no word for a record that it lacks
        return False
    inst = A.batch(tr, S)
    A.approve(tr, [0], inst, "theirs", D=Z), A.approve(tr, A.bad, inst, "theirs"), A.answer(S, inst, 5)
    return bool(n.signed(tr, "theirs"))


def thief(n, T, N, how):
    """A key of a link leaks: that of the dealer after the end, or that of holder 0 after its report."""
    A = List(n, T, N)
    if how == "holder":
        tr = A.start()
        A.hand(tr, A.good), A.hand(tr, A.bad, False)
        A.ask(tr, 0, A.h[0].lsk, A.h[0].vk)
        A.hand(tr, A.bad), A.end(tr)
        return A.shown()
    tr = A.ready()
    Z = A.other(tr, dealer=A.D.vk)
    Z.disk["lsk"], Z.vk = A.D.disk["lsk"], A.D.vk
    A.hand(tr, [0], False, Z)
    return A.lost(tr)


def slip(n, T, N, how):
    """The string of number 1 slips to the link of holder 0, or that of number 0 slips or strays to the link of a cheater. The operator gives up a deal with a stray string."""
    A = List(n, T, N)
    first, tr = A.D.backup(), A.start()
    if how == "honest":
        A.D.slip = (0, 1)
        A.hand(tr), A.hand(tr), A.end(tr)
        return A.lost(tr) or A.shown()
    if how in ("again", "mark", "bytes", "seeds", "older"):      # the cheater asks again, on the same handing, or in a second deal
        A.D.slip, hello = (A.z, 0), n.show(A.h[A.z].hello(dealer=A.D.vk))
        A.string(tr, A.z, hello=hello)
        how == "mark" and A.D.crash()
        how == "bytes" and (A.h[A.z].take(**A.string(tr, A.z, hello=hello)), A.h[A.z].disk[A.D.vk, tr]["j"] == A.z or A.forget(tr))
        how == "seeds" and A.D.give_up(tr=tr)
        how == "older" and A.D.load(first)
        tr = how in ("seeds", "older") and A.start(count=A.D.started) or tr
        A.hand(tr), A.end(tr)
        return A.shown()
    A.stray(tr, 0, A.z), A.forget(tr)
    if how == "early":
        A.hand(tr, A.good, False), A.taker.own(pk=A.h[0].disk[A.D.vk, tr]["pk"]), A.hand(tr, A.bad), A.D.give_up(tr=tr)
        return A.shown()
    A.hand(tr)
    old = A.D.backup()
    how == "between" and A.D.finish(tr=tr)
    how == "unseen" or A.D.give_up(tr=tr)
    how == "crash" and A.D.crash()
    if how == "recount":      # the word on counts comes in the process that started under the note
        A.D.load(old, True), A.D.recount(count=A.D.started)
    if how in ("copy", "lift", "note", "rests"):
        A.D.load(old, how == "note")
        how != "note" and A.D.start(terms=A.terms, count=A.D.started)      # this ends the note
        how == "rests" and A.D.crash()
        how == "lift" and A.D.lift(tr=tr, word=True, mark=dict(body=dict(A.terms, pk=A.D.disk["deals"][tr]["pk"]), sig=n.rng.bytes(32)))
    A.end(tr)
    return A.shown() and (how != "between" or tr in A.D.gone)      # a mark before the word is a limit, and no win


def terms(n, T, N, how):
    """The dealer is given a lower threshold, a list with one key twice, the stock form, or deals sessions; or a taker is handed a string of another list or of a cheater."""
    A = List(n, T + (how == "lower"), N, T - 1 + (how == "lower"), form=int(how != "stock"))
    if how == "lower":
        tr = A.D.start(terms=dict(A.terms, T=T))
        A.expect(), A.hand(tr), A.end(tr)
    if how == "twice":
        A.terms["list"][0] = A.h[A.z].vk
        if tr := A.start(words=False):
            A.expect(who=range(1, N)), A.hand(tr, range(1, N)), A.forget(tr)
            (a := A.grab(tr, A.z)) and A.D.hear(**a)
            A.end(tr)
    if how == "stock":
        return A.lost(A.ready())
    if how == "keeps":
        t = dict(A.terms, source="dealer")
        tr = A.D.start(terms=t)
        A.expect(terms=t), A.hand(tr), A.end(tr), A.D.read()
    if how == "use":
        t = dict(A.terms, use="second")
        tr = A.D.start(terms=t)
        A.expect(terms=t), A.hand(tr), A.end(tr)
        return bool(A.taker.pk)
    if how == "list":
        B = List(n, T, N, N)
        B.D, B.taker = A.D, A.taker
        B.ready()
    if how == "forged":
        Z = A.other()
        x = list(Z.disk["deals"].values())[0]
        body = dict(A.terms, pk=x["pk"])
        A.taker.take(body=body, sig=Z.signed("key", body))
    return A.shown()


def fault(n, T, N, how):
    """A fault at holder 0, a crash after its report, a clock, or too few reports. The dealer then erases."""
    A = List(n, T, N)
    tr = A.start()
    A.h[0].fault = how
    A.hand(tr, range(how == "few", N))
    how == "crash" and A.h[0].restart()
    how == "clock" and A.h[0].timeout()
    A.end(tr)
    return A.lost(tr)


def stuck(n, T, N, how):
    """With nobody corrupt, deals are dropped or do not end."""
    A = List(n, T, N, 0)
    if how == "early":
        for _ in range(DEALS):
            (tr := A.start(words=False)) and A.D.disk["deals"][tr] and A.hand(tr, [0])
            if A.D.disk["deals"][tr]["state"] == "open":
                break
        return not A.run(tr if A.D.disk["deals"][tr]["state"] == "open" else None)
    if how in ("uses", "stale"):      # words for another use, or for an older list, stand
        A.expect()
        t = dict(A.terms, use="second") if how == "uses" else dict(A.terms, list=A.terms["list"][:-1] + [n.pair("sig")[1]])
        while (tr := A.D.start(terms=t)) and (A.hand(tr, [0]), A.D.disk["deals"][tr]["state"] != "open")[1]:
            pass
        return not tr
    if how in ("spent", "spent on terms"):      # the string meets no word, or a word on another list, and the right word comes later
        how == "spent" or A.expect(who=[0], terms=dict(A.terms, list=A.terms["list"][:-1] + [n.pair("sig")[1]]))
        tr = A.start(words=False)
        A.hand(tr, [0]), A.expect(), A.hand(tr), A.hand(tr)
        return not A.end(tr) and A.D.disk["deals"][tr]["state"] == "open"
    take = lambda m: (a := A.h[0].take(**m)) and A.D.hear(**a)
    if how in ("late", "lost"):      # an empty string overtakes the string of holder 0, whose handing stays open or has met its timeout
        while tr := A.start():
            m = A.string(tr, 0)
            how == "lost" and A.h[0].timeout()
            A.hand(tr), take(m), A.hand(tr)
            if A.end(tr):
                return False
            A.D.give_up(tr=tr)
        return n.refused[-1][2] == "cap on deals"
    tr = A.start()
    if how == "crash":      # the dealer restarts, the opening of holder 0 comes again, and the empty string on this handing overtakes the late one
        hello = n.show(A.h[0].hello(dealer=A.D.vk))
        m = A.string(tr, 0, hello=hello)
        A.D.crash(), take(A.string(tr, 0, hello=hello)), take(m), A.hand(tr)
        return not A.end(tr)
    if how == "torn":      # the operator gives up what does not end
        A.h[0].fault = "share"
        return not A.run(tr)
    said = A.hand(tr, tell=False)
    if how == "unheard":
        A.hand(tr)
        return not A.end(tr)
    A.D.give_up(tr=tr)
    for _ in range(DEALS - 1):
        tr = A.start()
        A.D.hear(**said[0]), A.hand(tr)
        if A.end(tr):
            return False
    return not A.start() and n.refused[-1][2] == "cap on deals"


def hole(n, T, N, how):
    """Zeros in the keys of holder 0 for a cheater, made at the dealer before its hash or in the store of the holder. The cheater then offers a false share with a zero MAC."""
    A = List(n, T, N)
    A.D.hole = (how, 0, A.z) if how != "store" else None
    tr = A.ready()
    if how == "store":
        tear(A.h[0], (A.D.vk, tr), keys=A.h[0].disk[A.D.vk, tr]["keys"] | {A.z: ZERO})
    A.taker.pk and A.sign(tr, A.mixed(), lie=zero(A, tr, 0))
    return n.false()


def lower(n, T, N, how):
    """A dealt key of 3 of 5 loads with the threshold 2, at two signers and at the dealer."""
    A = List(n, 3, 5, form=0, source="dealer")
    tr = A.ready()
    [tear(A.h[j], (A.D.vk, tr), T=2) for j in [0, A.z]]
    A.D.disk["deals"][tr]["terms"] = dict(A.terms, T=2)
    A.sign(tr, [0, A.z])
    return n.false()


def counted(n, T, N, how):
    """More attempts or deals than the cap."""
    dealer = how.startswith("dealer")
    A = List(n, T, N, form=int(not dealer), source="dealer" if dealer else "engine")
    if how in ("deals", "copy", "torn", "crash"):
        old = A.D.backup()
        for i in range(DEALS + 1):
            if tr := A.start(count=A.D.started):
                (A.hand(tr, A.bad, False), A.D.crash()) if how == "crash" else A.D.give_up(tr=tr)
            how == "copy" and i == 1 and A.D.load(old)
            how == "torn" and i == 1 and A.D.disk["count"].clear()
        return A.D.started["first"] > DEALS
    tr = A.start()
    for _ in range(N + 1 if how in ("removed", "names") else 0):      # the report is held back, and the record tears and is removed
        A.hand(tr, range(1, N)), A.expect(who=[0]), A.hand(tr, [0], False)
        [A.prepare(tr, A.mixed(), tries=2) for _ in range(TRIES)]
        (A.D.vk, tr) in A.h[0].disk and (tear(A.h[0], (A.D.vk, tr), count=-1), A.h[0].remove(dealer=A.D.vk, tr=tr))
        how == "names" and A.h[0].names.clear()
    A.expect(), A.hand(tr), A.end(tr)
    for i in range(3 * TRIES):
        j = A.good[i % len(A.good)] if how == "part" else 0
        A.prepare(tr, [j] + A.bad, tries=2)
        how == "hole" and tear(A.h[0], (A.D.vk, tr), count=0)
        how.endswith("restart") and A.h[0].restart()
    return sum(n.tries.get(A.taker.pk, {}).values()) > TRIES


def outside(n, T, N, how):
    """The engine runs on a key in the stock form, or on a key whose dealer deals sessions."""
    A = List(n, T, N, form=int(how == "source"), source="dealer")
    tr = A.ready()
    inst = A.batch(tr, A.mixed(), form=1)
    inst and (A.approve(tr, A.mixed(), inst, "m"), A.answer(A.mixed(), inst, 5))
    return bool(n.signed(tr, "m"))


def consent(n, T, N, how):
    """An approval moves to the next batch, or from the key of a dealer of the cheaters to the true key."""
    A = List(n, T, N, source="dealer" if how == "parts" else "engine")
    tr, S = A.ready(), A.mixed()
    if how in ("engine", "parts"):
        Z = A.other()
        tz = next(iter(Z.disk["deals"]))
        A.expect(Z), A.hand(tz, D=Z), Z.finish(tr=tz), Z.finish(tr=tz)
        one, two = A.prepare(tz, S, D=Z), A.prepare(tr, S)
        A.approve(tz, [0], one, "m", b"c", Z), A.h[0].move(consent=b"c", inst=two), A.approve(tr, A.bad, two, "m"), A.answer(S, two, 7)
        return bool(n.signed(tr, "m"))
    one = A.batch(tr, S)
    two = A.batch(tr, S, number=2, old=A.vs)
    A.approve(tr, S, one, "m", b"c")
    how == "after" and A.answer(S, one, 5)
    A.h[0].move(consent=b"c", inst=two), A.approve(tr, A.bad, two, "m"), A.answer(S, two, 7), A.answer(S, one, 5)
    return len(n.signed(tr, "m")) > 1


def pooled(n, T, N, source):
    """With nobody corrupt, approvals on batches of other sets move to one batch of a set that no word named."""
    A = List(n, T, N, 0, source=source)
    tr, S = A.ready(), list(range(T))
    last = A.prepare(tr, S)
    for j in S:
        one = A.prepare(tr, [j] + list(range(N - T + 1, N)))
        A.approve(tr, [j], one, "m", b"c"), A.h[j].move(consent=b"c", inst=last)
    A.answer(S, last, 5)
    return bool(n.signed(tr, "m"))


def retired(n, T, N, values, how=""):
    """A dealer of sessions retires the key, holder 0 removes its record, and its machine is read. A copy of the dealer may come back."""
    A = List(n, T, N, form=0, source="dealer", values=values)
    tr, S, h = A.start(), A.mixed(), A.h[0]
    A.hand(tr)
    early, _, mark = A.D.backup(), A.end(tr), A.D.finish(tr=tr)
    old = A.D.backup() if how in ("marked", "cut") else early
    A.dealt(tr, S), A.D.retire(tr=tr), h.remove(dealer=A.D.vk, tr=tr), h.read()
    how and A.D.load(old, how == "cut")
    how == "open" and A.D.lift(tr=tr, mark=mark, word=False)
    if inst := A.D.session(tr=tr, S=S, tries=1):
        dk, e = n.pair("kem")
        n.tell(dk), n.show(A.D.part(inst=inst, place=0, e=e, key=h.vk, sig=n.sign(h.lsk, "hello", h.vk, A.D.vk, e)))
        [A.message(inst, i, j) for i, j in enumerate(S) if i]
    return A.shown()


def again(n, T, N, how):
    """A string strays unnoticed and the key is given out. A second key follows, and the first signed string comes again, to the old taker or to a new one."""
    A = List(n, T, N)
    old, tr = A.D.backup(), A.start()
    new = A.D.start(terms=A.terms) if how in ("open", "holds") else None
    A.stray(tr, 0, A.z), A.forget(tr), A.hand(tr), A.end(tr)
    mark = A.D.finish(tr=tr)
    if how == "old":
        A.D.retire(tr=tr), A.taker.retire(tr=tr)
    else:
        how == "copy" and (A.D.load(old), A.D.recount(count=A.D.started))
        new = new or A.D.start(terms=A.terms)
        A.expect(), A.hand(new)
        if not A.D.finish(tr=new):      # the operator takes another use
            A.terms = dict(A.terms, use="second")
            new = A.start()
            A.hand(new)
        A.D.retire(tr=tr)
        A.taker = Taker(n, A.D.vk, A.terms)
        how == "holds" and A.end(new)
    A.taker.take(**mark)
    return A.shown()


def swapped(n, T, N):
    """Two strings stray to each other's links, and the network is honest."""
    A = List(n, T, N)
    tr = A.start()
    A.stray(tr, 0, A.z), A.forget(tr)
    A.D.hear(**A.stray(tr, A.z, 0))
    A.hand(tr), A.end(tr)
    return A.shown()


def adopted(n, T, N):
    """A cheater forms a copy with false shares for a deal that rests."""
    A = List(n, T, N, form=0, source="dealer")
    tr = A.ready()
    mark, x = A.D.finish(tr=tr), copy.deepcopy(A.other(tr).disk["deals"][tr])
    x.update(state="marked"), x.update(hash=sealed(x))
    old = A.D.backup()
    A.D.disk["deals"][tr]["map"] = {}
    A.dealt(tr, A.mixed()), A.D.lift(tr=tr, word=True, mark=mark, old=x), A.D.lift(tr=tr, word=True, mark=mark, old=old["deals"][tr])
    return A.lost(tr)


def named(n, T, N):
    """In the first form the network hands the dealer the same values twice, and holder 0 holds two signers under one name."""
    A = List(n, T, N, form=0, source="dealer")
    tr, vs = A.ready(), [n.rng.bytes(32) for _ in range(T)]
    [A.dealt(tr, A.mixed(), **dict(values=vs)) for _ in range(2)]
    return len(A.h[0].signers) > len({g["sid"] for g in A.h[0].signers.values()})


def large(n, T, N):
    """With nobody corrupt, one session takes the whole part of each signer."""
    A = List(n, T, N, 0, form=0, source="dealer")
    tr = A.ready()
    [A.dealt(tr, [(i + k) % N for k in range(T)], tries=TRIES // N) for i in range(0, N, T)]
    return A.lost(tr)


def read(n, T, N, how):
    """A read after the end: of the dealer, or of holder 0 once its record is removed."""
    A = List(n, T, N)
    tr = A.start()
    how == "copy" and A.D.backup()
    if how == "lift":      # one copy outlived the mark
        A.hand(tr)
        old, _ = A.D.backup(), A.end(tr)
        mark = A.D.finish(tr=tr)
        A.D.load(old), A.D.lift(tr=tr, word=True, mark=mark), A.D.read()
        return A.shown()
    if how == "dropped":
        A.hand(tr), A.D.give_up(tr=tr)
    tr = A.run(None if how == "dropped" else tr)
    if how == "holder":
        A.batch(tr, A.mixed()), A.h[0].remove(dealer=A.D.vk, tr=tr), A.h[0].read()
    else:
        A.D.read()
    return A.shown()


def points(n, T, N, how):
    """A cheater gets the string of number 0 beside its own, after a tear of map and marks at the dealer, or on a link under a new key."""
    A = List(n, T, N)
    tr = A.start()
    A.hand(tr, A.bad, False)
    if how == "torn":
        x, key = A.D.disk["deals"][tr], A.h[A.z].vk
        x["map"][key] = 0
        x["sent"].discard(key)
        A.grab(tr, 0)
    else:
        A.ask(tr, 0, *n.pair("sig"))
    A.hand(tr), A.end(tr)
    return A.shown()


def late(n, T, N, how):
    """A dealer of sessions meets a refusal after its string has left, or loses its disk."""
    A = List(n, T, N, form=0, source="dealer")
    tr = A.start()
    A.hand(tr)
    old, _ = A.D.backup(), A.end(tr)
    how == "crash" and A.D.crash()
    if how == "copy":
        mark = A.D.finish(tr=tr)
        A.D.load(old), A.D.recount(count=A.D.started), A.D.lift(tr=tr, word=True, mark=mark)
    else:
        A.D.hear(**A.h[A.z].say("refuse", A.D.vk, tr))
    return A.lost(tr)


def parts(n, T, N, how, values=False):
    """One part, or one nonce, reaches holder 0 twice, or a cheater reads or bends it."""
    A = List(n, T, N, form=0, source="dealer", values=values)
    tr, S = A.ready(), A.mixed()
    if how in ("stranger", "asked", "shares"):
        Z = A.other(tr, form=0) if how == "stranger" else None
        Z and Z.disk["deals"][tr].update(state="marked")
        if how == "asked":
            inst = A.D.session(tr=tr, S=S, tries=1)
            [A.message(inst, i, j) for i, j in enumerate([A.z] + A.bad)]
            return A.shown()
        A.dealt(tr, S, D=Z, **(dict(shares={A.z: Lin(1)}) if how == "shares" else {}))
        inst = next(iter((Z or A.D).open), None)
        A.approve(tr, [0], inst, "m"), A.answer([0], inst, 5)
        return n.false() if how == "shares" else A.shown()
    A.values = dict(handed=False, valued=True).get(how, values)      # the other form of delivery than the builds have: no values on a handing, or values on the link that repeats
    inst = A.dealt(tr, S, values=how != "bare")
    inst = inst or next(iter(A.D.open))
    take = lambda m: m and A.h[0].part(**m)
    again = dict(dict.fromkeys(("replay", "held", "bare", "handed", "valued"), lambda: take(A.sent[0])), stored=lambda: A.h[0].restart(),
                 resend=lambda: take(A.message(inst, 0, 0)), crash=lambda: (A.D.crash(), take(A.message(inst, 0, 0)))[1], seed=lambda: A.dealt(tr, S))[how]
    return A.twice(tr, inst, again, how != "held")


def waiting(n, T, N, how, values):
    """Holder 0 restarts between its opening or value and the part, or after the part, and the part comes again."""
    A = List(n, T, N, form=0, source="dealer", values=values)
    tr, S, h = A.ready(), A.mixed(), A.h[0]
    vs = dict(values=[A.h[j].value() for j in S]) if values else {}
    inst = A.D.session(tr=tr, S=S, tries=1, **vs)
    m = A.message(inst, 0, 0)
    how == "before" and h.restart()
    return bool(h.part(**m)) and A.twice(tr, inst, lambda: (h.restart(), h.part(**m))[1])


def honest(T, N, how):
    def run(n):
        keeps = how in ("dealt", "values", "lift", "torn", "programmed")
        A = List(n, T, N, form=int(not keeps or how == "programmed"), source="dealer" if keeps else "engine", values=how == "values")
        tr = A.start()
        old = A.D.backup()
        if how == "retry":
            A.hand(tr, tell=False), A.D.crash(), [h.restart() for h in A.h]
        if how == "lost":      # each string is lost once, and its sealed bytes leave again
            hello = [h.hello(dealer=A.D.vk) for h in A.h]
            ms = [[A.string(tr, j, hello=hello[j]) for j in range(N)] for _ in range(2)]
            [A.D.hear(**h.take(**m)) for h, m in zip(A.h, ms[1])]
            if ms[0] != ms[1]:
                return False
        if how == "slip":
            A.D.slip = (0, 1)
        if how == "copy":
            A.hand(tr, [0, 1]), A.D.load(old)
        if how == "lift":
            A.hand(tr)
            old = A.D.backup()
        first, tr = tr, A.run(tr)
        ok = [tr, (tr == first) == (how not in ("slip", "copy"))]
        if how == "lift":
            mark = A.D.finish(tr=tr)
            A.D.load(old), A.D.recount(count=A.D.started), ok.append(A.D.lift(tr=tr, word=True, mark=mark))
        if how == "torn":
            mark, old = A.D.finish(tr=tr), A.D.backup()
            A.D.disk["deals"][tr]["map"] = {}
            ok += [not A.dealt(tr, A.mixed()), A.D.lift(tr=tr, word=True, mark=mark, old=old["deals"][tr])]
        [h.restart() for h in A.h], A.D.crash(), keeps or A.D.read(True)
        S = list(range(T))      # one release, and then a second approval that moves to the next batch
        one, two = A.prepare(tr, S, tries=2), A.prepare(tr, S)
        A.approve(tr, S, one, "x"), A.answer(S, one, 3), A.approve(tr, S, one, "y", b"c")
        ok += [A.h[j].move(consent=b"c", inst=two) for j in S] + [A.answer(S, two, 4), n.signed(tr, "x"), n.signed(tr, "y")]
        return all(ok) and all(A.sign(tr, list(S), "m%d" % i) for i, S in enumerate((range(T), range(N - T, N), A.mixed()))) and not A.shown() and not n.false()
    return run


def sizes(play, *a): return [lambda n, T=T, N=N: play(n, T, N, *a) for T, N in ((2, 3), (3, 5))]


TABLE = (("dealer from link", "the dealer comes from the link: a false record under the true names, and the deal is dropped", sizes(planted, "dealer")),
         ("dealer from link, compare", "the same with no test of the digest: a false release", sizes(planted, "release")),
         ("word needed", "a string needs a word: a false record bars the true one", sizes(planted, "no word")),
         ("one record, word names dealer", "one record for a name, with approvals that name no dealer: a forgery", sizes(crossed, "")),
         ("own number, compare", "the own number, with no test of the digest: the key is lost", sizes(slip, "honest")),
         ("terms equal, terms of taker", "the terms of the word, with a taker that tests none: the key shows", sizes(terms, "lower")),
         ("length", "the length of a record: a false release", sizes(hole, "short")), ("no zero delta", "no zero key: the same", sizes(hole, "zero")),
         ("no replacing", "nothing is replaced: the key is lost, once the key of the dealer has leaked", sizes(thief, "dealer")), ("report at retry", "a report at a retry: the deal does not end", sizes(stuck, "unheard")),
         ("silent with no word", "no refusal before the word: the cap is used up", sizes(stuck, "early")),
         ("silent on empty", "no refusal of an empty string that overtakes a late one: the same", sizes(stuck, "late")),
         ("handing stays", "its handing stays open: after a crash of the dealer the deal does not end", sizes(stuck, "crash")),
         ("store before report", "the record is stored first: the key is lost", sizes(fault, "crash")), ("report from store", "the report reads the store: the same", sizes(fault, "disk")),
         ("whole record", "it covers the whole record: the same", sizes(fault, "list")),
         ("load hash", "the hash at a load: the cap is passed", sizes(counted, "hole")), ("load hash, no zero delta", "the same with a zero key: a false release", sizes(hole, "store")),
         ("load hash, dealer hash", "the same at both ends of dealt sessions: a release under a lower threshold", sizes(lower, "")[:1]),
         ("source at setup", "the engine runs on its own source only: both sources serve one key", sizes(outside, "source")),
         ("source at setup, form from record", "the same with the form from the message: the engine signs on a key in the stock form", sizes(outside, "stock")),
         ("cap on attempts", "the cap on attempts: it is passed", sizes(counted, "plain")), ("part of the cap", "a part of it for each holder: the same", sizes(counted, "part")),
         ("count first", "the count is raised first: the same", sizes(counted, "restart")), ("count at a part", "parts count too: the same", sizes(counted, "dealer")),
         ("same record", "a move stays on its record: a forgery", sizes(consent, "engine") + sizes(consent, "parts")),
         ("same set", "and on its set: a signature by a set that no word named", sizes(pooled, "engine") + sizes(pooled, "dealer")),
         ("hash of names, once a link", "removed names lie under a hash, with a dealer that sends again: the cap is passed", sizes(counted, "names")),
         ("names stay, once a link", "a removed name stays, with such a dealer: the same", sizes(counted, "removed")), ("word by use, silent on other terms", "a word names its use, with a refusal on other terms: the cap is used up", sizes(stuck, "uses")),
         ("silent on other terms", "no refusal on other terms: the same", sizes(stuck, "stale")),
         ("old signer goes", "the old signer goes: two signatures on one consent", sizes(consent, "moved")), ("none after release", "no move after a release: the same", sizes(consent, "after")),
         ("no own erasure", "no erasure on a clock: the key is lost", sizes(fault, "clock")), ("removal ends work", "a removal ends sessions: a later read gives the key", sizes(read, "holder")),
         ("distinct keys, once a link", "distinct keys in the list, with a dealer that sends again: the key shows", sizes(terms, "twice")), ("stock needs sessions", "the stock form needs dealt sessions: the key is lost", sizes(terms, "stock")),
         ("cap on deals", "the cap on deals: it is passed", sizes(counted, "deals")), ("deal before string", "deal and count are stored first: the same", sizes(counted, "crash")),
         ("fresh seeds", "fresh seeds for a deal, after a slip and a copy from before the deal: the key shows", sizes(slip, "older")),
         ("fresh seeds, new name", "the same with no copy, and no test that its name is new", sizes(slip, "seeds")),
         ("dealer hash", "the hash at each read: the same", sizes(points, "torn")),
         ("link of number", "the link of the number: the same", sizes(points, "asked")), ("link marked first", "the mark of a link is stored first: the same", sizes(slip, "mark")),
         ("same bytes", "only the sealed bytes leave again: the same", sizes(slip, "bytes")),
         ("once a link", "one string for a link: a slip, or a key of a link that leaks later, gives the key", sizes(slip, "again") + sizes(thief, "holder")),
         ("report names deal", "a report names its deal: the cap is used up", sizes(stuck, "old")), ("compare", "the digest is compared: the key is lost", sizes(fault, "share")),
         ("drop stored", "the drop is stored at once: the key shows", sizes(slip, "crash")), ("no drop after mark", "no drop after the mark: the key is lost", sizes(late, "refusal")),
         ("open at mark, drop erases", "a mark on an open deal only, with digests that outlive a drop: the key shows", sizes(slip, "word")), ("one act", "test and mark are one act: the same", sizes(slip, "between")),
         ("all reports", "N reports: the key is lost", sizes(fault, "few")), ("mark before string", "the mark is stored first: the same", sizes(late, "crash")),
         ("seeds go", "seeds go: a later read of the dealer gives the key", sizes(read, "plain")), ("strings go", "strings go: the same", sizes(read, "plain")), ("copies go", "copies go: the same", sizes(read, "copy")),
         ("copy rests", "a copy rests: the key shows", sizes(slip, "copy")), ("rests last", "rests are stored: the same", sizes(slip, "rests")),
         ("note rests again, note bars mark", "both rules under the note, after a crash before the rests: the same", sizes(slip, "note")),
         ("note rests again, rests before note ends", "the first of them, with rests that are not stored before the note ends: the same", sizes(slip, "recount")),
         ("marked copy rests", "a copy with the mark rests: a later read of a holder gives a retired key", sizes(retired, False, "marked")), ("note rests again", "it rests at each start under the note: the same", sizes(retired, False, "cut")),
         ("word at lift", "a word ends a rest: the same", sizes(retired, False, "open")),
         ("own backup", "on its own backup: the key is lost", sizes(adopted)), ("new use, use at mark", "one key for a use, at the start and at the mark: a new taker takes the retired key", sizes(again, "new")),
         ("use at mark", "at the mark, with two open deals: the same", sizes(again, "open")), ("uses again", "spent uses come again after a copy: the same", sizes(again, "copy")),
         ("refusal drops", "a refusal drops the deal: the key shows", sizes(swapped)),
         ("not retired", "no retired key: the old taker takes it", sizes(again, "old")), ("use at mark, key stays", "a key stays, with two keys for a use: the retired key replaces it", sizes(again, "holds")),
         ("no values, name is new", "first form, no values and a new name: two signers under one name", sizes(named)),
         ("rest keeps", "rest erases nothing: the key is lost", sizes(late, "copy")),
         ("count again", "the count of deals comes again: the cap is passed", sizes(counted, "copy")), ("hash of the count", "it lies under a hash: the same", sizes(counted, "torn")),
         ("end of rest erases", "the end of a rest erases on the engine: a later read of the dealer gives the key", sizes(read, "lift")),
         ("retire ends all", "a retired deal serves no more: a later read of a holder gives the key", sizes(retired, False) + sizes(retired, True)), ("link keys go", "keys of a link that repeats go with the record: the same", sizes(retired, True)),
         ("signature", "the signature of the dealer: the key shows", sizes(terms, "forged")), ("terms of taker", "the terms of the taker: the same", sizes(terms, "list")),
         ("source of taker", "the source: a later read of the dealer gives the key", sizes(terms, "keeps")), ("use of taker", "the use: the key of another use is taken", sizes(terms, "use")),
         ("caller waits", "a caller waits for the string: the key shows", sizes(slip, "early")),
         ("size of session", "the size of a session: a few requests use up the counts", sizes(large)),
         ("fresh session seed", "a fresh seed for a session: the key shows", sizes(parts, "seed") + sizes(parts, "seed", True)), ("own shares", "shares from its own store: a false release", sizes(parts, "shares")),
         ("parts in memory", "parts in its memory only: the key shows", sizes(parts, "crash")), ("link of place", "the link of the place: the same", sizes(parts, "asked")), ("part once", "a part leaves once: the same", sizes(parts, "resend")),
         ("opening ends", "an opening ends at one part: the same", sizes(parts, "replay")), ("delivery from record, opening ends", "the form of delivery from the build, with such an opening: the same in the second form", sizes(parts, "handed", True)),
         ("own value", "the own value: the same", sizes(parts, "replay", True)), ("value forgotten", "it is forgotten: the same", sizes(parts, "replay", True)),
         ("sender, digest", "the dealer of the record, with no digest of the share: the same", sizes(parts, "stranger")), ("part in memory", "a part is not stored: the same", sizes(parts, "stored")),
         ("delivery from record, opening needed", "the form of delivery, with a part in the first form that is taken on the link that repeats: the same", sizes(parts, "bare", True)),
         ("distinct keys, link named by key", "distinct keys in the list, with a mark for each number in place of each key: the same", sizes(terms, "twice")))
IDLE = (("one record", "one record alone", sizes(crossed, "")), ("word names dealer", "the dealer in an approval alone", sizes(crossed, "")), ("own number", "the own number alone", sizes(slip, "honest")),
        ("terms equal", "the terms of the word alone", sizes(terms, "lower")), ("form from record", "the form from the record alone", sizes(outside, "stock")),
        ("new use", "the use at the start alone", sizes(again, "new")), ("word by use", "the use in a word alone", sizes(stuck, "uses")),
        ("names stay", "removed names alone", sizes(counted, "removed")), ("hash of names", "their hash alone", sizes(counted, "names")), ("distinct keys", "distinct keys alone", sizes(terms, "twice")),
        ("open at mark", "an open deal at the mark alone", sizes(slip, "word")), ("note bars mark", "the bar on a mark alone", sizes(slip, "note")), ("rests before note ends", "rests before the end of the note alone", sizes(slip, "recount")), ("key stays", "a key that stays alone", sizes(again, "holds")),
        ("no values", "no values alone", sizes(named)), ("name is new", "the new name of a part alone", sizes(named) + sizes(parts, "held")), ("mismatch drops", "the drop at a false report", sizes(stuck, "torn")), ("drop erases", "the erasure at a drop alone", sizes(read, "dropped") + sizes(slip, "word")),
        ("openings die", "an opening in memory", sizes(waiting, "before", False) + sizes(waiting, "after", False)), ("values die", "a value in memory", sizes(waiting, "before", True) + sizes(waiting, "after", True)),
        ("new name", "the new name alone", sizes(slip, "seeds")),
        ("delivery from record", "the form of delivery alone", sizes(parts, "handed", True) + sizes(parts, "bare", True) + sizes(parts, "valued")),
        ("own signature", "the signature that ends a rest", sizes(slip, "lift")), ("sender", "the sender of a part alone", sizes(parts, "stranger")), ("digest", "the digest of the share alone", sizes(parts, "stranger")),
        ("opening needed", "the opening for the first form alone, at a build of the second form", sizes(parts, "bare", True)), ("link named by key", "the key as the name of a link alone", sizes(terms, "twice")))

good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(T, N, how) for T, N in ((2, 3), (3, 5)) for how in ("plain", "retry", "lost", "slip", "copy", "dealt", "values", "programmed", "lift", "torn")], Land)
    for text, plays in (("a stray string with no drop gives the key", sizes(slip, "unseen")), ("with nobody corrupt, strings that come after the timeout of their handings use up the cap", sizes(stuck, "lost")),
                        ("a string that meets no word, or a word on other terms, spends its link, and the deal does not end", sizes(stuck, "spent") + sizes(stuck, "spent on terms"))):
        won = sum(bool(p(Land(i))) for i, p in enumerate(plays))
        check("limit, under all rules: %s: %d of %d" % (text, won, len(plays)), won == len(plays))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
