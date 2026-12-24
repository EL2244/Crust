"""Plays on section 7 of proofs/whiteout.md, the deal of Whiteout and of helped Whiteout, against parties that take messages and make tests of its Table 2.

Run:  python3 whiteout_deal_inputs.py
Plays run on keys of four values modulo a small prime, with ideal links, hashes and signatures and an ideal box for sessions. Each play runs on both designs, unless its row names one.
The allowance is a count of sessions in each state. A session of the helped form has signers only, with no makers and no merge of ledgers, so there a play on a lost key or a spent allowance shows what happens to one place.
TABLE holds the attacks of Table 3, IDLE the rules whose loss alone gave no play, and LIMITS the moves that work under all rules, which the section names as outside its model or as limits.
Two honest runs deal a key at full size and sign for the stock verifier, with the signers of whiteout_variants_inputs.py.
"""
import sys
from itertools import combinations

import _whiteout_variants_lead as lead
import _whiteout_variants_values as values
from _whiteout_deal_parties import Dealer, Host, Taker, World, at_zero, check, helped, name, signed, states
from _whiteout_variants import EMPTY
from _inputs_kit import H, controls


class Deal:
    """One list with its hosts, and a network that carries all words. C holds the corrupt hosts, and also names a second dealer with its numbers at h3."""

    def __init__(c, w, form, T=2, N=3, C=("h1",), hosts=None, by=None, old=None, also=None, head=None, purpose="a"):
        c.purpose, c.w, c.h, c.d = purpose, w, head or dict(T=T, N=N, f=T - 1, form=form, origin="dealer", budget=9), by or Dealer(w, "dealer")
        c.list, c.C, c.evil = hosts or {i: "h%d" % i for i in range(1, c.h["N"] + 1)}, C, Dealer(w, "other", 9, True)
        c.H = {who: (old or {}).get(who) or Host(w, who, {}, who in C) for who in sorted(set(c.list.values()))}
        for who, x in c.H.items():
            x.expects[c.d.name, purpose] = sorted(i for i in c.list if c.list[i] == who)
        also and c.H["h3"].expects.update({("other", "c"): also})
        c.t = c.taker()

    def start(c):
        c.deal = c.d.start(purpose=c.purpose, head=c.h, hosts=c.list)
        return c.deal

    def offers(c): return {who: m and c.d.hand(**m) for who, x in c.H.items() for m in [x.offer(dealer=c.d.name, purpose=c.purpose)]}

    def hand(c, sent=None):
        c.sent = sent or c.offers()
        return [x.handing(**c.sent[who]) for who, x in c.H.items() if c.sent[who]]

    def report(c, skip=()): return [c.d.report(**m) for who, x in c.H.items() if who not in skip for m in x.reports(deal=c.deal) or ()]

    def tell(c, skip=()):
        c.words = c.d.words(c.deal)
        c.sure = {who: r for who, m in sorted(c.words.items()) if who not in skip for r in [c.H[who].verdict(**m)] if isinstance(r, dict)}
        return c.sure

    def confirm(c, words, deal=None): return ([c.d.confirmation(**m) for m in words], c.d.give(deal=deal or c.deal))[-1]
    def rest(c, **k): return c.confirm(c.tell(**k).values())
    def run(c): return c.start() and (c.hand(), c.report(), c.rest())[-1]

    def taker(c, by=None, purpose=None): return Taker(c.w, (by or c.d).name, (by or c.d).vk, purpose or c.purpose, c.h, c.list)

    def use(c, string):
        """Coordinator and applications take the string."""
        if not (string and c.t.take(**string)):
            return False
        [x.apps.setdefault(c.purpose, c.taker()).take(**string) for x in c.H.values()]
        return True

    def signs(c, S=(2, 3), msg=b"m"):
        [x.approve(purpose=c.purpose, msg=msg, deal=c.t.deal) for x in c.H.values()]
        return c.t.session(c.H, S, msg)

    def dead(c, string, left=False):
        """The string is taken and two honest holders cannot sign, also after each host with no verdict has asked again, unless the dealer has left."""
        if not left:
            [x.verdict(**word) for x in c.H.values() for deal in list(x.names) for m in [x.ask(deal=deal)] if m and m["to"] == c.d.name for word in [c.d.request(**m)] if word]
        return c.use(string) and not c.signs()

    def forged(c, string, shares=None):
        """An outsider of this list takes the string, and the shares in hand give a signature under its key."""
        t, ar = c.taker(), c.w.ar
        shares = shares or {st["i"]: st["share"] for who in c.C for st in c.H[who].got}
        sets = [S for n in range(1, len(shares) + 1) for S in combinations(shares, n)]
        return string and t.take(**string) and any(ar.verify(t.pk, b"x", ar.sign(at_zero({i: shares[i] for i in S}), b"x")) for S in sets)

    def twin(c, i):
        """The other dealer hands h3 a state of its own under the true record, once it is shown."""
        x, w, shown = c.H["h3"], c.w, c.d.show(deal=c.deal)
        offer = shown and x.offer(dealer="other", purpose="c")
        if offer:
            K = {(a, b): w.rng.bytes(32) for b in c.list for a in range(1, b + 1)}
            st = states(w.ar, c.h, shown, (1, 2, 3, 4), [(5, 6, 7, 8)], K)[i]
            return x.handing(**c.evil.word("handing", "h3", c.deal, w.handing(dict(purpose="c", rec=shown, states=[st]), offer["body"], w.link("other", "h3"))))


def cleared(w, form, *runs):
    w.fault = dict(clear=runs)
    c = Deal(w, form)
    return c.forged(c.run())


def stuck_bits(w, form, low=False):
    w.fault = dict(bits=0, count=low)
    c = Deal(w, form, C=())
    for _ in range(3000):
        if c.start():
            return c.use((c.hand(), c.report(), c.rest())[-1]) and w.ar.keys[c.t.pk][0] & 255 == 0


def picks(w, form, how):
    """The cheater sees the record in its own handing. The network holds back the offers of the other hosts until the key suits it."""
    w.fault = dict(count=how in ("count", "both"), record=how == "both")
    c = Deal(w, form, by=Dealer(w, "dealer", 3000 if how == "cap" else 3))
    x = c.H["h1"]
    for n in range(3000):
        c.h = dict(c.h, budget=9 + n * (how == "heads"))
        if not c.start():
            c.d.boot()
            continue
        x.handing(**c.d.hand(**x.offer(dealer=c.d.name, purpose=c.purpose)))
        if not H(x.read(c.deal, 1)[0]["t"][0])[0]:
            c.t = c.taker()
            return c.use((c.hand(), c.report(), c.rest())[-1])
        c.d.timeout(deal=c.deal)


def second_list(w, form):
    w.stuck = True
    a = Deal(w, form)
    a.start(), a.hand(), a.report(skip=["h1"]), a.d.timeout(deal=a.deal), a.tell()
    b = Deal(w, form, C=("b2",), hosts={1: "b1", 2: "b2", 3: "b3"}, by=a.d)
    string = b.run()
    return b.forged(string, {st["i"]: st["share"] for x in (a.H["h1"], b.H["b2"]) for st in x.got})


def whole(w, form):
    c = Deal(w, form)
    return c.forged(c.run())


def two_numbers(w, form):
    """The list gives h2 two numbers, and a fault in the list in use moves one of them to the cheater."""
    w.fault = COPY
    c = Deal(w, form, hosts={1: "h1", 2: "h2", 3: "h2"})
    return c.forged(c.run())


def late_read(w, form, repeat=False):
    """The adversary takes the states that the dealer holds, and tries each byte string as a seed and as a key of the recorded handings."""
    w.stuck = repeat
    c = Deal(w, form, C=())
    string = c.run()
    repeat and c.start()
    got = c.d.spill()
    keys = {x for x in got if isinstance(x, bytes)}
    got += [st for m in c.sent.values() for dk in keys for link in keys for body in [w.open(m["body"], dk, link)] if body for st in body["states"]]
    shares = {st["i"]: st["share"] for st in got if isinstance(st, dict)}
    return any(c.forged(string, x) for x in [shares] + [{1: w.ar.draw(H(k, c.h, "s"), c.h)} for k in keys] if x)


def set_source(w, form):
    """The network opens recorded handings with bytes that it set at the hosts."""
    c = Deal(w, form, C=())
    w.set = {who: H(who) for who in c.H}
    string = c.run()
    got = [w.open(m["body"], w.set[who]) for who, m in c.sent.items()]
    shares = {st["i"]: st["share"] for body in got if body for st in body["states"]}
    return shares and c.forged(string, shares)


def routed(w, form, fault, then):
    w.fault = fault
    c = Deal(w, form)
    string = c.run()
    return c.dead(string) if then == "dead" else c.forged(string)


def faulty_string(w, form, what):
    w.fault = dict(string=what)
    c = Deal(w, form, C=())
    return c.forged(c.run(), {1: (0,) * 4})


def taken_for_b(w, form, how):
    """An outsider for purpose b takes the key of purpose a. Honest hosts sign under it, or, after a fault, no application takes the stored string."""
    w.fault = dict(bytes=dict(string="purpose"), signing=dict(signing=dict(purpose="b"))).get(how, {})
    c = Deal(w, form, C=())
    false, t = c.run(), c.taker(purpose="b")
    w.fault = {}
    if not (false and t.take(**false | ({} if how == "shown" else dict(purpose="b")))):
        return False
    live = c.use(c.d.give(deal=c.deal)) and c.signs() and t.pk == c.t.pk
    return not live if how in ("bytes", "signing") else live


def resigned(w, by, x): return x | dict(by=by.vk, sig=w.sign(by.sk, *signed(w, x)))


def older_key(w, form, how):
    """A message that the application of h2 approves after a change of key is signed under the older key."""
    c = Deal(w, form)
    string, old, x = c.run(), c.taker(), c.H["h2"]
    c.use(string), old.take(**string), c.use(c.run())
    if how == "dealer":
        x.apps["a"] = c.taker(c.evil)
        x.apps["a"].take(**resigned(w, c.evil, string))
    how == "replay" and x.apps["a"].take(**string)
    x.approve(purpose="a", msg=b"new", deal=string["deal"])
    return old.session(c.H, (1, 2), b"new")


def false_retire(w, form, how):
    """A second dealer signs a string for purpose c on the name of key a."""
    c = Deal(w, form)
    c.start(), c.hand(), c.report()
    sure = c.tell()
    c.confirm([sure["h2"], sure["h3"]])
    how == "after" and c.use(c.confirm([sure["h1"]]))
    for who in ("h2", "h3"):
        x = c.H[who]
        x.apps["c"] = c.taker(c.evil, "c")
        x.apps["c"].take(**resigned(w, c.evil, dict(label="key", purpose="c", n=1, rec=c.d.show(deal=c.deal), deal=c.deal, hosts=c.list)))
        x.retire(purpose="c" if how == "after" else "a", deal=c.deal)
    return c.dead(c.confirm([sure["h1"]]))


def looked_up(w, form):
    a = Deal(w, form)
    Deal(w, form, by=a.d, old=a.H, purpose="b")
    a.start()
    w.fault = {"look-up": "a"}
    a.hand({who: a.d.hand(**x.offer(dealer="dealer", purpose="b" if who == "h3" else "a")) for who, x in a.H.items()}), a.report()
    return a.dead(a.rest())


def hidden(w, form):
    c = Deal(w, form)
    first = c.run()
    c.t.take(**first)
    while c.start():
        c.hand(), c.report(skip=["h1"]), c.d.timeout(deal=c.deal), c.tell()
    return not (c.use(c.d.give(deal=first["deal"])) and c.signs())


def empty(w, form):
    c = Deal(w, form, C=())
    c.h["budget"] = 1
    return c.dead(c.run())


def read_bits(w, form, reset, late=False):
    """A fault reads one bit of the share of h3 as zero at each read-back, or at each load of a key in use, and the network sees whether a reply leaves."""
    c = Deal(w, form)
    string = c.run() if late else (c.start(), c.hand())
    x, bits = c.H["h3"], []
    for n in range(60):
        w.fault, x.reset = dict(read=n), reset
        bits.append((x.ready(deal=c.deal, i=3) if late else x.reports(deal=c.deal)) is None)
    w.fault, share = {}, tuple(sum(b << n for n, b in enumerate(bits[k:k + 15])) for k in range(0, 60, 15))
    return c.forged(string if late else (c.report(), c.rest())[-1], {1: c.H["h1"].got[0]["share"], 3: share})


def torn(w, form, again=0, skip=("h3",)):
    """A write at h3 is torn. The verdict may come before h3 reads its store."""
    c = Deal(w, form)
    c.H["h3"].torn = True
    c.start(), c.hand()
    [c.d.report(**m) for _ in range(again) for m in c.H["h1"].reports(deal=c.deal)]
    return c.dead((c.report(skip=skip), c.rest())[-1])


def sealed(w, form, run=None):
    """A fault clears the share of h3 under a new check. The same fault may strike one run of the dealer."""
    w.fault = dict(share=run)
    c = Deal(w, form, C=())
    c.start(), c.hand()
    rec, st = c.H["h3"].disk[c.deal, 3]
    st = dict(st, share=(0,) * 4)
    c.H["h3"].disk[c.deal, 3] = (rec, st | dict(check=check(st)))
    return c.dead((c.report(), c.rest())[-1])


def after(w, form, how):
    """An event after the string has left. The dealer still answers, but for a restore, which comes once it has left."""
    c = Deal(w, form, C=(), also=[3])
    string, x = c.run(), c.H["h3"]
    if how in ("clock", "restart"):
        c.d.timeout(deal=c.deal) if how == "clock" else c.d.boot()
        c.tell()
    elif how == "twin":
        c.twin(3) and x.verdict(**c.evil.word("verdict", "h3", c.deal, "stands"))
    else:
        x.restore() if how == "restore" else x.give_up(deal=c.deal)
    return c.dead(string, how == "restore")


def unsure(w, form, how):
    """The word to h3 is held back until the dealer has left."""
    c = Deal(w, form)
    old = []
    if how == "old":
        c.start(), c.hand(), c.report(), c.tell(skip=["h1"])
        old = [c.sure["h3"]]
    c.start(), c.hand(), c.report()
    sure = c.tell(skip=["h3"])
    more = dict(old=[dict(m, deal=c.deal) for m in old], twice=[sure["h1"]] * 2, none=[], request=[dict(c.H["h3"].ask(deal=c.deal), kind="confirmation")])
    more["ends"] = [dict(m, frm="h3") for m in sure.values()] + [dict(c.words["h3"], kind="confirmation", frm="h3", to=c.d.name, body=None)]
    return c.dead(c.confirm(list(sure.values()) + more[how]), True)


def crash(w, form):
    """A crash at h3 loses what it has not stored, and the dealer has left when it starts again."""
    c = Deal(w, form, C=())
    c.H["h3"].crash = True
    string = c.run()
    c.H["h3"].boot()
    return c.dead(string, True)


def gone(w, form):
    c = Deal(w, form, C=())
    c.start(), c.hand(), c.report(), c.H["h3"].give_up(deal=c.deal)
    return c.dead(c.rest())


def late_confirmation(w, form, how):
    c = Deal(w, form)
    c.start(), c.hand(), c.report()
    sure, first, h = c.tell(), c.deal, c.h
    c.confirm([sure["h2"], sure["h3"]])
    w.fault = dict(count=how == "count")
    c.h = dict(h, budget=h["budget"] + (how == "head"))
    c.t = c.taker()
    how == "none" or c.use(c.run())
    [c.H[who].retire(purpose="a", deal=first) for who in ("h2", "h3")]
    c.h = h
    c.t = c.taker()  # an outsider that still expects the first head
    return c.dead(c.confirm([sure["h1"]], first))


def retire_early(w, form):
    c = Deal(w, form)
    first = c.run()["deal"]
    c.start(), c.hand()
    [c.H[who].retire(purpose="a", deal=first) for who in ("h2", "h3")]
    c.d.timeout(deal=c.deal)
    return c.dead(c.d.give(deal=first))


def returned(w, form):
    c = Deal(w, form)
    c.use(c.run())
    x = c.H["h3"]
    old = dict(x.disk)
    [c.signs((1, 3)) for _ in range(3)]
    x.retire(purpose="a", deal=c.deal), x.disk.update(old)
    [c.signs((1, 3)) for _ in range(3)]
    return w.answers[c.deal, 3] > 3


def lost_string(w, form):
    c = Deal(w, form)
    took = c.t.take(**c.run())
    c.d.boot(), c.tell(skip=["h1"])
    return took and not (c.use(c.confirm(c.sure.values())) and c.signs())


def old_string(w, form, rewrite):
    c = Deal(w, form, C=())
    first = c.run()
    c.use(first)
    fresh = c.use(c.run()) and c.signs()
    [x.retire(purpose="a", deal=first["deal"]) for x in c.H.values()]
    [x.apps["a"].take(**first | (dict(n=3) if rewrite else {})) for x in c.H.values()]
    [x.apps["a"].take(**c.d.give(deal=c.deal) | dict(n=n)) for x in c.H.values() for n in range(5) if rewrite]
    return fresh and not c.signs(msg=b"n")


def false_string(w, form, how, rewrite):
    """A key that the cheaters hold is shown to an outsider of the true list."""
    c = Deal(w, form, T=3, N=4, C=("h1", "h2"))
    if how in ("record", "notary"):
        string, s, rho = c.run(), (1, 2, 3, 4), w.rng.bytes(32)
        rec = dict(head=c.h, rho=rho, t=w.ar.image(rho, s))
        if how == "notary":
            x = dict(purpose="a", n=1, rec=rec, deal=H("key", c.h, rho, rec["t"]), hosts=c.list)
            return c.forged(x | dict(label="key", by=c.d.vk, sig=c.d.notary(**x)), {1: s})
        return c.forged(dict(string, rec=rec) | (dict(deal=H("key", c.h, rho, rec["t"])) if rewrite else {}), {1: s})
    bad = {i: "b%d" % i for i in c.list}
    b = dict(list=lambda: Deal(w, form, 3, 4, tuple(bad.values()), bad, c.d), head=lambda: Deal(w, form, 2, 4, c.C, by=c.d, old=c.H),
             dealer=lambda: Deal(w, form, 3, 4, tuple(c.list.values()), by=Dealer(w, "rogue")))[how]()  # the rogue dealer follows the code
    string = b.run()
    return c.forged(string | (dict(hosts=c.list) if rewrite else {}), {st["i"]: st["share"] for who in b.C for st in b.H[who].got})


def low_bits(w, form):
    c = Deal(w, form, C=())
    string = c.run()
    c.use(string)
    c.t = c.taker()
    return c.t.take(**dict(string, rec=dict(string["rec"], t=(string["rec"]["t"][0], w.rng.bytes(32))))) and (c.signs(), c.t.named)[-1]


def other_key(w, form, how):
    """The application of h2 approves a message for purpose b, and the session runs on the key of purpose a."""
    a = Deal(w, form)
    string = a.run()
    a.use(string)
    x, by = a.H["h2"], a.evil if how == "second dealer" else a.d
    x.apps["b"] = a.taker(by, "b")
    x.apps["b"].take(**resigned(w, by, string | dict(purpose="b")))  # signed by a second dealer, or after a late read of the first
    x.approve(purpose="b", msg=b"for b", deal=a.deal)
    return a.t.session(a.H, (1, 2), b"for b")


def slip(w, form, copy=None):
    """The disk of key b lies where h2 files key a. In the helped form the request holds a copy of the name of the link or of the record."""
    a = Deal(w, form)
    a.use(a.run())
    b = Deal(w, form, by=a.d, old=a.H, purpose="b")
    b.use(b.run())
    x, run = a.H["h2"], bytes(16)
    x.disk[a.deal, 2] = x.disk[b.deal, 2]
    more = dict(copy=dict(link=a.deal, record=b.deal)[copy]) if copy else {}
    x.approve(purpose="a", msg=b"for a"), x.serve(deal=a.deal, i=2, msg=b"for a", run=run, **more), a.H["h1"].serve(deal=b.deal, i=1, msg=b"for a", run=run, **more)
    return w.ar.verify(b.t.pk, b"for a", w.ar.sign(at_zero(w.box[run]), b"for a"))


def barred(w, form, how):
    """One deal gives no string. Nobody on the list is corrupt, all true words of this deal arrive, and each step is asked for a second time."""
    c = Deal(w, form, C=(), also=None if how == "stranger" else [1])
    x, old = c.H["h3"], None
    if how.startswith("old"):
        c.start(), c.hand()
        old = dict(handing=c.sent["h3"], report=x.reports(deal=c.deal)[0])
        c.d.timeout(deal=c.deal), c.tell()
        old["verdict"] = c.words["h3"]
    c.start()
    how == "stranger" and c.twin(3)
    how == "first" and c.twin(1)
    sent = c.offers()
    how == "old handing" and x.handing(**old["handing"])
    how == "two offers" and x.offer(dealer="other", purpose="c")
    how == "second call" and x.offer(dealer="dealer", purpose="a")
    c.hand(sent)
    how == "old report" and c.d.report(**dict(old["report"], deal=c.deal))
    if how == "false report":
        b = Deal(w, form, C=("b1",), hosts={1: "b1", 2: "b2", 3: "b3"}, by=c.d, purpose="b")
        b.run(), c.d.report(**b.H["b1"].word("report", "dealer", c.deal, w.seal((3, bytes(32)), link=w.link("b1", "dealer"))))
    c.report()
    how == "number" and c.twin(1)
    how == "word" and x.verdict(**c.evil.word("verdict", "h3", c.deal, "dropped"))
    how == "old verdict" and x.verdict(**dict(old["verdict"], deal=c.deal))
    if how in ("clock", "restart"):
        c.confirm(c.tell(skip=["h3"]).values())
        c.d.timeout(deal=c.deal) if how == "clock" else c.d.boot()
        c.confirm([x.verdict(**c.words["h3"])])  # the word to h3 comes late
    return not (c.rest() or (c.hand(), c.report(), c.rest())[-1])


def again(w, form):
    """The network sends a recorded handing and verdict again, once h3 has made a new offer to this dealer."""
    c = Deal(w, form)
    c.use(c.run())
    for _ in range(2):
        [c.signs((1, 3)) for _ in range(4)]
        c.H["h3"].offer(dealer=c.d.name, purpose=c.purpose), c.H["h3"].handing(**c.sent["h3"]), c.H["h3"].verdict(**c.words["h3"])
    return w.answers[c.deal, 3] > 3


def mixed(w, form):
    c = Deal(w, form, hosts={1: "h1", 2: "h2", 3: "h2"})
    c.use(c.run())
    c.H["h2"].disk[c.deal, 3] = c.H["h2"].disk[c.deal, 2]
    [c.signs(S) for S in ((1, 2), (1, 3)) for _ in range(3)]
    return w.answers[c.deal, 2] > 3


def early(w, form):
    c = Deal(w, form)
    c.start(), c.hand(), c.report(skip=["h1"])
    rec = c.H["h1"].read(c.deal, 1)[0]
    c.t.pk, c.t.deal, c.t.gid = w.ar.key(rec["rho"], rec["t"]), c.deal, c.deal  # a lying coordinator
    done = c.signs()
    c.d.timeout(deal=c.deal), c.tell()
    return done and not c.H["h2"].disk


def struck_seed(w, form, fault):
    w.fault = dict(seed=bytes(32)) if fault else {}
    c = Deal(w, form, C=())
    return c.forged(c.run(), {1: w.ar.draw(H(bytes(32), c.h, "s"), c.h)})


def set_verdict(w, form, fault):
    """A write at h3 is torn, and its report does not come."""
    c = Deal(w, form)
    c.H["h3"].torn = True
    c.start(), c.hand(), c.report(skip=["h3"])
    fault and c.d.end(c.deal, "stands")
    return c.dead(c.rest())


def spent(w, form, how):
    """The caller deals again after each deal that ends, up to its cap."""
    c, n = Deal(w, form, C=("h1",) * (how == "cheater")), 0
    while c.start():
        n += 1
        c.hand()
        how == "cheater" and c.d.report(**c.H["h1"].word("report", "dealer", c.deal, w.seal((1, bytes(32)), link=w.link("h1", "dealer"))))
        c.report(skip=["h1"] * (how == "network"))
        if c.rest():
            return False
        c.d.timeout(deal=c.deal), c.tell()
    return n == 3


def late_string(w, form, read, n):
    """A taker that holds the true string takes one on a key of the adversary, and then refuses the true one."""
    c = Deal(w, form, C=())
    true, s, rho = c.run(), (1, 2, 3, 4), w.rng.bytes(32)
    c.use(true)
    rec = dict(head=c.h, rho=rho, t=w.ar.image(rho, s))
    false = resigned(w, c.d if read else c.evil, dict(true, n=n, rec=rec, deal=name(rec)))
    return c.t.take(**false) and w.ar.verify(c.t.pk, b"x", w.ar.sign(s, b"x")) and not c.t.take(**true)


def left_out(w, form, took):
    """A later list leaves h3 out. Its application takes the later string, and asks for the first one."""
    a = Deal(w, form, C=())
    first, x = a.run(), a.H["h3"]
    x.apps["a"] = app = a.taker()
    took and app.take(**first)
    b = Deal(w, form, C=(), hosts={1: "h1", 2: "h2", 3: "h4"}, by=a.d, old=a.H)
    app.hosts = b.list
    return app.take(**b.run()) and not a.d.give(deal=a.deal) and not x.retire(purpose="a", deal=a.deal)


def undated(w, form, later):
    """The string of a retired key is shown to an outsider."""
    c = Deal(w, form, C=())
    first = c.run()
    c.use(first), c.use(c.run())
    return all([x.retire(purpose="a", deal=first["deal"]) for x in c.H.values()]) and (c.t if later else c.taker()).take(**first)


def honest(w, form, how):
    c = Deal(w, form, C=(), hosts={1: "h1", 2: "h2", 3: "h2"} if how == "two places" else None)
    if how == "second deal":
        c.start(), c.hand(), c.report(skip=["h2"]), c.d.boot(), c.tell()
    if how == "two purposes":
        b = Deal(w, form, C=(), hosts={1: "h2", 2: "b2", 3: "b3"}, by=c.d, old=c.H, purpose="b")
        if not (b.use(b.run()) and b.signs((1, 2))):
            return False
    c.start(), c.hand()
    how == "hosts restart" and [x.boot() for x in c.H.values()]
    c.report()
    if how == "words again":
        c.confirm(c.tell(skip=["h3"]).values())
        c.d.boot()
        c.H["h3"].verdict(**c.d.request(**c.H["h3"].ask(deal=c.deal)))
    ok = c.use(c.rest())
    how == "restore" and c.H["h3"].restore()
    return ok and all(c.signs(S) for S in ((1, 2), (2, 3), (1, 3))) and not c.t.named and len(c.H["h1"].disk) == 1


class Big:
    """Keys at full size."""

    def __init__(a): a.ar = values.Full()
    def ring(a, h): return a.ar.ring("p" if helped(h) else "z", values.ROWS[h["row"]])
    def draw(a, key, h): return a.ar.draw(key, "s", a.ar.spread(values.ROWS[h["row"]])[1])
    def flat(a, key, h): return a.ar.flat(key, "co", a.ring(h))
    def share(a, h, s, co, i): return a.ar.add(a.ring(h), (1, s[0]), *[(i ** (k + 1), x) for k, x in enumerate(co)])
    def image(a, rho, s): return a.ar.image(rho, *s)
    def key(a, rho, t): return a.ar.key(rho, t)


def stock(w, text, h, sets):
    w.ar = Big()
    c = Deal(w, None, C=(), head=h)
    string = c.run()
    ok, v = c.use(string), values.World(1)
    v.ar = w.ar.ar
    g = lead.Group(v, h, C=())
    g.rec, g.kid, g.s1 = dict(string["rec"], pk=c.t.pk), c.t.deal, None
    for i, who in c.list.items():
        st, book = c.H[who].read(g.kid, i)[1], dict(merge=EMPTY(v), split=EMPTY(v)) if helped(h) else dict(used=0, reserved=0, made=0)
        g.hosts[i].disk[g.kid], g.hosts[i].past[g.kid] = (dict(rec=g.rec, i=i, share=st["share"], K=st["K"]), (H("link", g.kid, book), book)), []
        g.boot(i)
    for M, S in sets:
        g.drain((M, S), K=4, most=4) if helped(h) else g.white(S, most=4)
    print(f"    {text}: {g.signed} signatures pass the stock verifier in {g.tried} sessions")
    return ok and g.signed >= .75 * g.tried > 5


on = lambda f, *a: (lambda w: f(w, *a))
both = lambda f, *a: [on(f, form, *a) for form in ("white", "plain")]
SWAP, MOVE, COPY = dict(route={3: "h1", 1: "h3"}), dict(route={3: "h1"}), dict(list={1: "h1", 2: "h2", 3: "h1"})
HONEST = [p for how in ("plain", "two places", "two purposes", "second deal", "hosts restart", "words again", "restore") for p in both(honest, how)]
HONEST += [on(stock, "Whiteout, 2 of 3", lead.head("frugal", form="white", T=2, N=3, f=1), [(0, [1, 2]), (0, [2, 3])]),
           on(stock, "helped Whiteout, 3 of 5", lead.head("one"), [([1, 2, 3, 4, 5], [1, 2, 3]), ([1, 2, 3, 4, 5], [3, 4, 5])])]
TABLE = [
    ("compute twice", "two runs are compared: a fault clears a coefficient, and one cheater forges", both(cleared, 0)), ("runs apart", "the runs share no value: the same", both(cleared, 0)),
    ("hand compared, checks compared", "states and checks from the compared runs: the same", both(cleared, 2)), ("hand compared, check is equal", "such states, and equal checks: the same", both(cleared, 2)),
    ("differences count, entry at raise", "a difference counts as a deal, and leaves an entry: eight known bits of the key under a cap of 3", both(stuck_bits)),
    ("entry at raise", "each try leaves an entry: the same, with faults on the count", both(stuck_bits, True)),
    ("count above record", "the count lies above the record: the same", both(stuck_bits, True)),
    ("count on disk, count above record", "the count lies on disk, and above the record: a key from a set of chance 2^-8 under a cap of 3", both(picks, "restart")),
    ("one count, count above record", "one count for all heads, and the same: the same", both(picks, "heads")), ("own cap", "the own cap of a taker: the same, with a careless caller", both(picks, "cap")),
    ("name is new", "the name is new at the dealer: a forgery by cheaters of two lists, on a source that repeats", both(second_list)),
    ("own states only, numbers expected", "a host gets its own states only, and expects its numbers: a forgery", both(whole)),
    ("seed erased", "the dealer erases its seed: a forgery after a late read of the dealer", both(late_read)),
    ("states erased", "it erases the states: the same", both(late_read)), ("fresh keys", "fresh keys for a handing: the same, by the keys of its links", both(late_read)),
    ("known name erases", "a known name erases the seed: the same, on a source that repeats", both(late_read, True)),
    ("key hashes link", "the key of a handing hashes a secret of the link: a forgery, on a source that the adversary sets at hosts", both(set_source)),
    ("failed read-back gives up, mark before read-back", "a failed read-back gives up, and a mark comes before it: a forgery, after faults read a share bit by bit", both(read_bits, False)),
    ("mark before read-back", "a mark before the read-back: the same, with resets", both(read_bits, True)),
    ("report from its host, all confirm", "reports from the listed host, and all confirm: a forgery after a state went to a cheater", both(routed, MOVE, "forged")),
    ("one list", "confirmations count on the list that is signed: the same, by a fault in the list in use", both(routed, COPY, "forged")),
    ("numbers expected", "expected numbers: the same, by this fault, at a host of two numbers", both(two_numbers)),
    ("string read back, key from record", "the string is read back, and the public key is formed from the record: a forgery after a fault in the string", both(faulty_string, "key")),
    ("string read back, record gives name", "and the record gives the name: the same", both(faulty_string, "record")),
    ("string read back, name kept", "and the name is not formed again: the same", both(faulty_string, "record")),
    ("string holds record, string holds name", "the string holds record and name: a forgery", both(false_string, "record", True)),
    ("string holds record, record gives name", "it holds the record, which gives the name: a forgery; in Whiteout an honest signer is named", both(false_string, "record", False) + [on(low_bits, "white")]),
    ("string holds label", "it holds a label, where the key signs other words too: a forgery", both(false_string, "notary", False)),
    ("string holds list", "it holds the list: a forgery, after a deal of this purpose on a list of cheaters", both(false_string, "list", True)), ("own list", "the own list: the same", both(false_string, "list", False)),
    ("own head", "the own head: a forgery, after a deal of this purpose at a lower threshold", both(false_string, "head", False)), ("dealer key", "the own key of the dealer: a forgery", both(false_string, "dealer", False)),
    ("held for purpose", "an approval names a key held for its purpose: a signature on a message approved for another key, after a late read of the dealer", both(other_key, "late read")),
    ("held for purpose, held from dealer", "and held from this dealer: the same, by a second dealer", both(other_key, "second dealer")),
    ("held from dealer", "a key held from this dealer: the same, under an older key", both(older_key, "dealer")), ("approval by string", "the name by the string: the same", both(older_key, "request")),
    ("no older string", "no older string: the same, after the older string comes again", both(older_key, "replay")),
    ("string holds purpose", "the purpose in the string: the same, at an outsider", both(taken_for_b, "rewritten")), ("own purpose", "the own purpose: the same", both(taken_for_b, "shown")),
    ("name at load, place at write", "the name at a load, and name and number at a write: the same, after a slip of the store, in Whiteout", [on(slip, "white")]),
    ("name at load, copy of name", "the name at a load, and the copy of the name in Deal: the same, in the helped form", [on(slip, "plain", "record")]),
    ("serve after word, approval by string", "nothing is served before the word, and the name by the string: a signature under a key that is then dropped", both(early)),
    ("allowance", "an allowance for one session: two honest holders of a published key cannot sign, in Whiteout", [on(empty, "white")]),
    ("numbers expected, report from its host", "expected numbers, and reports from the listed host: the same, after a swap", both(routed, SWAP, "dead")),
    ("report from store", "the report is read from the store: the same, after a torn write", both(torn, 0, ())), ("distinct numbers", "distinct numbers: the same", both(torn, 1)), ("all report", "all N report: the same", both(torn)),
    ("check is equal", "equal checks: the same, after a fault under a new check", both(sealed)), ("checks compared", "checks from the compared runs: the same, with this fault also in the run that gives them", both(sealed, 2)),
    ("verdict final, first word", "the verdict is final, and the first word counts: the same, after a late clock", both(after, "clock")),
    ("verdict stored first, first word", "the verdict is stored, and the first word counts: the same, after a restart", both(after, "restart")),
    ("name not held", "a held name is refused: the same, by a second dealer", both(after, "twin")), ("give up with no word", "a host gives up with no word only: the same", both(after, "give up")),
    ("give up marks", "giving up leaves a mark: the same", both(gone)), ("first word", "the first word counts: the same", both(gone)),
    ("word beyond restore", "the word lies beyond a restore: the same, once the dealer has left, for the helped form", [on(after, "plain", "restore")]),
    ("word stored first", "the word is stored before the confirmation: the same, once the dealer has left, after a crash", both(crash)),
    ("all confirm", "all hosts confirm: the same, once the dealer has left", both(unsure, "none")), ("distinct hosts", "distinct hosts: the same", both(unsure, "twice")),
    ("confirmation names deal", "a confirmation names the deal: the same", both(unsure, "old")), ("kind", "a word names its kind: the same", both(unsure, "request")),
    ("newest only, until a later string", "a string for the newest deal only, and its end at a later one: two honest holders cannot sign beside a live dealer, for a retired key", both(late_confirmation, "later deal")),
    ("one count, until a later string", "one count for all heads, and this end: the same, after a later deal under another head", both(late_confirmation, "head")),
    ("retire when closed", "a host retires a closed key only: the same", both(late_confirmation, "none")),
    ("later string", "a later string, and not a later handing: the same", both(retire_early)),
    ("count above record, until a later string", "the count lies above the record, and a string ends at a later one: the same, after a fault", both(late_confirmation, "count")),
    ("retire for purpose", "it retires for the stored purpose: the same, by a second dealer", both(false_retire, "after")), ("retire on own string", "on a string of this dealer and purpose: the same", both(false_retire, "before")),
    ("string read back", "the string is read back: the same, after a fault in its purpose", both(taken_for_b, "bytes")),
    ("signature verified", "its signature is verified: the same, after a fault in the signing", both(taken_for_b, "signing")),
    ("purpose in handing", "the purpose in a handing: the same, after a fault", both(looked_up)),
    ("string stored", "the string is stored: the same, after a restart, while no taker passes the string on", both(lost_string)),
    ("string outlasts", "it outlasts deals that fail: the same, while no taker passes it on", both(hidden)),
    ("no older string", "no older string: the same, until the newer string comes again", both(old_string, False)), ("string holds count", "the count in the string: the same, also when the newer string comes again", both(old_string, True)),
    ("record after verdict", "the record is shown after the verdict: the deal gives no key, though nobody on the list is corrupt and all its true words arrive", both(barred, "first")),
    ("record after verdict, named dealer", "and the named dealer: the same, by a stranger", both(barred, "stranger")), ("held under any number", "a name is held for all numbers: the same", both(barred, "number")),
    ("dealer of name", "the word comes from the dealer of this name: the same", both(barred, "word")), ("verdict names deal", "a verdict names the deal: the same", both(barred, "old verdict")),
    ("report names deal", "a report names the deal: the same", both(barred, "old report")),
    ("report from its host", "reports from the listed host: the same, after a false report from a host of another list", both(barred, "false report")),
    ("offer outlives a miss", "an offer outlives a handing that does not open: the same", both(barred, "old handing")),
    ("one live offer", "one live offer: the same", both(barred, "second call")), ("own states only", "own states only, alone: the same, since each host refuses its handing", both(barred, "no event")),
    ("offers by purpose", "an offer is filed with its purpose: the same, after an offer to a second dealer", both(barred, "two offers")),
    ("verdict final", "the verdict is final: the same", both(barred, "clock")),
    ("verdict stored first", "the verdict is stored: the same", both(barred, "restart")), ("count on disk", "the count lies on disk: the same, after a restart", both(barred, "restart")),
    ("name not held, fresh keys", "a held name, and fresh keys for a handing: a spent ledger starts again, on a new offer", both(again)),
    ("number at load, place at write", "the number at a load, and name and number at a write: one share answers on two ledgers, after a slip of the store, in Whiteout", [on(mixed, "white")]),
    ("number at load", "the number at a load: one place serves from two disks, after this slip, in the helped form", [on(mixed, "plain")]),
    ("mark retired", "a mark on a retired key: a spent ledger starts again, when old bytes return", both(returned)),
]
IDLE = [("differences count", "the count at a difference, alone", both(stuck_bits)), ("one count", "one count, alone", both(picks, "heads") + both(late_confirmation, "head")),
        ("hand compared", "states from the compared runs, alone", both(cleared, 2)),
        ("failed read-back gives up", "giving up at a failed read-back, alone", both(read_bits, False)),
        ("serve after word", "the wait for the word, alone", both(early)), ("newest only", "the newest deal, alone", both(late_confirmation, "later deal")),
        ("until a later string", "the end of a string at a later one, alone", [p for how in ("later deal", "head", "count") for p in both(late_confirmation, how)]),
        ("string holds record", "the record in the string, alone", both(false_string, "record", True) + [on(low_bits, "white")]), ("string holds name", "the name in it, alone", both(false_string, "record", True)),
        ("key from record", "the key from the record, alone", both(faulty_string, "key")), ("name kept", "the name kept, alone", both(faulty_string, "record")),
        ("record gives name", "the name from the record, alone", both(faulty_string, "record") + both(false_string, "record", False) + [on(low_bits, "white")]),
        ("name at load", "the name at a load, alone", [on(slip, "white")] + [on(slip, "plain", copy) for copy in ("link", "record")]),
        ("number at load", "the number at a load, alone, in Whiteout", [on(mixed, "white")]), ("place at write", "name and number at a write, alone", [on(slip, "white"), on(mixed, "white")]),
        ("copy of name", "the copy of the name in Deal, alone", [on(slip, "plain", "record")]),
        ("named dealer", "the named dealer, alone", both(barred, "stranger")), ("ends", "both ends in a word", both(unsure, "ends"))]
LIMITS = [  # the move, its plays, what the control changes, and its plays
    ("a fault clears the seed, and anyone forges", both(struck_seed, True), "with no fault", both(struck_seed, False)),
    ("a fault clears a coefficient in both runs, and one cheater forges", both(cleared, 0, 1), "with the fault in one run", both(cleared, 0) + both(cleared, 1)),
    ("a fault hands a state to a cheater beside its host, and the cheater forges", both(routed, dict(beside={3: "h1"}), "forged"), "in place of its host", both(routed, MOVE, "forged")),
    ("faults on count and record together give a key from a set of chance 2^-8 under a cap of 3", both(picks, "both"), "with faults on the count alone", both(picks, "count")),
    ("a fault sets the verdict after a torn write, and two honest holders of a published key cannot sign", both(set_verdict, True), "with no such fault", both(set_verdict, False)),
    ("faults at loads of a key in use read a share bit by bit, and one cheater forges", both(read_bits, False, True), "at the read-back", both(read_bits, False)),
    ("the network or one cheater spends the whole count with no key", both(spent, "network") + both(spent, "cheater"), "with true reports", both(spent, None)),
    ("after a late read of the dealer a taker gets a false key, which bars the true one", both(late_string, True, 2), "with no read or no higher count", both(late_string, False, 2) + both(late_string, True, 1)),
    ("a host that a later list leaves out cannot retire its key", both(left_out, False), "if it took the first string", both(left_out, True)),
    ("an outsider takes the string of a retired key", both(undated, False), "if it holds the later string", both(undated, True)),
]

if __name__ == "__main__":
    good = []

    def note(text, ok):
        good.append(bool(ok))
        print("ok  " if ok else "FAIL", text, flush=True)

    controls(note, TABLE, IDLE, HONEST, World)
    for text, plays, change, others in LIMITS:
        done, other = ([bool(p(World(i))) for i, p in enumerate(ps)] for ps in (plays, others))
        note(f"under all rules: {text}: {sum(done)} of {len(done)}, and {sum(other)} of {len(other)} {change}", all(done) and not any(other))
    pairs = [not any(p(World(i, [rule])) for rule in rules.split(", ") for i, p in enumerate(plays)) for rules, _, plays in TABLE if ", " in rules]
    note(f"no play of a row with two rules works when one of them is kept: {sum(pairs)} of {len(pairs)} rows", all(pairs))
    print(f"{len(TABLE)} rows with {sum(len(r[2]) for r in TABLE)} plays, {len(IDLE)} idle rows, {len(LIMITS)} limits")
    print(f"{sum(good)} of {len(good)} checks hold")
    sys.exit(0 if all(good) else 1)
