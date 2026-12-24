"""Parties for serac_deal_inputs.py: holders, a dealer and takers of a key, on the steps of Tables A and B of proofs/serac-keys.md. Each rule that a play drops has a name.

The key is one value, held as a linear form that the fresh bytes of a deal give, on a polynomial of degree f. Set-ups are given, and so are generated keys.
A release sends the point of the key under a mask from seeds. A test of the crate or of Tables 2a and 2b on second committees raises Refused("base"), unless a row names it.
"""
import copy

from _second_seeds_parties import RUN, World, base, origin, phi, total
from _inputs_kit import *

CAP = 4


class Role(Party):
    def pair(s, kind):
        sk, pk = s.net.pair(kind)
        if s.corrupt:
            s.net.tell(sk)
        return sk, pk

    def on(s, rule): return s.keeps(rule) or rule not in s.net.drop      # a cheater forms what the other end expects
    def string(s, key, e, kid, ct, box): return "string", s.on("ends in string") and key, e, kid, ct, box
    def word(s, by, key, kid): return s.on("label") and "erase", s.on("ends in word") and (by, key), s.on("kid in word") and kid, False, False
    def asks(s, by, key, kid): return s.on("label") and "ask", (by, key), kid, False, False      # the fields of a word, under another label
    def cleared(s, b): return s.on("label") and "clear", False, s.on("kid in clearance") and b["kid"], s.on("tr in clearance") and b["tr"], s.on("rest in clearance") and (b["terms"], b["su"], b["shares"])


def name(dealer, x): return H("dealt", dealer, x["terms"], x["su"], x["salt"], x["pk"])
def body(r): return dict(kid=r["kid"], tr=H("tr", r["pk"]), terms=r["terms"], su=r["su"], shares=r["origin"])
def handed(kid, x): return x and H("handed", kid, x["j"], x["s"])      # the digest beside a report


class Holder(Role):
    def __init__(s, net, who, corrupt=False):
        super().__init__(net, who, corrupt)
        s.lines, s.forms, s.recs, s.kids, s.listed, s.told = {}, {}, {}, {}, set(), {}
        s.restart()

    def restart(s):
        s.hands, s.words, s.past = {}, {}, {}
        soft = [k for k, r in s.recs.items() if r.get("soft")]
        [(s.recs.pop(k), s.kids.pop(k)) for k in soft]
        if not (s.on("no own erasure") or s.corrupt):      # it cannot tell whether the deal has ended
            s.recs = {}

    def draw(s):
        (d, ek), (lsk, lvk), (rsk, rvk) = s.pair("kem"), s.pair("sig"), s.pair("sig")
        s.lines[ek] = dict(d=d, links={lvk: lsk}, rsk=rsk)
        return ek, lvk, rvk

    def relink(s, ek):
        lsk, lvk = s.pair("sig")
        s.lines[ek]["links"][lvk] = lsk
        return lvk

    def link(s, key):
        at = [x["links"][key] for x in s.lines.values() if key in x["links"]]
        base(at)
        return at[0]

    def say(s, kind, key, to, m, dig=None): return dict(kind=kind, key=key, m=m, dig=dig, sig=s.net.sign(s.link(key), kind, key, to, m, dig))
    def lacks(s, r): return r is None and s.on("share stands") or r and s.on("share fits") and r["su"] not in s.forms

    @step("dealer", "terms", "su")
    def expect(s, dealer, terms, su): s.words[dealer] = dict(terms=terms, su=su)

    @step("dealer", "key")
    def hello(s, dealer, key):
        lsk, (dk, e) = s.link(key), s.pair("kem")
        s.hands[e] = dict(dk=dk, dealer=dealer, key=key)
        return dict(e=e, key=key, sig=s.net.sign(lsk, "hello", dealer, key, e))

    @step("e", "by", "kid", "ct", "box", "sig")
    def take(s, e, by, kid, ct, box, sig):
        if e in s.past and not s.on("silent off a handing"):
            return s.say("refuse", s.past[e], by, kid)
        base(s.hands.get(e, {}).get("dealer") == by and s.net.valid(by, sig, *s.string(s.hands[e]["key"], e, kid, ct, box)))
        hand = s.hands.pop(e)
        x, key = s.net.unseal(s.net.decaps(hand["dk"], ct), box), hand["key"]
        s.past[e] = key
        who = origin(by) if s.on("dealer from link") or not s.words else next(iter(s.words))
        own, no, form, w = name(who, x), s.say("refuse", key, by, kid), s.forms.get(x["su"]), s.words.get(who)
        if own in s.kids or (s.on("listed for dealer") and who, own) in s.listed:
            r = s.recs.get(own)
            if s.lacks(r) or r and r["s"] != x["s"] and s.on("same vectors") or s.on("named kid") and own != kid:
                return no
            return s.say("report", key, by, body(r or dict(x, kid=own, origin=who)), handed(own, r))
        if w is None:
            return None if s.on("silent with no word") else no
        if (x["terms"], x["su"]) != (w["terms"], w["su"]):
            return None if s.on("silent on other terms") else no
        if not (form and form["terms"] == x["terms"] and form["j"] == x["j"]) or s.on("named kid") and own != kid:
            return no
        if any(r["pk"] == x["pk"] for r in s.recs.values()) and s.on("one record"):
            return no
        del s.words[who]
        s.recs[own], s.kids[own] = dict(kid=own, pk=x["pk"], origin=who, terms=x["terms"], su=x["su"], j=x["j"], s=x["s"], soft=not s.on("share before report")), x["su"]
        s.told[own] = body(s.recs[own])      # public fields, which only a holder without the rule "share stands" reads again
        return s.say("report", key, by, s.told[own], handed(own, s.recs[own]))

    @step("by", "key", "kid", "sig")
    def asked(s, by, key, kid, sig):
        """An ask with no string. If a test fails, nothing is sent."""
        base(s.link(key) and s.net.valid(by, sig, *s.asks(by, key, kid)) and kid in s.kids)
        r = s.recs.get(kid)
        if s.lacks(r):
            return None
        b = body(r) if r else s.told.get(kid)
        base(b and b["shares"] == origin(by))
        return s.say("report", key, by, b, handed(kid, r))

    @step("by", "key", "kid", "sig", "open?", "cert?")
    def erase(s, by, key, kid, sig, open=None, cert=None):
        under = open if not s.on("signed word") and s.net.valid(by, cert, "open", by, key, open) else by      # a key of an open link, without the rule
        base(s.link(key) and s.net.valid(under, sig, *s.word(by, key, kid)))
        who, r = origin(by), s.recs.get(kid)
        if r and (r["origin"] == who or not s.on("origin names dealer")):
            del s.recs[kid]
            if not s.on("set-ups stay"):
                s.forms.pop(r["su"], None)
        elif kid not in s.kids and s.on("name is listed"):
            s.listed.add((s.on("listed for dealer") and who, kid))

    @step("kid", "nonce", "asker")
    def report(s, kid, nonce, asker):
        base(kid in s.recs and s.recs[kid]["su"] in s.forms)
        b, form = body(s.recs[kid]), s.forms[s.recs[kid]["su"]]
        return dict(number=form["j"], body=b, sig=s.net.sign(s.lines[form["ek"]]["rsk"], "key", form["j"], nonce, asker, b))

    @step("kid", "run")
    def release(s, kid, run):
        """The checks of batches and of signing are ideal."""
        base(kid in s.recs and s.recs[kid]["su"] in s.forms)
        form = s.forms[s.recs[kid]["su"]]
        return s.recs[kid]["s"] + total(s.net.one(k, "mask", kid, run) * phi(U, form["j"]) for U, k in form["seeds"].items())

    @step("ek")
    def retire(s, ek):
        names = [n for n, x in s.forms.items() if x["ek"] == ek]
        s.recs, s.kids = {k: r for k, r in s.recs.items() if r["su"] not in names}, {k: n for k, n in s.kids.items() if n not in names}
        s.forms, s.hands = {n: x for n, x in s.forms.items() if n not in names}, {}
        s.lines[ek].update(d=None, links={})


class Dealer(Role):
    """disk holds all that lasts. repeat holds bytes that a faulty source gives again, fails counts draws that miss the key test, and slip names numbers whose next send carries the string of another.
    beside is a dealer whose key of links this one shares if the rule is dropped. A rule on the order of a write is dropped by leaving the value in memory, so a crash loses it."""

    def __init__(s, net, who, corrupt=False, beside=None):
        super().__init__(net, who, corrupt)
        lsk, s.vk = s.pair("sig") if beside is None or beside.keeps("own link key") else (beside.disk["lsk"], beside.vk)
        s.me, s.copies, s.repeat, s.fails, s.slip, s.keys, s.before, s.note = origin(s.vk), [], [], 0, {}, {}, None, False      # keys serves the judge, and gives a play the public key
        s.disk = dict(lsk=lsk, lists={}, count=0, deals={}, clearance=None, places=set())
        s.restart(), s.close()

    def restart(s): s.dead, s.hands, s.tested, s.heard, s.places, s.links, s.marks, s.loose = set(), {}, None, 0, set(), {}, set(), None
    def read(s): s.net.show([s.disk, s.copies, s.hands, s.links])
    def gone(s, kid): return kid in s.dead or s.disk["deals"][kid]["dead"]
    def alive(s): return next((k for k in s.disk["deals"] if not s.gone(k)), None)
    def live(s): return None if s.disk["clearance"] else s.alive()      # neither dead nor cleared
    def digest(s, x): return H("retry", [x[f] for f in ("terms", "body", "bytes", "key", "strings", "links", "marks", "reports", "dead")])
    def put(s, x, **o): x.update(o); x["digest"] = s.digest(x)

    def top(s): return H("head", s.disk["places"], sorted(s.disk["deals"]), s.disk["count"])
    def close(s): s.disk["head"] = s.top()

    def head(s):
        """Places of copies, names of deals and the count, under their digest. A failure counts as a start on a copy."""
        if s.disk["head"] != s.top() and s.keeps("head"):
            s.purge()

    def purge(s):
        s.disk.update(lsk=None, places=set())
        s.copies.clear(), s.restart()      # a word names all places again
        [s.put(x, bytes=None, key=None, strings=None) for x in s.disk["deals"].values()]
        s.close()

    def backup(s):
        s.head()
        place = s.net.rng.bytes(8).hex()
        (s.disk["places"] if s.keeps("copy named first") else s.places).add(place)
        s.close()
        s.copies.append(copy.deepcopy(s.disk) | dict(at=place))
        return s.copies[-1]

    def wipe(s):
        s.head()
        s.copies[:] = [c for c in s.copies if c["at"] not in s.disk["places"] | s.places]
        s.disk["places"], s.places = set(), set()
        s.close()

    def crash(s):
        s.disk, s.before = s.before or s.disk, None
        if s.loose in s.disk["deals"]:      # a deal and its count that are not yet written
            whole = s.disk["head"] == s.top()
            del s.disk["deals"][s.loose]
            s.disk["count"] -= 1
            whole and s.close()
        s.restart()
        if s.note and s.keeps("note first"):
            s.load(s.disk)
        s.head()

    def deal(s, cleared=False):
        """The live deal, under its digest. With cleared it may be the cleared one, and the step tests this itself."""
        kid = s.alive() if cleared else s.live()
        base(kid and s.disk["lsk"])
        base(s.whole(kid))
        return kid, s.disk["deals"][kid]

    def whole(s, kid):
        x = s.disk["deals"][kid]
        if (x["digest"] == s.digest(x) or not s.keeps("digest")) and (not s.keeps("name inside") or x["body"]["kid"] == kid):
            return True
        s.need(no_mark_after=not s.disk["clearance"])      # then nothing is written
        s.put(x, links=dict(enumerate(k for L in s.disk["lists"].values() for k in L["links"].values())), strings=None, body=dict(x["body"], kid=kid))
        s.mark(kid)

    def mark(s, kid):
        s.need(no_mark_after=not s.disk["clearance"])
        s.dead.add(kid)
        if s.keeps("mark before words"):
            s.put(s.disk["deals"][kid], dead=True)
            s.loose = None if s.loose == kid else s.loose
            if s.keeps("secrets go at mark"):
                s.put(s.disk["deals"][kid], strings=None, bytes=None, key=None), s.hands.clear()

    @step("terms", "su", "links")
    def give(s, terms, su, links):
        """A word: a list, with the name of the set-up that all have reported."""
        s.disk["lists"][terms] = dict(su=su, links=links)
        if (kid := s.live()) and not s.keeps("map stays"):
            s.put(s.disk["deals"][kid], links=dict(links))

    @step("terms")
    def start(s, terms):
        D = s.disk
        s.head()
        base(D["lsk"] and terms in D["lists"] and not D["clearance"])
        [s.whole(k) for k in D["deals"]]
        base(not s.live() and D["count"] < CAP)
        L, (N, f, _) = D["lists"][terms], terms
        s.need(links_differ=len(set(L["links"].values())) == N)
        D["count"] += 1
        s.close()
        b = s.repeat.pop() if s.repeat else s.fresh(64)
        if s.fails:
            s.fails -= 1
            base(False)
        k = s.net.F(b, "deal", terms, L["su"])
        key = s.net.one(k, "key")
        x = dict(terms=terms, su=L["su"], salt=s.net.F(k, "salt"), pk=H("pk", key))
        kid = name(s.me, x)
        s.need(new_kid=kid not in D["deals"])
        at = lambda j: key + total(s.net.one(k, "s", i) * (j + 1) ** i for i in range(1, f + 1))
        D["deals"][kid], s.keys[kid] = dict(terms=terms, body=body(dict(x, kid=kid, origin=s.me))), (x["pk"], key)
        s.dead.discard(kid), s.close()
        s.loose = None if s.keeps("stored before string") else kid      # without the rule it is written at the first report or at the mark
        s.put(D["deals"][kid], links=dict(L["links"]), bytes=b, key=key, dead=False, marks=set(), reports=set(), strings=[dict(x, j=j, s=at(j)) for j in range(N)])
        return kid

    @step("number", "e", "key", "sig")
    def send(s, number, e, key, sig):
        kid, x = s.deal()
        base(x["links"].get(number) == key and s.net.valid(key, sig, "hello", s.vk, key, e) and number not in x["reports"] and x["strings"])
        s.need(one_string=key not in x["marks"] and (kid, key) not in s.marks)
        s.put(x, marks=x["marks"] | {key}) if s.keeps("link mark on disk") else s.marks.add((kid, key))
        ct, ss = s.net.encaps(e, s.fresh())
        s.hands.setdefault(key, []).append(ss)
        box = s.net.seal(ss, x["strings"][s.slip.pop(number, number)])
        return dict(e=e, by=s.vk, kid=kid, ct=ct, box=box, sig=s.net.sign(s.disk["lsk"], *s.string(key, e, kid, ct, box)))

    @step("number")
    def ask(s, number):
        """A lost report is asked for with no string."""
        kid, x = s.deal()
        key = x["links"].get(number)
        base((key in x["marks"] or (kid, key) in s.marks) and number not in x["reports"])
        return dict(by=s.vk, key=key, kid=kid, sig=s.net.sign(s.disk["lsk"], *s.asks(s.vk, key, kid)))

    @step("kind", "key", "m", "dig", "sig")
    def hear(s, kind, key, m, dig, sig):
        base(s.net.valid(key, sig, kind, key, s.vk, m, dig))
        kid, x = s.deal(cleared=True)
        number = {j for j, k in x["links"].items() if k == key}
        base(number)
        if kind == "report":
            s.need(report_names_live=m == x["body"] and kid == s.live())
            if s.keeps("digest beside report"):
                number = {j for j in number if x["strings"] and dig == handed(kid, x["strings"][j])}
            if number:
                s.loose, s.heard = None, s.heard + 1
                if s.keeps("handing ends at report") and s.hands.get(key):
                    s.hands[key].pop()
                return s.put(x, reports=x["reports"] | number)
        else:
            base(kind == "refuse")
            s.need(refusal_names_live=m == kid and kid == s.live())
        return s.mark(kid) if s.keeps("refusal marks") else None

    @step()
    def drop(s): s.mark(s.deal()[0])

    @step("kid")
    def words(s, kid):
        D = s.disk
        s.head()
        base(D["lsk"] and (s.corrupt or kid in D["deals"]))
        s.need(no_word_after=not D["clearance"])
        s.corrupt or s.whole(kid)
        s.need(dead_only=lambda: s.gone(kid))
        keys = D["deals"][kid]["links"].values() if kid in D["deals"] else [k for L in D["lists"].values() for k in L["links"].values()]
        for k in keys:      # the keys of a link that opens for these words, which stay in memory
            sk, pk = s.pair("sig")
            s.links[k] = dict(sk=sk, open=pk, cert=s.net.sign(D["lsk"], "open", s.vk, k, pk))
        return {k: dict(by=s.vk, key=k, kid=kid, sig=s.net.sign(D["lsk"], *s.word(s.vk, k, kid))) for k in sorted(keys)}

    @step("kid")
    def clear(s, kid):
        D = s.disk
        s.head()
        base(D["lsk"] and kid in D["deals"] and not D["clearance"])
        x = D["deals"][kid]
        if s.tested != kid:
            s.need(live_at_clearance=not s.gone(kid))
            base(s.gone(kid) or s.deal()[0] == kid)
            s.need(all_reports=(len(x["reports"]) if s.keeps("distinct links") else s.heard) >= x["terms"][0], no_copy=not (D["places"] or s.places))
            if not s.keeps("one act"):
                s.tested = kid
                return None
        out = dict(vk=s.vk, sig=s.net.sign(D["lsk"], *s.cleared(x["body"])))
        s.before = None if s.keeps("write before clearance") else copy.deepcopy(D)
        every = lambda **o: [s.put(y, **o) for y in D["deals"].values()]
        for rule, act in (("bytes go", lambda: every(bytes=None)), ("key goes", lambda: every(key=None)), ("strings go", lambda: every(strings=None)),
                          ("handing keys go", s.hands.clear), ("open links go", s.links.clear), ("link key goes", lambda: D.update(lsk=None))):
            if s.keeps(rule):
                act()
        D["clearance"] = out
        return out

    @step()
    def again(s): return s.disk["clearance"]

    @step()
    def give_up(s):
        (kid := s.live()) and s.mark(kid)
        out = [s.words(kid=k) for k in s.disk["deals"]]
        if s.keeps("giving up erases"):
            s.purge()
        return out

    def load(s, old, cut=False):
        """The disk is lost, and a copy takes its place. The note lies apart from the disk. cut is a crash before the erasure."""
        s.note, s.disk, s.before = True, copy.deepcopy(old), None
        if cut:
            return s.crash()
        s.restart()
        if s.keeps("load erases"):
            s.purge()
        s.note = False


class Taker(Role):
    """A caller, or a party that publishes a key. Its record holds terms, keys for reports, the set-up and the origin of the shares."""

    def __init__(s, net, who, terms, keys, su, shares):
        super().__init__(net, who)
        s.terms, s.keys, s.su, s.shares, s.nonce, s.taken = terms, keys, su, shares, None, {}

    def ask(s):
        s.nonce = s.fresh()
        return s.nonce

    @step("pk", "reports", "vk?", "sig?")
    def take(s, pk, reports, vk=None, sig=None):
        nonce, s.nonce = s.nonce, None
        base(nonce and reports and all(r["number"] in s.keys and s.net.valid(s.keys[r["number"]], r["sig"], "key", r["number"], nonce, s.name, r["body"]) for r in reports))
        b = reports[0]["body"]
        base(all(r["body"] == b for r in reports) and (b["tr"], b["terms"], b["su"], b["shares"]) == (H("tr", pk), s.terms, s.su, s.shares))
        s.need(all_holders_report=len({r["number"] for r in reports}) == s.terms[0])
        if s.shares != RUN and s.keeps("clearance"):
            base(vk and s.net.valid(vk, sig, *s.cleared(b)))
            s.need(key_of_origin=origin(vk) == s.shares)
        s.taken[b["kid"]] = pk
        return True
