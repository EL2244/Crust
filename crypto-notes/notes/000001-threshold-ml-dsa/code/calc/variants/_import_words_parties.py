"""Parties for import_words_inputs.py: holders and an owner, with the tests of Tables 5a and 5b of proofs/second-committees-seeds.md.

The key is one value, held as a linear form, and a split puts it on a polynomial of degree f. Set-ups are given. A release sends the weighted point of the key under a mask from seeds and pads from pair keys,
and a signature verifies if the points of its run lie on one polynomial through the key. A test under base() raises Refused("base") and has no switch and no row.
A write whose rule is dropped waits for the next step, so a restart in between loses it. The owner marks each link at its string, and asks for a lost report with no string.
"""
import copy

from _second_seeds_parties import World, base, origin, phi, total
from _inputs_kit import *

CAP = 4


class Stored(Party):
    waiting = ()

    def pair(s, kind):
        sk, pk = s.net.pair(kind)
        if s.corrupt:
            s.net.tell(sk)
        return sk, pk

    def write(s, rule, act):
        if s.keeps(rule) or s.corrupt:
            return act()
        s.waiting = [*s.waiting, act]

    def settle(s):
        acts, s.waiting = s.waiting, ()
        [a() for a in acts]

    def on(s, rule): return s.keeps(rule) or rule not in s.net.drop      # a cheater forms what the other end expects


class Holder(Stored):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.lines, s.forms, s.recs, s.kids, s.listed, s.told = {}, {}, {}, {}, set(), {}
        s.restart()

    def restart(s):
        s.waiting, s.hands, s.words, s.said = (), {}, {}, set()
        if not (s.on("no own erasure") or s.corrupt):      # it cannot tell whether its report has left
            s.recs = {}
        s.procs = {k: dict(s=r["s"], sent=set(), appr=set()) for k, r in s.recs.items()}

    def read(s):
        s.net.show([s.lines, s.forms, s.recs, s.procs, s.hands])
        s.corrupt = True

    def draw(s):
        (d, ek), (lsk, lvk), (rsk, rvk) = s.pair("kem"), s.pair("sig"), s.pair("sig")
        s.lines[ek] = dict(d=d, links={lvk: lsk}, rsk=rsk)
        return ek, lvk, rvk

    def relink(s, ek):
        lsk, lvk = s.pair("sig")
        s.lines[ek]["links"][lvk] = lsk
        return lvk

    def link(s, key):
        at = [ek for ek, x in s.lines.items() if key in x["links"]]
        base(at)
        return at[0], s.lines[at[0]]["links"][key]

    def say(s, kind, key, to, *m): return dict(kind=kind, key=key, m=m, sig=s.net.sign(s.link(key)[1], kind, key, to, *m))
    def body(s, r): return dict(kid=r["kid"], tr=H("tr", r["pk"]), terms=r["terms"], su=r["su"], shares=r["origin"])
    def handed(s, r): return r and H("handed", r["kid"], r["j"], r["s"])      # the digest beside a report

    @step("owner", "terms", "pk")
    def expect(s, owner, terms, pk): s.words[owner] = dict(terms=terms, pk=pk)

    @step("owner", "key")
    def hello(s, owner, key):
        s.settle()
        (ek, lsk), (dk, e) = s.link(key), s.pair("kem")
        s.hands[e] = dict(dk=dk, owner=owner, key=key)
        return dict(e=e, key=key, sig=s.net.sign(lsk, "hello", owner, key, e))

    @step("e")
    def timeout(s, e): s.hands.pop(e, None)

    @step("e", "by", "kid", "su", "ct", "box", "sig")
    def take(s, e, by, kid, su, ct, box, sig):
        s.settle()
        base(s.hands.get(e, {}).get("owner") == by and s.net.valid(by, sig, "string", e, kid, su if s.on("set-up on link") else None, ct, box))
        hand = s.hands.pop(e)
        x, key = dict(s.net.unseal(s.net.decaps(hand["dk"], ct), box), su=su), hand["key"]
        who = origin(by) if s.on("owner from link") else x["owner"]
        no, form, w = s.say("refuse", key, by, kid), s.forms.get(x["su"]), s.words.get(who)
        base(form)
        fit = form["terms"] == x["terms"] and form["j"] == x["j"] and kid == H("import", who, x["su"], x["name"], x["terms"], x["pk"])      # step 3
        if kid in s.kids or (who if s.on("listed for owner") else None, kid) in s.listed:
            r = s.recs.get(kid)
            if not fit:
                return no
            if r is None and s.on("share stands") or r and r["s"] != x["s"] and s.on("same vectors"):
                return no
            return s.say("report", key, by, s.body(r or dict(x, kid=kid, origin=who)), s.handed(r))
        if w is None:
            return None if s.on("silent with no word") else no
        if w != dict(terms=x["terms"], pk=x["pk"]):
            return None if s.on("silent at another word") else no
        if not fit:
            return no
        if any(r["pk"] == x["pk"] for r in s.recs.values()) and s.on("one record"):
            return no
        r = dict(kid=kid, pk=x["pk"], origin=who, terms=x["terms"], su=x["su"], j=x["j"], s=x["s"], tried=False)
        del s.words[who]
        s.told[kid] = s.body(r)      # public fields, which outlive the share
        s.write("share before report", lambda: (s.recs.update({kid: r}), s.kids.update({kid: x["su"]}), s.procs.update({kid: dict(s=r["s"], sent=set(), appr=set())})))
        return s.say("report", key, by, s.body(r), s.handed(r))

    @step("by", "key", "kid", "sig")
    def asked(s, by, key, kid, sig):
        """An ask with no string. Under a name on its list for this owner, with no share that stands beside its set-up, it refuses."""
        s.settle()
        base(s.link(key) and s.net.valid(by, sig, "ask", by, key, kid))
        r, who = s.recs.get(kid), origin(by)
        r, held = r if r and r["su"] in s.forms else None, kid in s.kids and s.told[kid]["shares"] == who
        base(held or not r and (who if s.on("listed for owner") else None, kid) in s.listed)
        if held and (r or not s.on("share stands")):
            return s.say("report", key, by, s.body(r) if r else s.told[kid], s.handed(r))
        return s.say("refuse", key, by, kid) if s.on("refusal at ask") else None

    @step("by", "key", "kid", "sig")
    def erase(s, by, key, kid, sig):
        s.settle()
        base(s.link(key) and s.net.valid(by, sig, "erase", by, key, kid if s.on("kid in word") else None))
        who, r, held = origin(by), s.recs.get(kid), kid in s.kids
        gone = bool(r) and (r["origin"] == who or not s.on("origin names owner"))

        def act():
            if gone:
                del s.recs[kid]
                if not s.on("set-ups stay"):
                    s.forms.pop(r["su"], None)
            if not gone and not (held and not r) and s.on("name is listed"):
                s.listed.add((who if s.on("listed for owner") else None, kid))
        if gone and s.on("process goes"):
            del s.procs[kid]
        if s.on("handings go"):
            s.hands = {e: h for e, h in s.hands.items() if h["owner"] != by}
        s.write("erasure before report", act)
        if not (gone or s.on("report at repeat" if held else "report if never held")):
            return None
        return s.say("erased", key, by, kid)

    @step("by", "key", "pk", "nonce", "sig")
    def question(s, by, key, pk, nonce, sig):
        s.settle()
        base(s.net.valid(by, sig, "question", by, key, pk, nonce))
        if s.on("question ends handings"):
            s.hands = {e: h for e, h in s.hands.items() if h["owner"] != by}
        r = [r for r in s.recs.values() if r["pk"] == pk]
        return s.say("answer", key, by, nonce, s.body(r[0]) if r else None)

    @step("kid", "msg")
    def approve(s, kid, msg):
        s.settle()
        base(kid in s.procs and kid in s.recs)
        s.need(trial_first=s.recs[kid]["tried"])
        s.procs[kid]["appr"].add(msg)

    @step("by", "key", "kid", "msg", "sig")
    def tried(s, by, key, kid, msg, sig):
        s.settle()
        base(s.link(key) and kid in s.recs and s.net.valid(by, sig, "trial", by, key, kid, msg))
        s.need(trial_from_owner=s.recs[kid]["origin"] == origin(by))
        s.recs[kid]["tried"] = True

    @step("kid", "msg", "ct", "approver")
    def join(s, kid, msg, ct, approver):
        s.settle()
        base(kid in s.recs and kid in s.procs and s.recs[kid]["su"] in s.forms and (not approver or msg in s.procs[kid]["appr"]))
        s.need(trial_first=s.recs[kid]["tried"])
        s.net.joined.setdefault((kid, ct), set()).add(s.recs[kid]["j"])

    @step("kid", "ct")
    def release(s, kid, ct):
        """The checks are ideal. They need 2f + 1 parties in the run, and do not see a false point."""
        base(kid in s.recs and s.recs[kid]["j"] in s.net.joined.get((kid, ct), ()) and len(s.net.joined[kid, ct]) > 2 * s.recs[kid]["terms"][1])
        form = s.forms[s.recs[kid]["su"]]
        j, others = form["j"], s.net.joined[kid, ct] - {form["j"]}
        s.procs[kid]["sent"].add(ct), s.said.add(ct)
        s.net.points.setdefault(ct, {})[j] = s.procs[kid]["s"]
        point = s.procs[kid]["s"] + total(s.net.one(k, "mask", kid, ct) * phi(U, j) for U, k in form["seeds"].items())
        return point * pow(phi(others, j), -1, PRIME) + total(s.net.one(form["pair"][l], "pad", kid, ct) * (1 if j < l else -1) for l in others)

    @step("by", "key", "kid", "ct", "sig?")
    def released(s, by, key, kid, ct, sig=None):
        s.settle()
        base(s.corrupt or kid in s.recs and s.recs[kid]["origin"] == origin(by))
        s.need(request_from_owner=s.net.valid(by, sig, "request", by, key, kid, ct))
        s.need(word_under_trial=lambda: s.recs[kid]["tried"], has_released=lambda: ct in (s.procs[kid]["sent"] if s.on("memory of record") else s.said))
        return s.say("released", key, by, kid, ct)

    @step("ek")
    def leave(s, ek):
        s.settle()
        names = [n for n, x in s.forms.items() if x["ek"] == ek]
        keys = s.lines[ek]["links"]
        s.recs, s.procs = ({k: x for k, x in at.items() if s.kids.get(k) not in names} for at in (s.recs, s.procs))
        s.kids, s.forms = {k: n for k, n in s.kids.items() if n not in names}, {n: x for n, x in s.forms.items() if n not in names}
        s.hands = {e: h for e, h in s.hands.items() if h["key"] not in keys}
        s.lines[ek].update(d=None, links={})

    @step("ek", "nonce", "asker")
    def left(s, ek, nonce, asker):
        s.settle()
        base(ek in s.lines)
        s.need(has_left=not (s.lines[ek]["d"] or s.lines[ek]["links"] or any(x["ek"] == ek for x in s.forms.values())))
        return s.net.sign(s.lines[ek]["rsk"], "left", ek, nonce, asker)


class Owner(Stored):
    """disk holds all that lasts. fault names a number whose point is made wrong before any digest, and slip a number whose next send carries the string of another."""

    def __init__(s, net, name, corrupt=False, coarse=False, beside=None):
        super().__init__(net, name, corrupt)
        lsk, s.vk = s.pair("sig") if beside is None or beside.keeps("own link key") else (beside.disk["lsk"], beside.vk)
        if corrupt:
            net.tell(lsk)
        s.key = net.secret(1)[0]
        s.pk, s.me, s.coarse, s.fault, s.copies, s.started, s.after, s.before = H("pk", s.key), origin(s.vk), coarse, None, [], 0, False, None
        s.slip = {}
        s.disk = dict(key=s.key, pub=s.pk, seed=s.fresh(), lsk=lsk, lists={}, count=0, splits={}, note=False, frozen=False, stop=None, heard=None)
        s.restart()

    def restart(s): s.waiting, s.dead, s.nonce, s.answers, s.tested = (), set(), None, set(), False
    def read(s): s.net.show([s.disk, s.copies])
    def backup(s): s.copies.append(copy.deepcopy(s.disk)); return s.copies[-1]
    def whole(s): return s.disk["key"] is not None and H("pk", s.disk["key"]) == s.disk["pub"]      # step 1
    def sound(s): s.need(copy_passes=s.whole, copy_has_tr=s.disk["pub"] == s.pk)
    def gone(s, kid): return kid in s.dead or s.disk["splits"][kid]["dead"]
    def live(s): return next((k for k in s.disk["splits"] if not s.gone(k)), None)
    def digest(s, x): return H("retry", x["strings"], x["links"], x["marks"])
    def heard(s, kind, key, m, sig): base(s.net.valid(key, sig, kind, key, s.vk, *m))

    def split(s, last=False):
        """The live split, under its digest. Under the note nothing is handed or counted, by the rule on links, and after a load that passed a refusal or a drop still marks."""
        s.settle()
        kid = s.live()
        base(kid and s.disk["lsk"] and (last or not s.disk["note"]))
        x = s.disk["splits"][kid]
        if x["digest"] != s.digest(x) and s.keeps("digest"):
            s.mark(kid)
            base(False)
        return kid, x

    def mark(s, kid):
        base(s.disk["note"] != "bad")
        s.sound()
        if s.disk["stop"] == kid:
            return
        x = s.disk["splits"][kid]
        s.dead.add(kid)
        s.write("mark before words", lambda: x.update(dead=True, **(dict(strings=None, digest=None, bytes=None) if s.keeps("strings go at mark") else {})))

    @step("terms", "su", "ek", "links", "keys", "count?")
    def give(s, terms, su, ek, links, keys, count=None):
        """A word: a list with the name that all have reported and, after the load of a copy, the count."""
        s.settle()
        old = s.disk["lists"].get(terms)
        s.disk["lists"][terms] = dict(su=su, ek=ek, links=old["links"] if old and s.disk["note"] and not s.keeps("links again") else links, keys=keys)
        if count is not None and s.keeps("count again"):
            s.disk["count"] = count
        kid = s.live()
        if kid and not s.keeps("split keeps links"):
            x = s.disk["splits"][kid]
            x["links"] = dict(links)
            x["digest"] = s.digest(x)

    @step("terms")
    def start(s, terms):
        s.settle()
        D = s.disk
        base(D["lsk"] and s.whole() and terms in D["lists"] and not s.live() and D["count"] < CAP and not D["frozen"])
        s.sound(), s.need(start_after_good_load=D["note"] != "bad")
        L, (N, f, _) = D["lists"][terms], terms
        new = set(L["links"].values())
        s.need(different_links=len(new) == N, wait=all(new <= x["erased"] for x in D["splits"].values()), all_answers=not D["note"] or new <= D["heard"],
               later_answers=D["note"] or D["heard"] is None or new <= D["heard"])
        if not (s.keeps("not from leavers") or s.corrupt):
            base(all(set(x["links"].values()) <= x["erased"] for x in D["splits"].values()))
        b = s.fresh(64)
        k = s.net.both(b, D["seed"], "split", s.me, L["su"], terms)
        name = s.net.F(k, "name")
        kid = H("import", s.me, L["su"], name, terms, s.pk)
        at = lambda j: D["key"] + total(s.net.one(k, "s", i) * (j + 1) ** i for i in range(1, f + 1)) + (j == s.fault)
        x = dict(terms=terms, su=L["su"], links=dict(L["links"]), marks=set(), bytes=b, dead=False, erased=set(), reports=set(), trials=set(), counted=set(),
                 strings=[dict(owner=s.me, terms=terms, j=j, name=name, pk=s.pk, s=at(j)) for j in range(N)])
        x["digest"] = s.digest(x)
        s.started, s.after = s.started + 1, s.after or any(p == s.pk for p, _, _ in s.net.signed)
        s.before = copy.deepcopy(D) if not s.keeps("split before string") else None
        D["splits"][kid] = x
        D.update(count=D["count"] + 1, note=False)
        return kid

    def crash(s):
        """Without its rule the split is written only at the first report."""
        s.disk = s.before or s.disk
        s.disk.update([("note", False)] * (not s.keeps("note at start")) + [("stop", None)] * (not s.keeps("stop at start")))
        s.restart()

    @step("number", "e", "key", "sig")
    def send(s, number, e, key, sig):
        kid, x = s.split()
        base(x["links"].get(number) == key and s.net.valid(key, sig, "hello", s.vk, key, e) and number not in x["reports"])
        s.need(one_string_on_a_link=key not in x["marks"])
        x["marks"].add(key)
        x["digest"] = s.digest(x)
        ct, ss = s.net.encaps(e, s.fresh())
        box = s.net.seal(ss, x["strings"][s.slip.pop(number, number)])
        return dict(e=e, by=s.vk, kid=kid, su=x["su"], ct=ct, box=box, sig=s.net.sign(s.disk["lsk"], "string", e, kid, x["su"] if s.on("set-up on link") else None, ct, box))

    @step("number")
    def again(s, number):
        kid, x = s.split()
        key = x["links"][number]
        base(key in x["marks"] and number not in x["reports"])
        return dict(by=s.vk, key=key, kid=kid, sig=s.net.sign(s.disk["lsk"], "ask", s.vk, key, kid))

    @step("kind", "key", "m", "sig")
    def hear(s, kind, key, m, sig):
        s.settle()
        s.heard(kind, key, m, sig)
        D = s.disk
        if kind == "erased":
            base(m[0] in D["splits"] and s.gone(m[0]))
            return D["splits"][m[0]]["erased"].add(key)
        if kind == "answer":
            base(D["heard"] is not None and D["lsk"] and any(key in L["links"].values() for L in D["lists"].values()))
            s.need(own_nonce=m[0] == s.nonce, one_answer=key not in s.answers, answer_after_good_load=D["note"] != "bad")
            if m[1] and m[1]["kid"] not in D["splits"]:
                s.need(tr_of_key=m[1]["tr"] == H("tr", s.pk))
                if s.keeps("unknown kid") and (s.keeps("mark with answer") or s.whole()):      # without the second rule an answer counts though its mark fails or is not yet written
                    s.sound()
                    s.write("mark with answer", lambda: D["splits"].update({m[1]["kid"]: dict(links={}, strings=None, bytes=None, dead=True, erased=set())}))
            return s.answers.add(key), D["heard"].add(key)
        kid, x = s.split(kind == "refuse")
        number = [j for j, k in x["links"].items() if k == key]
        base(number)
        if kind == "refuse":
            s.need(refusal_names_live=m[0] == kid)
            return s.mark(kid) if s.keeps("refusal ends split") else None
        base(kind == "report" and m[0]["tr"] == H("tr", s.pk) and (m[0]["terms"], m[0]["su"], m[0]["shares"]) == (x["terms"], x["su"], s.me))
        s.need(report_names_live=m[0]["kid"] == kid)
        if s.keeps("digest beside report") and m[1] != H("handed", kid, number[0], x["strings"][number[0]]["s"]):
            return s.mark(kid) if s.keeps("refusal ends split") else None
        s.before = None
        x["reports"].add(number[0])

    @step("kid")
    def drop(s, kid):
        base(kid == s.split(True)[0])
        s.mark(kid)

    @step("kid")
    def words(s, kid):
        D = s.disk
        base(D["lsk"] and (s.corrupt or kid in D["splits"]) and not D["frozen"])
        s.need(dead_only=lambda: s.gone(kid)), s.sound()
        keys = {k for x in D["splits"].values() for k in x["links"].values()}
        if s.keeps("words on new links") or s.corrupt:
            keys |= {k for L in D["lists"].values() for k in L["links"].values()}
        if not s.corrupt:      # again until the report has come
            keys -= D["splits"][kid]["erased"]
        return {k: dict(by=s.vk, key=k, kid=kid, sig=s.net.sign(D["lsk"], "erase", s.vk, k, kid if s.on("kid in word") else None)) for k in sorted(keys)}

    @step()
    def trial(s):
        kid, x = s.split()
        s.need(trial_after_reports=len(x["reports"]) == x["terms"][0])
        if s.coarse and s.keeps("no mark after trial"):
            s.disk["stop"] = kid
        msg = ("trial", kid, s.fresh()) if s.keeps("fresh trial") else ("trial",)
        x["trials"].add(msg)
        return msg, s.shown(kid, msg, x["links"])

    def shown(s, kid, msg, links): return {j: dict(by=s.vk, key=k, kid=kid, msg=msg, sig=s.net.sign(s.disk["lsk"], "trial", s.vk, k, kid, msg)) for j, k in links.items()}

    @step("msg", "ct")
    def request(s, msg, ct):
        """After Verify the owner asks each number on its link for a word on this challenge."""
        kid, x = s.split()
        base(msg in x["trials"])
        s.need(verify=(s.pk, msg, ct) in s.net.signed)
        return {k: s.net.sign(s.disk["lsk"], "request", s.vk, k, kid, ct) for k in x["links"].values()}

    @step("msg", "ct", "word")
    def count(s, msg, ct, word):
        kid, x = s.split()
        base(msg in x["trials"] and word["kind"] == "released" and word["m"][0] == kid and word["key"] in x["links"].values())
        s.heard(**word)
        s.need(verify=(s.pk, msg, ct) in s.net.signed, word_names_challenge=word["m"][1] == ct)
        x["counted"].update(j for j, k in x["links"].items() if k == word["key"])

    @step()
    def finish(s):
        s.settle()
        D = s.disk
        base(D["lsk"] and D["key"] is not None and D["splits"] and not D["frozen"])
        kid = s.live() or list(D["splits"])[-1]
        x = D["splits"][kid]
        if not s.tested:
            base("terms" in x)
            s.need(no_note=not D["note"], live_at_erasure=not s.gone(kid))
            base(x["digest"] == s.digest(x) or not s.keeps("digest")) if s.gone(kid) else s.split(True)      # the mark has erased the digest
            s.need(all_reports=len(x["reports"]) == x["terms"][0], trial=len(x["counted"]) == x["terms"][0])
            if not s.keeps("one act"):
                s.tested = True
                return False
        D.update(key=None, seed=None)
        others = lambda: [y.update(strings=None, digest=None) for y in D["splits"].values() if y is not x]
        for rule, act in (("strings go", lambda: x.update(strings=None, digest=None)), ("other strings go", others), ("bytes go", lambda: x.update(bytes=None)), ("link key goes", lambda: D.update(lsk=None)), ("copies go", s.copies.clear)):
            if s.keeps(rule):
                act()
        return True

    def load(s, old):
        """The disk is lost, and a copy takes its place."""
        s.disk, s.before = copy.deepcopy(old), None
        s.restart()
        s.disk.update(note=True, heard=set())
        if s.coarse and s.keeps("coarse copy rests"):
            s.disk["frozen"] = True
            return
        s.disk["stop"] = None
        if s.keeps("links again"):
            s.disk["lists"] = {}
        try:
            s.sound()
            [s.mark(k) for k in s.disk["splits"] if not s.gone(k) and s.keeps("load marks")]
        except Refused as e:
            s.net.refused.append((s.name, "load", e.args[0]))
            s.disk["note"] = "bad"

    def ask(s):
        s.nonce, s.answers = s.fresh(), set()
        return s.nonce

    def waits(s, terms):
        D = s.disk
        return D["heard"] is not None and (D["note"] or s.keeps("later answers")) and not set(D["lists"][terms]["links"].values()) <= D["heard"]

    def asks(s, key, pk=None): return dict(by=s.vk, key=key, pk=pk or s.pk, nonce=s.nonce, sig=s.disk["lsk"] and s.net.sign(s.disk["lsk"], "question", s.vk, key, pk or s.pk, s.nonce))

    @step("terms", "number", "sig")
    def count_out(s, terms, number, sig):
        L, nonce, s.nonce = s.disk["lists"][terms], s.nonce, None
        base(number in range(len(L["keys"])))
        sent = [x for k, x in s.disk["splits"].items() if x.get("terms") == terms]
        s.need(erasure_report=all(x["dead"] and x["links"][number] in x["erased"] for x in sent), report_of_leaving=lambda: s.net.valid(L["keys"][number], sig, "left", L["ek"][number], nonce, s.name))
        return True
