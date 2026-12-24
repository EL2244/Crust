"""Parties for transfer_deal_inputs.py: holders, a dealer and takers of a key, with the tests of Tables 1a to 1c of proofs/nunatak-ot-as-specified.md.

The key is one value, held as a linear form, and a split puts it on a polynomial of degree T - 1. Stored MACs are K + D s for each ordered pair. A batch of the engine is ideal but for the test of these MACs,
and a signer sends its share times the challenge under one nonce. A test under base() raises Refused("base") and has no switch and no row. A write whose rule is dropped waits for the next step, so a restart in between loses it.
"""
import copy

from _second_seeds_parties import World, base, total
from _inputs_kit import *

DEALS, TRIES, MOST = 3, 30, 4      # caps on deals, on the attempts of a key and on those of a batch
num = lambda d: int.from_bytes(d, "little") % (PRIME - 1) + 1 if any(d) else 0
ZERO = (bytes(32), Lin(0))
sealed = lambda x: H("stored", {k: v for k, v in x.items() if k != "hash"})
name = lambda tr, S, form, fresh: H("session", tr, S, form, fresh)


def weight(S, j):
    out = 1
    for i in S:
        out = out * (1 if i == j else (i + 1) * pow(i - j, -1, PRIME)) % PRIME
    return out


class Stored(Party):
    waiting = ()

    def pair(s, kind):
        sk, pk = s.net.pair(kind)
        if s.corrupt:
            s.net.tell(sk)
        return sk, pk

    def write(s, rule, act):
        if s.on(rule):
            return act()
        s.waiting = [*s.waiting, act]

    def settle(s):
        acts, s.waiting = s.waiting, ()
        [a() for a in acts]

    def on(s, rule): return s.keeps(rule) or rule not in s.net.drop      # a cheater forms what the other end expects


class Holder(Stored):
    """fault names a fault at the next store: in memory before the hash ("list", "share"), or on the way to the disk ("disk")."""

    def __init__(s, net, name, corrupt=False, values=False):
        super().__init__(net, name, corrupt)
        (s.lsk, s.vk), (s.dk, s.ek) = s.pair("sig"), s.pair("kem")      # the second pair stands for a link that can repeat a message
        s.disk, s.names, s.values, s.fault, s.hands, s.waits, s.kept = {}, set(), values, None, {}, set(), []
        s.sum = H("names", s.names)
        s.restart()

    def restart(s):
        s.waiting, s.words, s.sessions, s.signers, s.consents = (), {}, {}, {}, {}
        s.hands = {} if s.on("openings die") else s.hands
        s.waits = set() if s.on("values die") else s.waits
        for part, at in s.kept:
            s.signers[part["inst"]] = dict(part, at=at, used=set(), ok=None)

    def read(s): s.net.show([s.lsk, s.dk, s.disk, s.hands, s.sessions, s.signers])
    def say(s, kind, to, *m): return dict(kind=kind, key=s.vk, m=m, sig=s.net.sign(s.lsk, kind, s.vk, to, *m))
    def fits(s, r): s.need(length=len(r["keys"]) == r["N"] - 1, no_zero_delta=lambda: all(num(d) for d, _ in r["keys"].values()))

    def load(s, at):
        base(at in s.disk)
        r = s.disk[at]
        s.fits(r), s.need(load_hash=r["hash"] == sealed(r))
        return r

    def report(s, by, tr, r):
        whole = ("pk", "j", "list", "T", "N", "form", "source", "use") if s.on("whole record") else ()
        return s.say("report", by, tr, H("report", [r[k] for k in ("s", "macs", "keys", "kept", *whole)]))

    @step("dealer", "terms")
    def expect(s, dealer, terms):
        base(terms["list"].count(s.vk) >= 1)
        s.words[dealer, terms["use"] if s.on("word by use") else None] = terms

    @step("dealer")
    def hello(s, dealer):
        s.settle()
        dk, e = s.pair("kem")
        s.hands[e] = dict(dk=dk, dealer=dealer)
        return dict(e=e, key=s.vk, sig=s.net.sign(s.lsk, "hello", s.vk, dealer, e))

    @step("dealer")
    def lasting(s, dealer): return dict(e=s.ek, key=s.vk, sig=s.net.sign(s.lsk, "hello", s.vk, dealer, s.ek))

    def opened(s, e, by, tr, use, ct, box, sig, kind, ends=True):
        base(s.net.valid(by, sig, kind, by, s.vk, e, tr, use, ct, box) and (e == s.ek or s.hands.get(e, {}).get("dealer") == by))
        dk = s.dk if e == s.ek else s.hands.pop(e)["dk"] if ends else s.hands[e]["dk"]
        return s.net.unseal(s.net.decaps(dk, ct), box)

    @step("e", "by", "tr", "use", "ct", "box", "sig")
    def take(s, e, by, tr, use, ct, box, sig):
        s.settle()
        base(e != s.ek)
        x = s.opened(e, by, tr, use, ct, box, sig, "string", False)
        empty = x is None and (by, tr) not in s.disk      # None is the empty string, and this one finds no record
        if not (empty and s.on("handing stays")):
            del s.hands[e]
        if s.corrupt:
            s.net.show(x)
        s.need(hash_of_names=s.sum == H("names", s.names))
        if empty and (s.corrupt or s.on("silent on empty")):      # a cheater that has no string of its own stays silent too
            return None
        who = by if s.on("dealer from link") or x is None else x["dealer"]
        word = who, use if s.on("word by use") else None
        no, w = s.say("refuse", by, tr), s.words.get(word)
        if (who, tr) in s.disk and (x is None or s.on("no replacing")):
            return s.report(by, tr, s.load((who, tr))) if s.on("report at retry") else None
        if w is None and (who, tr) not in s.disk and s.keeps("word needed"):
            return None if s.on("silent with no word") else no
        try:
            base(x is not None and tr == H("tr", x["pk"]) and 0 <= x["j"] < x["N"] == len(x["list"]))
            s.need(one_record=all(at == (who, tr) or at[1] != tr for at in s.disk), names_stay=tr not in s.names, terms_equal=not w or all(x[k] == w[k] for k in w),
                   own_number=x["list"][x["j"]] == s.vk)
            s.fits(x)
        except Refused as e:
            s.net.refused.append((s.name, "take", e.args[0]))
            return None if e.args[0] == "terms equal" and s.on("silent on other terms") else no
        r, fault, s.fault = dict(x, dealer=who, count=0), s.fault, None
        if fault in ("list", "share"):
            r.update({"list": [bytes(32)] * x["N"]} if fault == "list" else {"s": Lin(0)})
        r["hash"] = sealed(r)
        s.words.pop(word, None)
        s.write("store before report", lambda: s.disk.update({(who, tr): dict(r, s=Lin(0)) if fault == "disk" else r}))
        return s.report(by, tr, s.load((who, tr)) if s.on("report from store") and (who, tr) in s.disk else r)

    @step()
    def timeout(s):
        s.settle()
        s.hands, s.waits = {}, set()
        if not (s.on("no own erasure") or s.corrupt):      # no signed string has reached it
            s.disk = {}

    @step("dealer", "tr")
    def remove(s, dealer, tr):
        s.settle()
        base((dealer, tr) in s.disk)
        del s.disk[dealer, tr]
        s.names.add(tr)
        s.sum = H("names", s.names)
        s.waits, s.hands = set(), {e: h for e, h in s.hands.items() if h["dealer"] != dealer}
        if s.on("link keys go"):
            s.dk, s.ek = s.pair("kem")
        if s.on("removal ends work"):
            s.sessions, s.signers = ({k: x for k, x in at.items() if x["at"] != (dealer, tr)} for at in (s.sessions, s.signers))

    @step("dealer", "tr", "S", "form?")
    def setup(s, dealer, tr, S, form=None):
        s.settle()
        r = s.load((dealer, tr))
        s.need(source_at_setup=r["source"] == "engine")
        form = r["form"] if s.on("form from record") or form is None else form
        base(form == 1 and len(S) == len(set(S)) == r["T"] and r["j"] in S and all(0 <= j < r["N"] for j in S))
        v = s.fresh()
        s.sessions[v] = dict(at=(dealer, tr), S=S, form=form, s=r["s"])
        return v

    def counts(s, r, tries):
        s.need(cap_on_attempts=r["count"] + tries <= (TRIES // r["N"] if s.on("part of the cap") else TRIES))
        s.write("count first", lambda: (r.update(count=r["count"] + tries), r.update(hash=sealed(r))))

    @step("v", "values", "batch", "tries")
    def join(s, v, values, batch, tries):
        """It puts its share and MACs on the links of the batch, which show nothing."""
        s.settle()
        base(v in s.sessions)
        x = s.sessions[v]
        r = s.load(x["at"])
        base(values[x["S"].index(r["j"])] == v and r["kept"] == H("kept", x["at"][1], r["j"], r["T"], r["N"], r["s"]) and 1 <= tries <= MOST)
        inst = name(x["at"][1], x["S"], x["form"], (values, batch))
        base(inst not in x.setdefault("joined", {}))
        s.counts(r, tries)
        x["joined"][inst] = tries
        if not s.corrupt:
            s.net.tries.setdefault(r["pk"], {})[inst] = tries
        for h in x["S"]:
            s.net.links[inst, r["j"], h] = s.vk, r["s"], r["macs"].get(h, Lin(0))
        return inst

    @step("v", "inst")
    def passes(s, v, inst):
        base(v in s.sessions and inst in s.sessions[v].get("joined", ()) and inst not in s.signers)
        x = s.sessions[v]
        r = s.load(x["at"])
        for j in x["S"]:
            end, share, mac = s.net.links.get((inst, j, r["j"]), (None, None, None))
            d, K = r["keys"].get(j, ZERO)
            base(j == r["j"] or s.corrupt or end == r["list"][j] and mac == K + share * num(d))
            s.net.under.setdefault((inst, s.name), {})[j] = share
        s.signers[inst] = dict(at=x["at"], S=x["S"], form=x["form"], j=r["j"], s=r["s"], xi=list(s.net.stream(s.fresh(), x["joined"][inst], "nonce")), used=set(), ok=None)
        return True

    @step()
    def value(s):
        v = s.fresh()
        s.waits.add(v)
        return v

    @step("e", "by", "tr", "use", "ct", "box", "sig")
    def part(s, e, by, tr, use, ct, box, sig):
        s.settle()
        at = next((a for a in s.disk if a[1] == tr), None)
        r = s.load(at)
        s.need(sender=by == r["dealer"])
        x = s.opened(e, by, tr, use, ct, box, sig, "part", s.on("opening ends"))
        if s.corrupt:
            s.net.show(x)
        second = s.values if s.on("delivery from record") else x["values"] is not None
        s.need(opening_needed=second or e != s.ek)      # the first form needs an opening
        S, mine = x["S"], None
        base(r["source"] == "dealer" and len(S) == len(set(S)) == r["T"] and S[x["place"]] == r["j"] and x["form"] == r["form"] and x["sid"] == name(tr, S, x["form"], x["fresh"]))
        if second:
            base(x["values"] is not None and len(x["values"]) == len(S) and x["fresh"] == H("fresh", x["values"]))
            mine = x["values"][x["place"]]
            s.need(own_value=mine in s.waits)
        else:
            s.need(no_values=x["values"] is None, name_is_new=all(g.get("sid") != x["sid"] for g in s.signers.values()))
        s.need(digest=x["dig"] == H("share", x["sid"], x["place"], r["s"]))
        if s.on("count at a part"):
            s.counts(r, len(x["xi"]))
        if not s.corrupt:
            s.net.tries.setdefault(r["pk"], {})[x["inst"]] = len(x["xi"])
        if s.on("value forgotten"):
            s.waits.discard(mine)
        p = dict(inst=x["inst"], sid=x["sid"], S=S, form=x["form"], j=r["j"], s=r["s"], xi=x["xi"])
        if not s.on("part in memory"):
            s.kept.append((p, at))
        s.signers[x["inst"]] = dict(p, at=at, used=set(), ok=None)
        return x["inst"]

    @step("inst")
    def close(s, inst): s.signers.pop(inst, None)      # the host may drop a signer at any time

    @step("dealer", "tr", "msg", "consent", "inst")
    def approve(s, dealer, tr, msg, consent, inst):
        """A word of the application."""
        s.settle()
        base(inst in s.signers and s.signers[inst]["at"][1] == tr)
        s.need(word_names_dealer=s.signers[inst]["at"][0] == dealer)
        s.consents[consent] = dict(at=s.signers[inst]["at"], S=set(s.signers[inst]["S"]), msg=msg, inst=inst)
        s.signers[inst].update(ok=consent)

    @step("consent", "inst")
    def move(s, consent, inst):
        """The network names the approval and the batch."""
        s.settle()
        base(consent in s.consents and inst in s.signers and inst != s.consents[consent]["inst"])
        a = s.consents[consent]
        s.need(same_record=s.signers[inst]["at"] == a["at"], same_set=set(s.signers[inst]["S"]) == a["S"], none_after_release=s.signers.get(a["inst"], {}).get("ok") == consent)
        if s.on("old signer goes"):
            s.signers.pop(a["inst"], None)
        a["inst"] = inst
        s.signers[inst].update(ok=consent)
        return True

    @step("inst", "a", "c")
    def sign(s, inst, a, c):
        base(inst in s.signers)
        x = s.signers[inst]
        base(0 <= a < len(x["xi"]) and a not in x["used"] and x["ok"] in s.consents)
        s.net.out.append(dict(inst=inst, a=a, c=c, j=x["j"], S=x["S"], msg=s.consents[x["ok"]]["msg"], tr=x["at"][1], by=s.name, s=x["s"], honest=not s.corrupt))
        x["used"].add(a), x.update(ok=None)
        return x["xi"][a] + x["s"] * (c * weight(x["S"], x["j"]))


class Dealer(Stored):
    """disk holds all that lasts. slip names a pair (link, number) for the next send, and hole a fault before any hash ("zero" or "short", with verifier and prover)."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        (lsk, s.vk), s.vault, s.marked = s.pair("sig"), set(), set()      # the hashes of the deals in its own backups, and the uses that its operator knows as spent
        s.disk, s.copies, s.slip, s.hole, s.started, s.last, s.seed = dict(lsk=lsk, count={}, sum=H("count", {}), deals={}, rests=set(), note=False, spent=set()), [], None, None, {}, None, None
        s.restart()

    def restart(s):
        s.waiting, s.tested, s.gone, s.handed = (), set(), set(), {}
        if not s.keeps("rests last"):
            s.disk["rests"] = set()
        if s.disk["note"] and s.keeps("note rests again"):
            s.rest()
        s.open = s.disk.get("open", {})
        [p.update(sent=set()) for p in s.open.values()]

    def read(s, key=False): s.net.show([s.disk["deals"], s.copies, s.open, s.disk["lsk"] if key else None])
    def backup(s): s.copies.append(copy.deepcopy(s.disk["deals"])), s.vault.update(x["hash"] for x in s.disk["deals"].values()); return copy.deepcopy(s.disk)
    def save(s, x): x["hash"] = sealed(x)
    def signed(s, kind, *m): return s.net.sign(s.disk["lsk"], kind, s.vk, *m)

    def deal(s, tr, *states, settle=True):
        settle and s.settle()
        base(tr in s.disk["deals"] and tr not in s.disk["rests"])
        x = s.disk["deals"][tr]
        if x["hash"] != sealed(x) and s.keeps("dealer hash"):
            s.disk["rests"].add(tr)
            raise Refused("dealer hash")
        base(not states or ("dropped" if tr in s.gone else x["state"]) in states)
        return x

    def strings(s, seeds, terms):
        (a, b), T, N = seeds, terms["T"], terms["N"]
        key = s.net.one(a, "key", T, N)
        pk = H("pk", key)
        tr, at = H("tr", pk), [key + total(s.net.one(a, "share", T, N, i) * (j + 1) ** i for i in range(1, T)) for j in range(N)]
        d = {(h, j): (s.net.F(b, "delta", tr, h, j), s.net.one(b, "keys", tr, h, j)) for h in range(N) for j in range(N) if h != j}
        if s.hole:
            d[s.hole[1:]] = ZERO
        s.net.keys[pk], s.net.true[tr] = key, at
        return tr, [dict(terms, dealer=s.vk, pk=pk, j=j, s=at[j], kept=H("kept", tr, j, T, N, at[j]), macs={h: d[h, j][1] + at[j] * num(d[h, j][0]) for h in range(N) if h != j},
                         keys={i: d[j, i] for i in range(N) if i != j and s.hole != ("short", j, i)}) for j in range(N)]

    @step("terms", "count?")
    def start(s, terms, count=None):
        s.settle()
        D = s.disk
        use = terms["use"]
        if D["note"] or D["sum"] != H("count", D["count"]) and s.keeps("hash of the count"):
            base(count is not None)
            s.recount(count=count)
        base(2 <= terms["T"] <= terms["N"] == len(terms["list"]))
        s.need(distinct_keys=len(set(terms["list"])) == terms["N"], stock_needs_sessions=terms["form"] == 1 or terms["source"] == "dealer", cap_on_deals=D["count"].get(use, 0) < DEALS, new_use=use not in D["spent"])
        seeds = s.last if s.last and not s.keeps("fresh seeds") else (s.fresh(), s.fresh())
        tr, strings = s.strings(seeds, terms)
        s.need(new_name=tr not in D["deals"])
        x = dict(state="open", pk=strings[0]["pk"], terms=terms, map={k: j for j, k in reversed(list(enumerate(terms["list"])))}, seeds=seeds, strings=strings, sent=set(), reports=set(), mark=None)
        s.save(x)
        s.started[use] = s.started.get(use, 0) + 1      # the record of its operator
        s.last, s.before = seeds, None if s.keeps("deal before string") else copy.deepcopy(D)
        D["deals"][tr] = x
        s.gone.discard(tr)
        D["count"][use] = D["count"].get(use, 0) + 1
        D["sum"] = H("count", D["count"])
        return tr

    @step("count")
    def recount(s, count):
        """A word gives the counts, and this write ends the note."""
        s.keeps("rests before note ends") and s.rest()
        count = count if s.keeps("count again") else s.disk["count"]
        s.disk.update(note=False, count=count, sum=H("count", count), spent=set(s.marked) if s.keeps("uses again") else s.disk["spent"])

    def crash(s):
        """Without its rule the write of a start waits for the first report. The mark of a link stores the deal, and not the count."""
        s.disk = getattr(s, "before", None) or s.disk
        s.before = None
        s.restart()

    def hand(s, kind, key, e, tr, use, load):
        ct, ss = s.net.encaps(e, s.fresh())
        box = s.net.seal(ss, load)
        return dict(e=e, by=s.vk, tr=tr, use=use, ct=ct, box=box, sig=s.signed(kind, key, e, tr, use, ct, box))

    @step("tr", "number", "e", "key", "sig")
    def send(s, tr, number, e, key, sig):
        x = s.deal(tr, "open")
        base(s.net.valid(key, sig, "hello", key, s.vk, e))
        s.need(link_of_number=key in x["map"] and (number == x["map"][key] or x["terms"]["list"][number] == key))
        again = s.handed.get((tr, key), {}).get("e") == e      # this handing has its sealed bytes
        if again and s.on("same bytes"):
            return s.handed[tr, key]
        link = key if s.keeps("link named by key") else number
        if link in x["sent"] and not again and s.keeps("once a link"):
            return s.hand("string", key, e, tr, x["terms"]["use"], None)
        s.write("link marked first", lambda: (x["sent"].add(link), s.save(x), s.before and s.before["deals"].update({tr: x})))
        slip, s.slip = s.slip, None
        m = s.handed[tr, key] = s.hand("string", key, e, tr, x["terms"]["use"], x["strings"][slip[1] if slip and slip[0] == number else number])
        return m

    def stray(s, tr, number, e, key, sig):
        """A fault: the string of this number leaves on this link outside all steps."""
        x = s.disk["deals"][tr]
        return s.hand("string", key, e, tr, x["terms"]["use"], x["strings"][number])

    def drop(s, tr):
        x = s.disk["deals"][tr]
        s.need(no_drop_after_mark=x["state"] != "marked")
        s.gone.add(tr)
        s.handed = {k: m for k, m in s.handed.items() if k[0] != tr}
        s.write("drop stored", lambda: (x.update(state="dropped", **(dict(seeds=None, strings=None, reports=set()) if s.keeps("drop erases") else {})), s.save(x)))

    @step("tr")
    def give_up(s, tr): s.deal(tr); s.drop(tr)

    @step("kind", "key", "m", "sig")
    def hear(s, kind, key, m, sig):
        base(s.net.valid(key, sig, kind, key, s.vk, *m))
        tr = m[0] if s.keeps("report names deal") else list(s.disk["deals"])[-1]
        x = s.deal(tr)
        base(key in x["map"] and x["strings"])
        if kind == "refuse":
            return s.drop(tr) if s.keeps("refusal drops") else None
        whole = ("pk", "j", "list", "T", "N", "form", "source", "use") if s.keeps("whole record") else ()
        fit = [j for j, k in enumerate(x["terms"]["list"]) if k == key and m[1] == H("report", [x["strings"][j][f] for f in ("s", "macs", "keys", "kept", *whole)])]
        if not fit and s.keeps("compare"):
            return s.drop(tr) if s.keeps("mismatch drops") else None
        s.before = None
        x["reports"].update(fit or [x["map"][key]])
        s.save(x)

    @step("tr")
    def finish(s, tr):
        """The signed string, or None."""
        x = s.deal(tr, "open", "dropped", "marked")
        if x["state"] == "marked":
            return x["mark"]
        if tr not in s.tested:
            s.need(note_bars_mark=not s.disk["note"], open_at_mark=x["state"] == "open" and tr not in s.gone, all_reports=len(x["reports"]) == x["terms"]["N"],
                   use_at_mark=x["terms"]["use"] not in s.disk["spent"])
            base(x["strings"] or x["state"] != "open" or s.corrupt)
            if not s.keeps("one act"):
                return s.tested.add(tr)
        body = dict(x["terms"], pk=x["pk"])
        mark = dict(body=body, sig=s.signed("key", body))
        s.write("mark before string", lambda: s.mark(x, "marked", mark, x["terms"]["source"] == "engine"))
        return mark

    def mark(s, x, state, mark, erase):
        x.update(state=state, mark=mark)
        s.disk["spent"].add(x["terms"]["use"]), s.marked.add(x["terms"]["use"])
        for rule, go in (("seeds go", lambda: x.update(seeds=None)), ("strings go", lambda: x.update(strings=None)), ("copies go", s.copies.clear)):
            if erase and s.keeps(rule):
                go()
        s.save(x)

    @step("tr")
    def retire(s, tr):
        x = s.deal(tr, "marked")
        if s.keeps("retire ends all"):
            s.mark(x, "retired", None, True)
            s.open = {k: p for k, p in s.open.items() if p["tr"] != tr}

    def load(s, old, cut=False):
        """The disk is lost, and a copy takes its place under the note. cut is a crash before the rests are stored."""
        s.disk, s.before = dict(copy.deepcopy(old), note=True), None
        s.restart()
        cut or s.rest()

    def rest(s):
        for tr, x in s.disk["deals"].items():
            if x["state"] == "open" and s.keeps("copy rests") or x["state"] == "marked" and x["terms"]["source"] == "dealer" and s.keeps("marked copy rests"):
                s.disk["rests"].add(tr)
                if not s.keeps("rest keeps"):
                    x.update(seeds=None, strings=None)

    @step("tr", "mark", "word", "old?")
    def lift(s, tr, mark, word, old=None):
        """A copy that passes its hash and its own signed string take a deal out of rest."""
        x = old or s.disk["deals"][tr]
        base(tr in s.disk["rests"] and x["hash"] == sealed(x) and x["state"] in ("open", "marked") and x["strings"] and mark["body"] == dict(x["terms"], pk=x["pk"]) and H("tr", x["pk"]) == tr)
        s.need(word_at_lift=word, own_backup=old is None or old["hash"] in s.vault)
        s.need(own_signature=s.net.valid(s.vk, mark["sig"], "key", s.vk, mark["body"]))
        s.disk["deals"][tr] = x
        s.mark(x, "marked", mark, x["terms"]["source"] == "engine" and s.keeps("end of rest erases"))
        s.disk["rests"].discard(tr)
        return True

    @step("tr", "S", "tries", "values?", "shares?")
    def session(s, tr, S, tries, values=None, shares=None):
        x = s.deal(tr, "marked")
        t = x["terms"]
        base(x["strings"] and t["source"] == "dealer" and len(S) == len(set(S)) == t["T"] and all(0 <= j < t["N"] for j in S) and tries >= 1)
        s.need(size_of_session=tries <= MOST)
        seed = s.seed if s.seed and not s.keeps("fresh session seed") else s.fresh()
        s.seed, k, inst = seed, s.net.F(seed, "dealer", tr, S, t["form"], tries), s.net.rng.bytes(16)
        own = {j: x["strings"][j]["s"] for j in S} | ({} if s.keeps("own shares") else shares or {})
        fresh = H("fresh", values or [s.net.F(k, "fresh", i) for i in range(len(S))])
        sid, K = name(tr, S, t["form"], fresh), lambda h, j: s.net.one(k, "keys", h, j)
        s.net.under[inst] = own
        s.open[inst] = dict(tr=tr, S=S, sent=set(), parts=[dict(inst=inst, S=S, place=i, form=t["form"], fresh=fresh, values=values, sid=sid, xi=list(s.net.stream(k, tries, "nonce", i)),
                                                              dig=H("share", sid, i, own[j]), macs={h: K(h, j) + own[j] for h in S if h != j},
                                                              keys={h: K(j, h) for h in S if h != j}) for i, j in enumerate(S)])
        if not s.keeps("parts in memory"):
            s.disk["open"] = s.open
        return inst

    @step("inst", "place", "e", "key", "sig")
    def part(s, inst, place, e, key, sig):
        base(inst in s.open)
        p = s.open[inst]
        x = s.deal(p["tr"], "marked", settle=False)
        base(key in x["map"] and 0 <= place < len(p["S"]) and s.net.valid(key, sig, "hello", key, s.vk, e))
        s.need(link_of_place=x["map"][key] == p["S"][place], part_once=place not in p["sent"])
        p["sent"].add(place)
        return s.hand("part", key, e, p["tr"], x["terms"]["use"], p["parts"][place])


class Taker(Party):
    """An outsider, or the caller of a holder that gives the key out."""

    def __init__(s, net, dealer, terms):
        super().__init__(net, "taker")
        s.dealer, s.terms, s.pk, s.retired = dealer, terms, None, set()

    @step("body", "sig")
    def take(s, body, sig):
        s.need(signature=s.net.valid(s.dealer, sig, "key", s.dealer, body), terms_of_taker=all(body[k] == s.terms[k] for k in ("list", "T", "N", "form")),
               source_of_taker=body["source"] == s.terms["source"], use_of_taker=body["use"] == s.terms["use"],
               not_retired=H("tr", body["pk"]) not in s.retired, key_stays=s.pk in (None, body["pk"]))
        s.pk = body["pk"]

    @step("tr")
    def retire(s, tr):
        s.retired.add(tr)
        s.pk = None

    @step("pk")
    def own(s, pk):
        s.need(caller_waits=False)
        s.pk = pk
