"""The owner of an import for nunatak_hosts_inputs.py, with the tests of Table G of proofs/nunatak.md.

disk holds all that lasts but the counter. A split stores a table of holders, each with its identity key and the key of its link, and the place in this table for each number.
One digest ends all that the record holds beside the two secret keys. Each act tests it first and forms it anew at its end.
The load of a copy is a fault that leaves no note, unless the net asks for the note of the rule on links.
"""
import copy
import functools

from _nunatak_hosts_host import *


def act(rests=None, settle=True):
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            base(s.disk["lsk"])
            s.old = s.old or s.disk["end"] != s.counter and s.keeps("ends at the counter")
            if s.torn() and s.keeps("digest at the owner"):
                if s.keeps("a failure makes the record old"):
                    s.old = True
                else:      # in place of the rule it voids with no word and seals the torn record
                    s.mark(), s.close()
                    base(False)
            s.need(**{rests: not s.old}) if rests else base(not s.old)
            try:
                settle and s.settle()
                return f(s, **m)
            finally:
                s.close()
        return run
    return mark


class Owner(Stored):
    def __init__(s, net, name="owner", corrupt=False, beside=None):
        super().__init__(net, name, corrupt)
        lsk, s.vk = s.pair("sig") if beside is None or beside.keeps("own link key") else (beside.disk["lsk"], beside.vk)
        s.key = tuple(net.secret(2))
        net.shorts.append(s.key), net.show(img(s.key)), net.show(s.key if corrupt else None)
        s.pk, s.counter, s.copies, s.before, s.told, s.note = img(s.key), 0, [], None, -1, False
        s.tr, s.given, s.newest, s.log, s.slip = tr_of(s.pk), [], {}, [], {}      # given, newest: the record of its operator; log: for the judge only; slip: a fault that seals the bytes of another number
        s.disk = dict(key=s.key, lsk=lsk, list=None, links={}, splits=[], hand=None, void=None, orders={}, clear={}, ruins=set(), end=0)
        s.close(), s.restart()

    def sum(s): return H("record", {k: v for k, v in s.disk.items() if k not in ("key", "lsk", "sum")})
    def close(s): s.disk["sum"] = s.sum()
    def torn(s): return s.disk["sum"] != s.sum()

    def restart(s):
        s.later, s.voided, s.ended, s.tested, s.keys = (), None, [], False, None
        s.old = s.note or s.disk["end"] != s.counter and s.keeps("ends at the counter") or s.torn() and s.keeps("digest at the owner") and s.keeps("a failure makes the record old")

    def crash(s):
        """Without its rule a split is written only at the first report."""
        if s.before:
            s.disk = s.before | dict(end=s.disk["end"])
            s.close()
        s.restart()

    def load(s, old):
        s.disk, s.before, s.note = copy.deepcopy(old), None, s.net.notes
        if not s.keeps("counter stays"):
            s.counter = old["end"]
        s.restart()

    def read(s): s.net.show([s.disk, s.copies])
    def backup(s): s.copies.append(copy.deepcopy(s.disk)); return s.copies[-1]
    def whole(s): return s.disk["key"] is not None and img(s.disk["key"]) == s.pk      # steps 1 to 4 of Split
    def holders(s, x): return [x["table"][p] for p in x["at"]]
    def void_at(s): return max((v for v in (s.disk["void"], s.voided) if v is not None), default=-1)
    def dead(s, x): return x["dead"] or any(x is y for y in s.ended)
    def live(s): return next((x for x in s.disk["splits"] if not s.dead(x)), None)
    def wiped(s, ik): return s.disk["clear"].get(ik, -1) >= s.void_at() or ik in s.disk["ruins"]
    def off(s, x, ik): return ik in x["erased"] or ik in s.disk["ruins"]

    def number(s):
        s.counter += 1
        s.disk["end"] = s.counter
        return s.counter

    def apart(s, *links): return len(set((all := {k: v for x in links for k, v in dict(x).items()}).values())) == len(all)

    def listed(s, table, more=()):
        D = s.disk
        for ik, lk in (dict(more) | dict(table)).items():
            if D["links"].get(ik, lk) != lk and s.keeps("a new key drops reports"):
                D["clear"].pop(ik, None), D["orders"].pop(ik, None), [x["erased"].discard(ik) for x in D["splits"]]
            if D["links"].get(ik, lk) != lk and s.keeps("a new key ends the old one"):
                [x.update(table=tuple((i, lk if i == ik else k) for i, k in x["table"])) for x in D["splits"]]
        D["list"], D["links"] = table, D["links"] | dict(more) | dict(table)

    @step("table", "more?")
    @act("no word on an old record")
    def give(s, table, more=()):
        base(len(dict(table)) == 3)
        s.need(a_change_takes_a_void=not s.live(), links_differ=s.apart(s.disk["links"], more, table))
        s.keeps("a word raises the counter") and s.number()
        s.listed(table, more)
        if x := s.live():
            x.update(table=table, at=[0, 1, 2])
        return True

    @step()
    @act()
    def start(s):
        D = s.disk
        base(s.whole() and D["list"] and not s.live())
        s.need(holders_on_the_list=s.void_at() < 0 or all(s.wiped(ik) for ik, _ in D["list"]), two_of_each_split=all(len({ik for ik, _ in s.holders(x) if s.off(x, ik)}) >= 2 for x in D["splits"]))
        seed = s.fresh()
        k = flow(32, seed, D["key"], D["list"]) if s.keeps("the split reads the key") else s.net.F(seed, "split", D["list"])      # step 1 of Split
        p = [(s.net.one(k, "x", j), s.net.one(k, "y", j)) for j in (0, 1)]
        p.append((D["key"][0] - p[0][0] - p[1][0], D["key"][1] - p[0][1] - p[1][1]))
        s.before = None if s.keeps("split stored first") else copy.deepcopy(D)
        D["splits"].append(dict(seed=seed, bytes=[dict(pk=s.pk, pieces=[p[j] for j in others(i)]) for i in range(3)], table=D["list"], at=[0, 1, 2], dead=False, erased=set(), born=s.counter))
        s.log.append((D["list"], set(), s.counter))
        return True

    @step()
    @act()
    def hand(s):
        x, s.keys = s.live(), [s.fresh() for _ in range(3)]
        base(x)
        s.disk["hand"] = dict(num=s.number(), receipts=[H(k, b) for k, b in zip(s.keys, x["bytes"])], sent=set(), reports={})
        return s.disk["hand"]["num"]

    @step("number", "e", "key", "sig")
    @act()
    def send(s, number, e, key, sig):
        x, h = s.live() or not s.keeps("the live split only") and s.disk["splits"][-1], s.disk["hand"]
        base(x and x["bytes"] and h and s.keys and (number not in h["sent"] or s.dead(x)) and h["num"] > x["born"] and number in range(3))
        s.need(link_ends_at_the_holder=s.holders(x)[number][1] == key and s.net.valid(key, sig, "hello", key, s.vk, e))
        ct, ss = s.net.encaps(e, s.fresh())
        box, to = s.net.seal(ss, dict(bytes=x["bytes"][s.slip.pop(number, number)], key=s.keys[number])), s.holders(x)[number][0]
        s.need(sealed_bytes=lambda: [s.net.unseal(ss, box)["bytes"]] == [b for b, (_, lk) in zip(x["bytes"], s.holders(x)) if lk == key][:1])      # the first entry under this key
        h["sent"].add(number)
        return dict(e=e, by=s.vk, to=to, i=number, num=h["num"], ct=ct, box=box, sig=s.net.sign(s.disk["lsk"], "handing", s.vk, key, to, number, e, h["num"], ct, box if s.on("bytes are authentic") else None))

    def count(s, ik, void):
        s.disk["clear"][ik] = void
        [x["erased"].add(ik) for x in s.disk["splits"] if x["born"] < void], [e.add(ik) for _, e, born in s.log if born < void]
        return True

    @step("kind", "key", "m", "sig")
    @act()
    def hear(s, kind, key, m, sig):
        D = s.disk
        if kind == "erased":
            base(s.net.valid(key, sig, kind, key, s.vk if s.keeps("ends of an erasure") else None, m))
            base(m["owner"] == (s.vk if s.keeps("owner in an erasure") else None) and m["tr"] == (s.tr if s.keeps("key in an erasure") else None))
            at = [ik for ik, lk in [*D["links"].items(), *(h for x in D["splits"] for h in s.holders(x))] if lk == key and ik in D["orders"]]
            base(at)
            at.sort(key=lambda ik: D["orders"][ik][0] != m["num"])
            num, void = D["orders"][at[0]]
            s.need(newest_link=D["links"][at[0]] == key, number_in_an_erasure=m["num"] == num)
            return s.count(at[0], void if s.keeps("a report counts for its void") else s.void_at())
        base(kind == "stored" and s.net.valid(key, sig, kind, key, s.vk, m) and D["hand"] and D["splits"])
        x, h = D["splits"][-1], D["hand"]
        at = [i for i, (_, lk) in enumerate(s.holders(x)) if lk == key]
        base(at)
        s.need(latest_handing=m["num"] == h["num"], no_report_after_a_void=m["num"] > s.void_at(), receipt=m["receipt"] == h["receipts"][at[0]], list_for_the_owner=list(m["list"]) == [ik for ik, _ in s.holders(x)])
        s.before = None
        h["reports"][at[0]] = m["sid"]
        return True

    @step()
    @act("no erasure on an old record")
    def finish(s):
        D, h = s.disk, s.disk["hand"]
        base(D["key"] is not None and h)
        if not s.tested:
            s.need(not_void_at_the_end=h["num"] > s.void_at(), three_receipts=len(h["reports"]) == 3, one_sid_for_the_owner=len(set(h["reports"].values())) == 1)
            if not s.keeps("one act"):
                s.tested = True
                return False
        return s.erase()

    @step("num", "known")
    def retire(s, num, known):
        """A word, on shares of this handing that are known to be cleared, each with its sid and list. The operator knows when it last gave a void or a mend, and which list it gave last."""
        base(s.disk["lsk"] and known)
        s.need(retire_after_the_last_void=num > s.told, all_three_at_a_retirement=len(known) == 3, one_sid_at_a_retirement=len({sid for sid, _ in known}) == 1,
               list_at_a_retirement=all(list(t) == [ik for ik, _ in s.given[-1]] for _, t in known))
        return s.erase()

    def erase(s):
        D = s.disk
        D.update(key=None, hand=None)
        for rule, do in (("bytes go", lambda: ([x.update(bytes=None) for x in D["splits"]], D.pop("junk", None))), ("seeds go", lambda: [x.update(seed=None) for x in D["splits"]]), ("link key goes", lambda: D.update(lsk=None)), ("copies go", s.copies.clear)):
            if s.keeps(rule):
                do()
        return True

    def mark(s, word=False):
        s.need(copy_passes_at_a_void=s.whole)
        D = s.disk
        word and s.keeps("a word raises the counter") and s.number()
        s.voided = v = s.counter if s.keeps("void names the counter") else (D["hand"] or {}).get("num", 0)
        D["splits"] = [x for x in D["splits"] if x["dead"] or D["hand"] and D["hand"]["num"] > x["born"]]      # nothing of the others has left
        s.ended, s.told = list(D["splits"]), s.counter
        gone = dict(seed=None, bytes=None) if s.keeps("bytes go at a void") else {}
        s.write("void stored first", lambda: (D.update(void=v, end=s.counter, list=None if s.keeps("the list goes at a void") else D["list"]), [x.update(dead=True, **gone) for x in D["splits"]]))

    @step()
    @act("no word on an old record")
    def void(s):
        s.mark(True)
        return True

    @step("ik")
    @act("no word on an old record")
    def destroyed(s, ik):
        base(s.void_at() >= 0)
        s.number()
        return s.count(ik, s.void_at()) if s.keeps("destroyed counts once") else s.disk["ruins"].add(ik)

    def targets(s):
        """Holders that still owe a report."""
        D = s.disk
        return {ik for x in D["splits"] if s.dead(x) for ik, _ in s.holders(x) if not s.off(x, ik)} | {ik for ik, _ in D["list"] or () if not s.wiped(ik)}

    @step("ik")
    @act(settle=False)
    def order(s, ik):
        base(ik in s.disk["links"])
        s.need(orders_follow_a_void=ik in s.targets(), copy_passes_at_an_order=s.whole)
        void = s.void_at() if ik in s.targets() else s.counter
        s.disk["orders"][ik] = s.number(), void
        return s.signed(ik, s.tr, void, s.counter)

    def signed(s, to, tr, void, num, link=None):
        link = (link or s.disk["links"].get(to)) if s.on("ends of an order") else None
        return dict(by=s.vk, to=to, tr=tr, void=void, num=num, sig=s.net.sign(s.disk["lsk"], "order", s.vk, link, to, tr, void, num))

    @step("table", "earlier", "newest?", "cut?")
    def mend(s, table, earlier, newest=(), cut=False):
        """A word gives the list, each list that the operator has ever given, and the newest key of each link."""
        base(s.old and s.disk["lsk"] and len(dict(table)) == 3)
        s.need(links_differ=s.apart(*earlier, newest, table))
        D = s.disk
        if cut:      # a power cut inside this step
            return None if s.keeps("one write at a mend") else (s.mark(True), s.close()) and None
        was = D["list"]
        s.mark(True)
        D.update(hand=None, **(dict(orders={}, clear={}) if s.keeps("a mend drops reports") else {}))
        if s.keeps("earlier lists again"):
            D.update(junk=[x["bytes"] for x in D["splits"]], links={}, splits=[dict(seed=None, bytes=None, table=t, at=[0, 1, 2], dead=True, erased=set(), born=0) for t in earlier])
            [s.listed(t) for t in (earlier if s.keeps("newest key at a mend") else earlier[::-1])]
        s.listed(table if s.keeps("list again") else was, newest if s.keeps("newest key at a mend") else ())
        s.old = s.note = False
        s.close()
        return True
