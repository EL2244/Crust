"""Parties for four_handover_inputs.py: holders, a dealer and a taker of a key, with the tests of Tables D and E of proofs/stateless-four.md.

The key is one value, held as a linear form, and a dealing splits it into four pieces. Signing is ideal: three parties that answer on matching keys give a signature. KEM, signatures and hashes are ideal too.
Bytes are sealed under a fresh key of the holder. A report names a fresh key of the dealer, and a word to erase one of the holder. Each such key serves one message, and ends at a restart, at a void (the dealer's) or at the first word on a name (the holder's). Reports and words are signed and travel in the clear.
A test of the crate, of a trusted row or of the rule on links that Table 4 does not name raises Refused("base") and has no row. A write whose rule is dropped waits for the next step, so a restart in between loses it.
"""
import copy
from itertools import combinations

from _second_seeds_parties import World, base, total
from _inputs_kit import *

CAP = 4
ENDS = {}      # digests that were formed before, for speed


def closed(x):
    y = {k: v for k, v in x.items() if k != "end"}
    if (at := repr(y)) not in ENDS:
        len(ENDS) < 20000 or ENDS.clear()
        ENDS[at] = H("stored", y)
    return dict(x, end=ENDS[at])


twin = lambda D: dict(D, rec=dict(D["rec"]), parts={k: dict(p) for k, p in D["parts"].items()})      # a copy of the dealer's store
decodes = lambda x: x == closed(x)      # Algorithm 1
digest = lambda dealer, key, x: H("report", dealer, key, x)
CLEAN = closed(dict(old=False, parts=set()))      # the field of the note at the start of a job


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
    """files, bars, serves and links last. serves gives its key of a link for each dealer. tear makes the next write of keys faulty. unsure says that its host cannot vouch for an erasure."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.files, s.bars, s.had, s.serves, s.links, s.copies, s.tear, s.unsure = {}, set(), set(), {}, {}, [], False, False
        s.restart()

    def relink(s, dealer):
        lsk, lvk = s.pair("sig")
        s.links[lvk] = lsk
        s.serves.setdefault(dealer, []).append(lvk)
        return lvk

    key = property(lambda s: next(iter(s.links)))      # its key in the first job that it serves

    def restart(s):
        s.waiting, s.hands, s.lists = (), {}, {}
        if not (s.on("no own erasure") or s.corrupt):      # it cannot tell whether its report has left
            s.files = {}
        s.signers = {at: copy.deepcopy(x) for at, x in s.files.items() if decodes(x)}

    def read(s):
        s.net.show([s.files, s.links, s.hands, s.signers, s.copies])
        s.corrupt = True

    def backup(s): s.copies += [(at, copy.deepcopy(x)) for at, x in s.files.items()]
    def say(s, kind, key, to, kd, back, body=None): return back and dict(kind=kind, key=key, kd=kd, body=body, back=back, sig=s.net.sign(s.links[key], kind, key, to, kd, body, back))
    def opened(s, by, key, back): return back[0] if back and s.net.valid(by, back[1], "open", by, key, back[0]) else None      # with no fresh key of the dealer no report leaves
    def barred(s, who, kd): return (who if s.on("bar for dealer") else None, kd) in s.bars
    def erased(s, key, by, kd, back): return None if s.unsure else s.say("erased", key, by if s.on("dealer in erasure report") else None, kd if s.on("name in erasure report") else None, back)

    @step("dealer")
    def serve(s, dealer):
        if dealer not in s.serves:
            s.relink(dealer) if s.on("key for each job") or not s.links else s.serves.update({dealer: [s.key]})

    @step("dealer", "key")
    def hello(s, dealer, key):
        s.settle()
        base(key in s.serves.get(dealer, ()))
        dk, e = s.pair("kem")
        s.hands[e] = dict(dk=dk, dealer=dealer, key=key)
        return dict(e=e, key=key, sig=s.net.sign(s.links[key], "hello", dealer, key, e))

    @step()
    def timeout(s): s.hands = {}

    @step("e", "by", "named", "kd", "ct", "box", "sig", "back?")
    def take(s, e, by, named, kd, ct, box, sig, back=None):
        s.settle()
        base(s.hands.get(e, {}).get("dealer") == by and s.net.valid(by, sig, "bytes", e, named, kd, ct, box, s.hands[e]["key"] if s.on("holder in bytes") else None))
        hand = s.hands.pop(e)
        x, key, who = s.net.unseal(s.net.decaps(hand["dk"], ct), box), hand["key"], by if s.on("dealer from link") else named
        back = s.opened(by, key, back)
        if s.barred(who, kd) and s.on("bar"):
            return s.erased(key, who, kd, back)
        held = (who, kd) in s.files
        if held and s.on("once"):
            return s.report(key, who, kd, x, back) if s.on("report at repeat") else None
        if not (decodes(x) and x["kd"] == kd):
            return s.say("refuse", key, who, kd, back)
        y, s.tear = dict(x, cookie=bytes(32)) if s.tear else x, False
        s.write("store before report", lambda: (s.files.update({(who, kd): y}), s.signers.update({(who, kd): copy.deepcopy(x)})))
        return s.report(key, who, kd, x, back)

    def report(s, key, who, kd, got, back):
        x = s.files.get((who, kd), got) if s.on("report from store") else got
        base(decodes(x))
        return s.say("report", key, who, kd, back, digest(who, key, x))

    @step("at", "msg")
    def approve(s, at, msg):
        s.settle()
        base(at in s.signers)
        s.lists.setdefault(at if s.on("approval by filing") else at[1], set()).add(msg)
        s.net.approved.setdefault((at, msg), set()).add(s.name)

    @step("at", "msg", "run")
    def answer(s, at, msg, run):
        at = at if s.on("answer by filing") or s.corrupt else [a for a in s.signers if a[1] == at[1]][-1]
        base(at in s.signers and (s.corrupt or msg in s.lists.get(at if s.on("approval by filing") else at[1], ())))
        s.net.joined.setdefault(run, []).append(s.signers[at])

    @step("e", "by", "key", "kd", "sig", "back?")
    def erase(s, e, by, key, kd, sig, back=None):
        s.settle()
        base(s.hands.get(e, {}).get("dealer") == by and s.hands[e]["key"] == key)
        base(any(s.net.valid(by, sig, "erase", by, k, kd if s.on("name in word") else None, e) for k in ([key] if s.on("holder in word") else s.net.sks)))
        s.hands.pop(e)
        gone = [at for at in s.files if at[1] == kd and (at[0] == by or not s.on("word from filer"))] if not s.corrupt else []
        again = (by, kd) in s.had
        if s.on("signer goes"):
            [s.signers.pop(at, None) for at in gone]
        if s.on("copies of keys go"):
            s.copies = [c for c in s.copies if c[0] not in gone]
        if s.on("handings go") and not s.corrupt and not (s.barred(by, kd) and s.on("first word only")):
            s.hands = {e: h for e, h in s.hands.items() if h["dealer"] != by}
        [s.lists.pop(at, None) for at in gone]
        s.write("erasure before report", lambda: ([s.files.pop(at) for at in gone], s.had.update(gone), s.bars.add((by if s.on("bar for dealer") else None, kd))))
        if not (gone or s.corrupt or s.on("erasure report at repeat" if again else "report if none filed")):
            return None
        return s.erased(key, by, kd, s.opened(by, key, back))


class Taker(Stored):
    def __init__(s, net, dealer, hosts):
        super().__init__(net, "taker")
        s.dealer, s.names, s.got = dealer, [(h.name, h.serves[dealer][0] if s.keeps("keys in list") else None) for h in hosts], None

    @step("by", "pk", "names", "kd", "sig")
    def take(s, by, pk, names, kd, sig):
        s.need(dealer_signed=s.net.valid(s.dealer, sig, "public", pk, names if s.keeps("list signed") else None, kd), list_compared=names == s.names)
        s.got = pk, kd


class Dealer(Stored):
    """disk holds all that lasts: the record (rec), the parts for a retry, the mark, the note, the kind of job, the stock key and the key of the links."""

    def __init__(s, net, name, kind, corrupt=False, beside=None):
        super().__init__(net, name, corrupt)
        lsk, s.vk = s.pair("sig") if beside is None or beside.keeps("own link key") else (beside.disk["lsk"], beside.vk)
        net.tell(*([lsk] if corrupt else []))
        s.kind, s.keys, s.copies, s.started, s.seed, s.before, s.cut, s.slip = kind, {}, [], 0, None, None, False, 0
        s.lifting, s.reach, s.ended = False, None, 0      # ended counts the stops that have ended, as the caller sees them
        s.deaf = False      # the store loses writes of the note unseen, which the tables rule out
        key = s.draw() if kind == "import" else None
        s.pk = key and H("pk", key)
        s.disk = dict(key=key, lsk=lsk, parts={}, note=CLEAN, kind=closed(dict(kind=kind)), mark=None, rec=closed(dict(kind=kind, book={}, list=None, count=0, deals={}, out=set(), shown=False, stop=False)))
        s.restart()

    def draw(s, seed=None):
        """A drawn key follows from its seed, and shows with it."""
        if seed not in s.keys:
            s.keys[seed] = s.net.secret(1)[0]
            seed and s.net.tell(s.net.seal(seed, s.keys[seed]))
        s.keys[H("pk", s.keys[seed])] = s.keys[seed]
        return s.keys[seed]

    def restart(s):
        s.waiting, s.void, s.tested, s.stopped, s.ears = (), set(), False, False, {}      # ears holds its fresh keys for reports
        if not s.keeps("count stored"):
            s.put(count=0)
        m = s.marked()
        if m and s.keeps("erasure at start"):
            s.finish()
        if not s.sound() and s.keeps("each old start"):      # the note stays, so each later start is one on an old record
            s.old()
        if s.given_up() and (kd := s.live()) and (m or len(s.disk["rec"]["deals"][kd]["stored"]) == 4) and s.keeps("start ends the word"):
            s.wipe(kd, s.kind == "drawn" or m), s.unmark()

    def read(s): s.net.show([s.disk, s.copies]); s.corrupt = True
    def backup(s): s.copies.append(twin(s.disk)); return s.copies[-1]
    def whole(s): return s.disk["key"] is not None and H("pk", s.disk["key"]) == s.pk      # steps 1 to 4 of Algorithm 2
    def put(s, **new): s.disk["rec"] = closed(dict(s.disk["rec"], **new))
    def note(s, kd, **new): s.put(deals={**s.disk["rec"]["deals"], kd: dict(s.disk["rec"]["deals"][kd], **new)})
    def gone(s, kd): return kd in s.void or s.disk["rec"]["deals"][kd]["void"]
    def live(s): return next((k for k in reversed(s.disk["rec"]["deals"]) if not s.gone(k)), None)
    def halted(s): return (s.disk["rec"]["stop"] or s.stopped) and not s.lifting

    def record(s, old=False):
        """The record, under its digest and the note. old says that the step tests the note itself."""
        s.settle()
        base((s.sound() or old or not s.keeps("old import rests" if s.sort() == "import" else "old draw goes")) and s.disk["lsk"] and not s.halted())
        return s.disk["rec"]

    def sound(s):
        torn = not decodes(s.disk["rec"]) and s.keeps("record digest")
        if torn:
            s.old(s.keeps("note at torn record"))
        return not (s.noted() or torn)

    def noted(s):
        if not decodes(s.disk["note"]):
            s.old(s.keeps("note at torn note"))
        return s.disk["note"] != CLEAN if s.keeps("torn note counts") else s.disk["note"]["old"]

    def sort(s):
        """The kind of job, as rows under the note read it."""
        k = s.disk["kind" if s.keeps("kind apart") else "rec"]
        return k["kind"] if decodes(k) or not s.keeps("kind digest") else "import"

    def given_up(s): return s.disk["rec"]["shown"] and (decodes(s.disk["rec"]) or not s.keeps("record digest"))      # also under the note

    def marked(s):
        """The stored public string, if it passes its own signature."""
        m = s.disk["mark"]
        return m if m and (s.net.valid(s.vk, m["sig"], "public", m["pk"], m["names"] if s.on("list signed") else None, m["kd"]) or not s.keeps("mark signed")) else None

    def old(s, write=True):
        """The last row of Table E. Without the write of the note a draw with no mark still goes, if its kind passes its digest."""
        if write and not s.deaf:
            s.disk["note"] = closed(dict(old=True, parts=s.disk["note"]["parts"] if s.disk["note"]["old"] else set(s.disk["parts"])))      # with the dealings whose bytes are old
        if s.sort() == "drawn" and not s.marked() and s.keeps("old draw goes"):
            s.disk.update(key=None, lsk=None, parts={}), s.copies.clear()

    def part(s):
        """The live dealing with its part, under its digest."""
        R, kd = s.record(), s.live()
        base(kd and kd in s.disk["parts"])
        if not decodes(s.disk["parts"][kd]) and s.keeps("retry digest"):
            s.drop(kd)
            base(False)
        return kd, R["deals"][kd], s.disk["parts"][kd]

    def drop(s, kd, shown=False):
        s.need(no_void_after_mark=not s.marked(), no_void_on_four=len(s.disk["rec"]["deals"][kd]["stored"]) < 4)
        if s.kind == "import" and not s.whole() and s.keeps("key passes at void"):
            s.stopped = True
            s.put(stop=s.keeps("stop stored"), shown=s.disk["rec"]["shown"] or shown and s.keeps("given up at a stop"))
            raise Refused("key passes at void")
        s.void.add(kd)

        def act():
            s.note(kd, void=True), s.put(shown=s.disk["rec"]["shown"] or shown and s.kind == "import")
            s.ears = {}
            if s.keeps("part goes at void"):
                s.disk["parts"].pop(kd, None)
            if s.kind == "drawn" and s.keeps("new key"):
                s.disk["key"] = None
        s.write("void before words", act)

    @step("names", "keys")
    def give(s, names, keys):
        """A word: the list of holders in order, with a key of a link for each."""
        R = s.record()
        base(len(set(names)) == 4)
        who = keys if s.keeps("holders by key") else names
        s.need(distinct=len(set(keys)) == 4, out_stays_out=not R["out"] & set(who))
        s.put(list=names, links=keys, who=who, book=R["book"] | dict(zip(keys, who)))
        if (kd := s.live()) in s.disk["parts"] and not s.keeps("map stays"):
            p = s.disk["parts"][kd]
            s.disk["parts"][kd] = closed(dict(p, map=keys, sums=[digest(s.vk, k, x) for k, x in zip(keys, p["bytes"])]))
        return True

    def ready(s, R):
        deals = [x for x in R["deals"].values() if x["void"]]
        for x in deals if s.keeps("each void name") else deals[-1:]:
            left, same = set(x["who"]) - x["erased"], set(x["who"]) == set(R["who"])
            if len(left) > 1 or left and not same and left <= set(R["who"]) and s.keeps("all that stay"):
                return False
            if left and (same and not s.keeps("three of the same") or not same and not s.keeps("not from leaver")):
                return False
        return True

    @step()
    def start(s):
        R, D = s.record(), s.disk
        base(R["list"] and not s.live() and not s.marked() and R["count"] < CAP)
        if s.kind == "import":
            s.need(given_up=not R["shown"], wait=lambda: s.ready(R))
            base(s.whole())
        seed = s.seed or s.fresh()
        key = D["key"] if D["key"] is not None else s.draw(seed)
        pk = H("pk", key)
        pieces = [s.net.one(seed, "piece", pk, j) for j in range(3)]
        pieces.append(key - total(pieces))
        drawn = lambda *at: s.net.F(seed, pk, *at)
        kd = H("kd", pk, seed)
        s.need(new_name=kd not in R["deals"])
        make = lambda i: closed(dict(i=i, kd=kd, pk=pk, pieces={j: pieces[j] for j in range(4) if j != i}, cookie=drawn("cookie", i), pairs={l: drawn("pair", min(i, l), max(i, l)) for l in range(4) if l != i}))
        xs = [make(i) for i in range(4)]
        s.before = copy.deepcopy(D) if not s.keeps("dealing before bytes") else None
        s.pk, s.started, D["key"] = pk, s.started + 1, key
        s.void.discard(kd)
        D["parts"][kd] = closed(dict(map=R["links"], seed=seed, bytes=xs, sums=[digest(s.vk, k, x) for k, x in zip(R["links"], xs)]))
        s.put(count=R["count"] + 1, deals={**R["deals"], kd: dict(names=[(v, k if s.on("keys in list") else None) for v, k in zip(R["list"], R["links"])], links=R["links"], who=R["who"], pk=pk, void=False, stored=set(), erased=set())})
        return kd

    def crash(s):
        """Without its rule the dealing is written only at the first report."""
        s.disk, s.before = s.before or s.disk, None
        s.restart()

    @step("number", "e", "key", "sig")
    def send(s, number, e, key, sig):
        kd, x, p = s.part()
        base(number in range(4) and s.net.valid(key, sig, "hello", s.vk, key, e) and not (s.noted() and kd in s.disk["note"]["parts"]))
        s.need(link_of_number=p["map"][number] == key, no_retry_after_report=number not in x["stored"])
        ct, ss = s.net.encaps(e, s.fresh())
        box, s.slip = s.net.seal(ss, p["bytes"][(number + s.slip) % 4]), 0      # slip: the machine seals the bytes of another number
        s.need(sealed_bytes=digest(s.vk, key, s.net.unseal(ss, box)) in [d for k, d in zip(p["map"], p["sums"]) if k == key])
        return dict(e=e, by=s.vk, named=s.vk, kd=kd, ct=ct, box=box, sig=s.net.sign(s.disk["lsk"], "bytes", e, s.vk, kd, ct, box, key if s.on("holder in bytes") else None))

    @step("key")
    def open(s, key):
        """A link for one report under this key."""
        s.record()
        back = s.fresh()
        s.ears[back] = key
        return back, s.net.sign(s.disk["lsk"], "open", s.vk, key, back)

    @step("kind", "key", "kd", "body", "back", "sig")
    def hear(s, kind, key, kd, body, back, sig):
        base(s.ears.get(back) == key)
        signed = s.net.valid(key, sig, kind, key, s.vk if kind != "erased" or s.keeps("dealer in erasure report") else None, kd, body, back)
        base(signed) if kind == "erased" else s.need(link_of_report=signed)
        s.ears.pop(back)
        R = s.record()
        if kind == "erased":
            base(key in R["book"])
            for k in [kd] if s.keeps("name in erasure report") else R["deals"]:
                if k in R["deals"] and s.gone(k) and R["book"][key] in R["deals"][k]["who"]:
                    s.note(k, erased=R["deals"][k]["erased"] | {R["book"][key]})
            return None
        s.need(no_report_under_the_note=not s.noted())
        if s.marked():      # no part may be left; only the next test reads the report
            base(key in R["book"] and kind == "refuse")
            return s.drop(kd)
        at, x, p = s.part()
        base(key in p["map"])
        s.need(report_names_live=kd == at)
        fits = [j for j, k in enumerate(p["map"]) if k == key and kind == "report" and (body == p["sums"][j] or not s.keeps("equal digest"))]
        if not fits:
            return s.drop(at) if s.keeps("false report voids") else None
        s.before = None
        s.note(at, stored=x["stored"] | set(fits))

    @step("kd", "shown", "key?")
    def word(s, kd, shown, key=None):
        """A word of the operator: drop this dealing. key names a link that is wrong or leaves. shown says that a holder got two strings, or a stranger one."""
        if not s.sound():
            m = s.marked()
            base(shown and s.keeps("word under the note" if m else "word with no mark"))
            if m and s.keeps("draw looked up") if s.sort() == "drawn" else m and not s.keeps("import not looked up"):
                base(kd == m["kd"] or key in [k for _, k in m["names"]])
            if s.cut:      # the process stops before it erases
                return None
            m and s.wipe(m["kd"])
            return s.unmark()
        R, at = s.disk["rec"], s.live()
        base(kd in R["deals"])
        hit = at and (at == kd or key in R["deals"][at]["links"] and s.keeps("drop names link") or not s.keeps("drop names dealing"))
        if shown and at and (s.marked() or len(R["deals"][at]["stored"]) == 4) and (hit or s.kind == "import") and s.keeps("no string once shown"):
            s.put(shown=True)
            if s.cut:      # the process stops after the first write
                return None
            s.wipe(at, s.kind == "drawn" or s.marked())      # with no mark an imported key stays
            return s.unmark()
        if shown and s.halted() and s.keeps("word at a stop"):
            return s.put(shown=True)
        s.record()
        if key in R["links"] and s.keeps("list goes at drop"):
            s.put(list=None)
        if hit:
            return s.drop(at, shown)
        if shown and s.kind == "import" and s.keeps("given up on a void"):
            s.put(shown=True)

    @step("words?")
    def lift(s, words=()):
        """A word: the stop ends. The words to drop that it carries are taken first. It gives the one that meets a new failure. The process stops after reach words."""
        base(s.sound())
        last = s.keeps("stop ends last")
        last or s.resume()
        for w in words[:s.reach]:
            s.lifting, s.stopped = True, False
            s.word(**w)
            s.lifting = False
            if s.stopped:
                return [w]
        if last and s.reach is None:
            s.resume()

    def resume(s):
        s.put(stop=False)
        s.stopped, s.ended = False, s.ended + 1

    @step("kd", "opens")
    def words(s, kd, opens):
        """Words to erase, one for each opening of a holder."""
        if not s.corrupt:
            R = s.record() if not s.waiting else s.disk["rec"]
            base(kd in R["deals"])
            s.need(void_only=lambda: s.gone(kd), key_passes_at_word=lambda: s.kind == "drawn" or s.whole())
        base(s.disk["lsk"])
        keys = s.disk["rec"]["book"] if s.corrupt else [k for k, who in R["book"].items() if who in R["deals"][kd]["who"]]
        opens = [(o["key"], o["e"]) for o in opens if o["key"] in keys and s.net.valid(o["key"], o["sig"], "hello", s.vk, o["key"], o["e"])]
        return [dict(e=e, by=s.vk, key=k, kd=kd, sig=s.net.sign(s.disk["lsk"], "erase", s.vk, k, kd if s.on("name in word") else None, e)) for k, e in opens]

    def public(s, kd, names):
        pk = s.disk["rec"]["deals"][kd]["pk"]
        return dict(by=s.vk, pk=pk, names=names, kd=kd, sig=s.net.sign(s.disk["lsk"], "public", pk, names if s.on("list signed") else None, kd))

    @step()
    def mark(s):
        R = s.record(True)
        s.need(no_new_mark_on_old=s.sound())
        base(R["deals"] and not s.marked())
        kd = list(R["deals"])[-1]
        if not s.tested:
            s.need(no_mark_once_given_up=not R["shown"])
            s.need(live_at_mark=not s.gone(kd), four_reports=len(R["deals"][kd]["stored"]) == 4)
            base(len(R["deals"][kd]["stored"]) >= 3)
            if not s.keeps("one act"):
                s.tested = True
                return False
        s.disk["mark"] = s.public(kd, R["deals"][kd]["names"])
        return True

    @step()
    def finish(s):
        base(s.marked() and (s.keeps("mark under the note") or s.sound()))
        s.wipe(s.disk["mark"]["kd"])

    def unmark(s):
        """The stored string goes with its copies, also if it fails its signature."""
        if s.keeps("string goes"):
            [D.update(mark=None) for D in (s.disk, *s.copies)]

    def wipe(s, kd, key=True):
        D = s.disk
        strip = lambda f: D.update(parts={k: {a: v for a, v in p.items() if a != f or k != kd} for k, p in D["parts"].items()})
        for rule, act in (("key goes", lambda: (key or not s.keeps("import stays")) and D.update(key=None)), ("seed goes", lambda: strip("seed")), ("bytes go", lambda: strip("bytes")), ("digests go", lambda: strip("sums")),
                          ("link key goes", lambda: D.update(lsk=None)), ("copies go", lambda: [C.update(key=None, lsk=None, parts={}) for C in s.copies])):      # copies keep record and string
            if s.keeps(rule):
                act()
        D["done"] = True

    @step()
    def publish(s):
        D, m = s.disk, s.marked()
        base(s.sound() or m and s.keeps("mark under the note"))
        s.need(no_string_once_given_up=not s.given_up())
        if not m:
            s.need(mark_before_string=False)
            kd, x, _ = s.part()
            return s.public(kd, x["names"])
        if not D.get("done") and s.keeps("erasure before string"):
            s.finish()
        return m

    def load(s, old):
        """The disk is lost, and a copy takes its place."""
        s.disk, s.before = twin(old), None
        s.old()
        s.restart()

    @step("key")
    def count_out(s, key):
        s.need(no_count_on_old=s.sound())
        name = s.disk["rec"]["book"][key]
        s.need(report_of_leaver=all(x["void"] and name in x["erased"] for x in s.disk["rec"]["deals"].values() if name in x["who"]), off_the_list=not s.disk["rec"]["list"] or name not in s.disk["rec"]["who"])
        s.put(out=s.disk["rec"]["out"] | {name})
        return True
