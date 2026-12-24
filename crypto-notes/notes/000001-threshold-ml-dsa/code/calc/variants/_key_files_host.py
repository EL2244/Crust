"""Parts for key_files_toy.py: a disk, a host with its tests, the dealer, operators and outsiders, and an ideal design.

The design is ideal. A resharing tests only that the dealt points fit one polynomial, so cheaters can deal a false sharing, which then signs nothing.
A session shows what a weak design would show: the difference to the true point at a place whose key the sharing lists, the share beside false public data, and the share among too few places in design B.
Design A signs reports under a first byte of its own. Design B signs them under a reserved context, carries the number in the description and needs max(T, 2f + 1) places. Design G is A with a dealer's word for the echoes.
A report also holds the name of the sharing that its own came from.
"""
from _inputs_kit import *

TOP, WINDOW, DAY = 2 ** 64 - 1, 2 ** 32, 1440
LIVE, HELD = ("open", "stored", "marked"), ("stored", "marked")


def plus(d): return max(d["T"], 2 * d["f"] + 1) if d["design"] == "B" else d["T"]
def bound(d): return d["f"] if d["design"] == "B" else d["T"] - 1
def ev(poly, j): return sum((c * j ** k for k, c in enumerate(poly)), Lin(0))
def signed(design, hash, number, name, pk, old=None): return ("0", "reserved", H(hash, name, pk, old)) if design == "B" else ("255", H(hash, number, name, pk, old))


def index(d, sec, other): return next((j for j, p in enumerate(d["parties"], 1) if p[0] == sec["ek"]), other)


def weight(j, crowd):
    x = 1
    for k in set(crowd) - {j}:
        x = x * k * pow(k - j, -1, PRIME) % PRIME
    return x


class Crash(Exception):
    """A cut or failed write."""


class World(Net):
    """The ideal design, the clock, the operators of each named committee (ops, line) and notes for the checks."""

    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.gsk, w.val, w.data, w.sharing, w.made, w.dealt, w.rel, w.old = {}, {}, {}, {}, {}, {}, {}, {}
        w.sent, w.places, w.coms, w.faulty, w.ops, w.line, w.idle, w.swept, w.now = {}, [], [], set(), {}, {}, set(), {}, 30_000_000

    def key(w, own=False):
        sk, pk = w.pair("sig")
        w.gsk[pk], w.val[pk], w.data[pk] = sk, Lin(7) if own else w.secret(1)[0], pk + w.rng.bytes(8)
        return pk

    def has(w, ek): return w.sks.get(ek) in w.close()
    def poly(w, const, T): return [const] + list(w.stream(w.rng.bytes(32), max(T - 1, 0), "poly"))

    def seal(w, poly, d, pk, honest=True):
        """The points of a polynomial, each under the first key of its party."""
        out = {}
        for k, (ek, _) in enumerate(d["parties"], 1):
            ct, ss = w.encaps(ek, w.rng.bytes(32))
            out[k] = (ct, ev(poly, k) + w.stream(ss, 1, "pad")[0])
            if honest:
                w.sent.setdefault(ek, set()).add((pk, (d["number"], H(d))))
        return out

    def open(w, dk, ct, masked): return masked - w.stream(w.decaps(dk, ct), 1, "pad")[0]

    def generate(w, move, d, joins):
        """T places make a key, and each listed party is sent a point."""
        if sum(w.valid(vk, joins.get(j), "join", move, j) for j, (_, vk) in enumerate(d["parties"], 1)) >= max(d["T"], 1):
            pk, name = w.key(), w.rng.bytes(32)
            w.sharing[name], w.made[name] = dict(poly=w.poly(w.val[pk], d["T"]), desc=d), (move, pk)
            return w.show(dict(name=name, pk=pk, data=w.data[pk], to=w.seal(w.sharing[name]["poly"], d, pk)))

    def use(w, name, j, ek, point, data, pk, crowd):
        """What a session on this point shows, at a place with the key ek."""
        s = w.sharing.get(name)
        if s:
            d = s["desc"]
            if index(d, dict(ek=ek), None) == j:
                w.show(point - ev(s["poly"], j))
            if data != w.data.get(pk) or d["design"] == "B" and len(set(crowd)) < plus(d) and any(w.has(d["parties"][k - 1][0]) for k in crowd):
                w.show(point)

    def release(w, name, j, point, m):
        if name in w.sharing and point == ev(w.sharing[name]["poly"], j):
            w.rel.setdefault((name, m), set()).add(j)

    def combine(w, pk, name, m):
        """A signature, from the releases on a true sharing and the places whose keys the adversary holds."""
        s = w.sharing.get(name)
        if s and s["poly"][0] == w.val[pk]:
            who = w.rel.get((name, m), set()) | {k for k, (ek, _) in enumerate(s["desc"]["parties"], 1) if w.has(ek)}
            return w.sign(w.gsk[pk], m) if len(who) >= plus(s["desc"]) else None


class Disk:
    """Durable values, values that read as written until the power fails, and faults that a play sets for the next read or write, or for good (dead, full)."""

    def __init__(s): s.d, s.soft, s.bad, s.other, s.fail, s.cut, s.dead, s.full = {}, {}, {}, {}, set(), set(), set(), set()

    def read(s, a):
        if a in s.dead:
            return None
        if a in s.bad:
            return s.bad.pop(a)
        a = s.other.pop(a, a)
        return wire(s.soft.get(a, s.d.get(a)))

    def write(s, a, v):
        if a in s.cut | s.fail | s.full:
            if a in s.fail:
                s.soft[a] = wire(v)
            s.cut.discard(a), s.fail.discard(a)
            raise Crash
        s.soft.pop(a, None)
        s.d[a] = wire(v)

    def wipe(s, i):
        if ("wipe", i) in s.fail:
            s.fail.discard(("wipe", i))
            return False
        for store in (s.d, s.soft):
            for a in [a for a in store if a[0] in ("secrets", "share", "added") and a[1] == i]:
                del store[a]
        return True


def act(*fields, public=True):
    """A step of a host. The network sees what a public step sends, and a crash clears the memory."""
    def mark(f):
        inner = step(*fields)(f)

        @functools.wraps(f)
        def run(s, **msg):
            if not s.up and f.__name__ not in ("told", "op_install", "op_tell"):
                return None
            try:
                out = inner(s, **msg)
            except Crash:
                return s.clear()
            return s.net.show(out) if public else out
        return run
    return mark


class Host(Party):
    def __init__(s, w, name, size=4):
        super().__init__(w, name)
        s.disk, s.chan, s.gone = Disk(), s.fresh(), False
        s.clear()
        s.op = Operator(w, name, s)
        s.op.do("install", size=size)

    def clear(s):
        s.up, s.limited, s.life, s.count = False, False, s.fresh(), 0
        s.heads, s.files, s.approvals, s.msgs, s.sess, s.closing, s.failed, s.service = {}, {}, [], set(), {}, [], set(), False

    # what a host reads from its disk (Table 2)
    def check(s, a, v): return H(a, v) if s.keeps("head place" if a[0] == "head" else "part place") else H(a[0], v)
    def put(s, a, v): s.disk.write(a, (v, s.check(a, v)))

    def get(s, a, rule):
        got = s.disk.read(a)
        if not got:
            raise Refused(rule)
        s.need(**{rule.replace(" ", "_"): got[1] == s.check(a, got[0])})
        return got[0]

    def head(s, i, **new):
        h = s.heads.get(i)
        if new:
            h = dict(h or dict(key=None, number=0, note=None, hash=None, tag=None), **new)
            s.put(("head", i), h)
            s.heads[i] = h
        if not h:
            raise Refused("no head")
        return h

    def body(s, i, rule):
        sec, sh = s.get(("secrets", i), rule), s.get(("share", i), rule)
        s.need(**{rule.replace(" ", "_"): H(sh["desc"]) == s.heads[i]["hash"]})
        return dict(sec, **sh) | dict(j=index(sh["desc"], sec, sh["j"]))

    def same(s, a, b): return a == b if s.keeps("form") else a[0] == b[0]
    def held(s, key): return max((f[0] for k, f in s.files.items() if f and s.same(k, key)), default=None)
    def good(s, key): return s.files.get(key, True) is not None

    def order(s, f, rule):
        """The order of a file, read from bytes that its signature fixes."""
        if not {"design", "pk", "hash", "number", "name", "sig", "desc"} <= f.keys() <= {"design", "pk", "hash", "number", "name", "sig", "desc", "under", "old"}:
            raise Refused("fields")
        under = f["pk"] if s.keeps("same key") else f.get("under", f["pk"])
        s.need(**{rule.replace(" ", "_"): s.net.valid(under, f["sig"], signed(f["design"], f["hash"], f["number"], f["name"], f["pk"], f.get("old")))})
        if f["design"] == "B" and s.keeps("signed order"):
            s.need(file_list=H(f["desc"]) == f["hash"])
            return f["desc"]["number"], f["hash"]
        return f["number"], f["hash"]

    def start(s):
        s.clear()
        try:
            s.limited = True      # until list and number have passed
            listed = s.disk.read(("list",))
            if listed is None and s.keeps("listing"):
                return
            try:
                flag, size = s.disk.read(("flag",)), s.get(("size",), "size check")
                s.put(("size",), size) if s.keeps("rewrite") else None
            except (Refused, Crash):
                return
            if s.keeps("rewrite"):
                try:
                    s.disk.write(("flag",), flag) if flag in ("in service", "retired") else None
                except Crash:
                    flag = None
            s.service = flag == "in service"
            for i in range(size):
                try:
                    s.heads[i] = h = s.get(("head", i), "head check")
                    if s.keeps("rewrite"):
                        s.put(("head", i), h)
                    if h["word"] == "wiped" and s.keeps("wipe again") and not s.disk.wipe(i):
                        raise Crash
                except (Refused, Crash):
                    s.heads[i] = None
                    s.failed.add(i)
            for a in [a for a in list(s.disk.d) if a[0] == "file" and listed]:
                try:
                    f = s.disk.read(a)
                    if not f:
                        raise Refused("no file")
                    o = s.order(f, "start valid")
                    s.need(file_place=(f["pk"], f["design"]) == a[1])
                    s.disk.write(("file", (f["pk"], f["design"])), f)
                    s.files[f["pk"], f["design"]] = (o, f)
                except (Refused, Crash):
                    s.files[a[1]] = None
                    s.failed.add(a[1])
            s.closing = [dict(i=i, tag=h["tag"], part=0) for i, h in s.heads.items() if h and h["word"] == "closed"]
            if s.keeps("repeat"):
                [s.sweep(k) for k in list(s.files)]
            [s.note(k) for k in list(s.files)]
            s.up = True
        except (Refused, Crash):
            s.clear()

    # steps 6 and 7
    def below(s, h, o):
        if h["hash"] is None:
            return h["number"] <= o[0] if s.keeps("no hash") else h["number"] < o[0]
        return (h["number"], h["hash"]) < o if s.keeps("tie") else h["number"] < o[0]

    def due(s, h, key):
        o = s.held(key)
        return bool(o and h and h["word"] in LIVE and (o[0] > 0 or not s.keeps("zero")) and (s.same(h["key"], key) or not s.keeps("this key")) and (s.below(h, o) or not s.keeps("below")))

    def sweep(s, key): [s.close(i) for i, h in list(s.heads.items()) if s.due(h, key)]

    def note(s, key):
        """For the judge: the highest order on which a take or a start has ended at this host."""
        s.net.swept[s, key] = max(s.net.swept.get((s, key), (-1, b"")), s.held(key) or (-1, b""))

    def close(s, i):
        s.closing.append(dict(i=i, tag=s.head(i, word="closed")["tag"], part=0))

    def take(s, f):
        key = (f.get("pk"), f.get("design"))
        s.need(file_good=s.good(key))
        o, old = s.order(f, "valid"), s.files.get(key)
        if not old or o > old[0] or not s.keeps("higher"):
            s.disk.write(("file", key), f)
            s.files[key] = (o, f)
        s.sweep(key), s.note(key)

    def part(s, r):
        """One part of step 7. It gives False when the run is over."""
        i, h = r["i"], s.heads.get(r["i"])
        if s.keeps("same record") and not (h and h["word"] == "closed" and h["tag"] == r["tag"]):
            r["part"] = 3
        elif r["part"] == 0:
            s.approvals, s.msgs = [a for a in s.approvals if a["at"] != i], {m for m in s.msgs if m[0] != i}
            s.sess = {k: v for k, v in s.sess.items() if k[0] != i}
        elif r["part"] == 1 and not s.disk.wipe(i):
            s.heads[i], r["part"] = None, 3
        elif r["part"] == 2:
            s.head(i, word="wiped")
        r["part"] += 1
        s.closing = [x for x in s.closing if x["part"] < 3]
        return r["part"] < 3

    def finish(s):
        try:
            while s.closing:
                s.part(s.closing[0])
        except Crash:
            s.clear()

    def serving(s, i):
        """The head of a place that takes an approval or begins."""
        h = s.head(i)
        if s.keeps("due") and s.due(h, h["key"]):
            s.close(i)
            raise Refused("due")
        s.need(closed=h["word"] in LIVE)
        return h

    # words of the operator (Table 1)
    @act("start", "count", "word", "args", "tag", public=False)
    def told(s, start, count, word, args, tag):
        s.need(channel=tag == H(s.chan, start, count, word, args), this_start=start == s.life, once=count > s.count)
        s.count = max(count, s.count)
        return getattr(s, "op_" + word)(**args)

    @act("size", public=False)
    def op_install(s, size):
        s.need(empty_disk=not s.disk.d)
        s.disk.d = {("list",): True, ("flag",): "in service"}
        s.put(("size",), size)
        [s.put(("head", i), dict(word="wiped", key=None, number=0, note=None, hash=None, tag=None)) for i in range(size)]
        s.start()
        return True

    @act("purpose", "key", "number", "note", "file", "at?")
    def op_birth(s, purpose, key, number, note, file, at=None):
        s.need(in_service=s.service)
        if purpose not in ("generate", "deal", "move") or not 0 <= number <= TOP or (purpose == "generate") != (key[0] is None) or (purpose == "deal") != (note is not None):
            raise Refused("fields")
        if purpose == "move":
            if file:
                s.take(file)
            s.need(file_good=s.good(key), birth_file=s.held(key) is not None, above_file=lambda: number > (s.held(key) or (-1,))[0])
        else:
            number = 0 if s.keeps("number zero") else number
        if purpose == "deal":
            s.need(file_good=s.good(key), no_file=s.held(key) is None)
        free = [i for i, h in s.heads.items() if (h["word"] == "wiped" if h else not s.keeps("not failing"))]
        i = at if at is not None and not s.keeps("wiped head") else min(free, default=None)
        if i is None:
            raise Refused("full")
        (dk, ek), (sk, vk) = s.net.pair("kem"), s.net.pair("sig")
        s.put(("secrets", i), dict(dk=dk, sk=sk, ek=ek, vk=vk))
        s.head(i, word="open", key=key, number=number, note=note, hash=None, tag=H(ek, vk))
        s.net.places.append((s, i, ek))
        return i, ek, vk

    def plus(s, d): return plus(d) if s.keeps("plus") else d.get("plus", plus(d))

    @act("at", "tag", "role", "key", "desc", "source", "name", "data", "file", "j?")
    def op_approve(s, at, tag, role, key, desc, source, name, data, file, j=None):
        s.need(named_place=tag == s.head(at)["tag"])
        h = s.serving(at)
        if role == "give":
            s.need(give_held=h["word"] in HELD, give_match=key == h["key"] and H(source) == h["hash"])
        else:
            sec, keys = s.get(("secrets", at), "secrets check"), [k for p in desc["parties"] for k in p]
            s.need(open_to_take=h["word"] == "open", head_key=key == h["key"])
            if h["hash"] is None or not s.keeps("own hash"):
                s.need(own_keys=(sec["ek"], sec["vk"]) in desc["parties"], own_number=desc["number"] == h["number"], design=desc["design"] == h["key"][1], own_note=desc["note"] == h["note"],
                       keys_once=len(set(keys)) == len(keys), thresholds=1 <= desc["T"] <= s.plus(desc) <= len(desc["parties"]))
                s.head(at, hash=H(desc))
            s.need(own_hash=H(desc) == s.heads[at]["hash"])
            j = index(desc, sec, j)
        if file and not s.keeps("apart"):
            s.take(file)
        s.approvals.append(dict(at=at, role=role, key=key, desc=desc, source=source, name=name, data=data, j=j))
        return True

    @act("at", "tag", "key", "hash", "context", "message", "whole?")
    def op_message(s, at, tag, key, hash, context, message, whole=None):
        s.need(named_place=tag == s.head(at)["tag"])
        h = s.serving(at)
        s.need(message_held=h["word"] in HELD, message_match=(key, hash) == (h["key"], h["hash"]), domain=not (h["key"][1] == "B" and context == "reserved"))
        s.msgs.add((at, whole if whole and not s.keeps("domain") else ("0", context, message)))
        return True

    @act("at", "tag", "role", "target")
    def op_back(s, at, tag, role, target):
        s.need(named_place=tag == s.head(at)["tag"])
        left = [a for a in s.approvals if (a["at"], a["role"], H(a["desc"])) != (at, role, target)]
        if len(left) == len(s.approvals) and not s.keeps("spent too"):
            raise Refused("spent")
        s.approvals, s.sess = left, {k: v for k, v in s.sess.items() if v.get("by") != (at, role, target)}
        return True

    @act("at", "tag")
    def op_give_up(s, at, tag):
        s.need(named_place=tag == s.head(at)["tag"], give_open=s.head(at)["word"] == "open")
        return s.close(at) or True

    @act("at")
    def timer(s, at):
        s.need(give_open=s.head(at)["word"] == "open")
        return s.close(at) or True

    @act("file")
    def op_take(s, file): return s.take(file) or True

    @act()
    def op_retire(s):
        s.need(no_record=all(h and h["word"] == "wiped" for h in s.heads.values()))
        s.disk.write(("flag",), "retired")
        s.service = False
        return True

    @act("at")
    def op_close(s, at):
        s.need(head_fails=at in s.failed and s.heads.get(at) is None)
        return s.close(at) or True      # a failing head is None in memory, so the new head holds only the word

    @act("key", "hash")
    def op_end(s, key, hash):
        """It reaches a head that has both key and hash. An empty field matches nothing."""
        has = lambda h: h["key"] and h["key"][0] and h["key"] == key and (h["hash"] and h["hash"] == hash or not s.keeps("end hash"))
        return [s.close(i) for i, h in list(s.heads.items()) if h and h["word"] != "wiped" and has(h)] is not None

    @act("key")
    def op_remove(s, key):
        s.need(file_fails=key in s.failed and not s.good(key))
        s.disk.d.pop(("file", key), None), s.files.pop(key, None)
        return True

    @act("key", "hash")
    def op_drop(s, key, hash):
        s.need(data_heads=None not in s.heads.values(), data_free=all(h["word"] == "wiped" or h["key"] != key for h in s.heads.values() if h))
        s.disk.d.pop(("data", key, hash), None)
        return True

    @act(public=False)
    def op_tell(s):
        if not (s.up or s.limited):
            return None
        if not s.up and s.keeps("told state"):
            return dict(heads={}, files={})
        if not s.up:
            s.heads = {a[1]: v[0] for a, v in s.disk.d.items() if a[0] == "head"}
        return dict(heads=s.tell(), files={k: f and f[1] for k, f in s.files.items()})

    def tell(s):
        """Heads, and whether bodies read whole, with their names."""
        out = {}
        for i, h in s.heads.items():
            try:
                sec, sh = s.disk.read(("secrets", i)), s.disk.read(("share", i))
                whole = sec[1] == s.check(("secrets", i), sec[0]) and sh[1] == s.check(("share", i), sh[0]) and H(sh[0]["desc"]) == h["hash"]
                out[i] = dict(h, name=sh[0]["name"] if whole else None, whole=whole and h["word"] in HELD)
            except TypeError:
                out[i] = h and dict(h, name=None, whole=False)
        return wire(out)

    # requests of the coordinator (Table 1)
    @act("at", "rid", "kind", "target", "crowd", "desc?", "data?")
    def begin(s, at, rid, kind, target, crowd, desc=None, data=None):
        h = s.serving(at)
        if (at, rid) in s.sess:
            raise Refused("twice")
        if kind != "sign":
            role = "give" if kind == "give" else "take"
            a = next((a for a in s.approvals if a["role"] == role and H(a["desc"]) == target and (a["at"] == at or not s.keeps("own approval"))), None)
            s.need(approved=a is not None)
            a = a or dict(key=h["key"], desc=desc, source=None, name=None, data=None, j=None)
        if kind in ("give", "sign"):
            s.need(on_share=h["word"] in HELD)
            b = s.body(at, "whole begin")
            hd = data if data and not s.keeps("own data") else b["data"]
            x = dict(b, key=h["key"], kind=kind, crowd=crowd, public=s.disk.read(("data", h["key"], hd)))
            s.need(data_hash=H(x["public"]) == hd, crowd=rising(crowd) and b["j"] in crowd and s.plus(b["desc"]) <= len(crowd) and crowd[0] >= 1 and crowd[-1] <= len(b["desc"]["parties"]))
            if kind == "give":
                n = a["desc"]["number"] - h["number"]
                s.need(design=a["desc"]["design"] == h["key"][1], above=n > 0, window=n < WINDOW)
                x.update(target=a["desc"], move=H("take", h["key"][0], h["hash"], b["name"], s.keeps("joined data") and b["data"], target, rid))
        else:
            s.need(open_to_take=h["word"] == "open", kind=kind == ("deal" if h["note"] else "take" if h["key"][0] else "generate"))
            x = dict(s.get(("secrets", at), "secrets check"), key=a["key"], kind=kind, desc=a["desc"], source=a["source"], j=a["j"], approved=a["data"])
            x["old"] = a["name"]
            x["move"] = H(kind, a["key"][0] if kind != "generate" else None, a["source"] and H(a["source"]), a["name"], s.keeps("joined data") and a["data"], target, rid)
        if kind != "sign":
            x["by"] = (a.get("at"), role, target)
        if kind != "sign" and s.keeps("runs"):
            s.approvals = [y for y in s.approvals if y is not a]
        s.sess[at, rid] = x
        return s.net.sign(x["sk"], "join", x["move"], x["j"]) if kind not in ("give", "sign") else True

    def session(s, at, rid, *kinds):
        x = s.sess.get((at, rid)) if s.keeps("own session") else next((v for k, v in s.sess.items() if k[1] == rid), None)
        if not x or x["kind"] not in kinds:
            raise Refused("no session")
        return x

    @act("at", "rid", "joins")
    def deal(s, at, rid, joins):
        x, w = s.session(at, rid, "give"), s.net
        s.need(joined=all(w.valid(vk, joins.get(k), "join", x["move"], k) for k, (_, vk) in enumerate(x["target"]["parties"], 1)))
        w.use(x["name"], x["j"], x["ek"], x["point"], x["public"], x["key"][0], x["crowd"])
        poly = w.poly(x["point"] * weight(x["j"], x["crowd"]), x["target"]["T"])
        out = dict(j=x["j"], to=w.seal(poly, x["target"], x["key"][0]))
        w.dealt[x["move"], H(out)] = poly
        del s.sess[at, rid]
        return out

    def lay(s, key, data, hash):
        """A copy of public data goes under its hash."""
        if data[:32] != key[0]:
            raise Refused("data")
        s.disk.write(("data", key, H(data) if s.keeps("data slot") else hash or H(data)), data)

    @act("at", "rid", "data", "hash?")
    def feed(s, at, rid, data, hash=None):
        x = s.session(at, rid, "take")
        if x.get("fed"):
            raise Refused("twice")
        s.need(move_data=H(data) == x["approved"])
        x["fed"] = True
        return s.lay(x["key"], data, hash) or True

    @act("at", "rid", "load")
    def hear(s, at, rid, load):
        """The last message of a move at a new place. The tests of the design are ideal."""
        x, w, h = s.session(at, rid, "generate", "take", "deal"), s.net, s.head(at)
        if "point" in x:
            raise Refused("twice")
        if x["kind"] == "deal":
            body = {k: v for k, v in load.items() if k != "sig"}
            s.need(noted_key=H(load["dealer"]) == h["note"] and w.valid(load["dealer"], load["sig"], "dealing", body), deal_mine=(load["hash"], load["j"]) == (h["hash"], x["j"]))
            name, pk, point = load["name"], load["pk"], w.open(x["dk"] if s.keeps("own end") else s.disk.d.get(("lasting",), x["dk"]), *load["to"])
        elif x["kind"] == "generate":
            name, pk, point = load["name"], load["pk"], w.open(x["dk"], *load["to"][x["j"]])
            if w.made.get(name) != (x["move"], pk) or point != ev(w.sharing[name]["poly"], x["j"]):
                raise Refused("design")
            s.need(move_data=load["data"] == w.data[pk])      # the run forms them
        else:
            s.need(move_data=H(load["data"]) == x["approved"])
            polys, pk = [w.dealt.get((x["move"], H(d))) for d in load["deals"]], x["key"][0]
            if None in polys or not rising([d["j"] for d in load["deals"]]):
                raise Refused("design")
            s.need(dealers=len(polys) >= plus(x["source"]))
            name, point = H("name", x["move"], load["deals"]), sum(w.open(x["dk"], *d["to"][x["j"]]) for d in load["deals"])
            w.sharing.setdefault(name, dict(poly=[sum(c) for c in zip(*polys)], desc=x["desc"])), w.old.setdefault(name, x["old"])
            if point != ev(w.sharing[name]["poly"], x["j"]):
                raise Refused("design")
        x.update(name=name, point=point, public=load["data"], key=(pk, x["key"][1]))
        return s.echoed(x, "seen", name)

    def echoed(s, x, label, name): return s.net.sign(x["sk"], *s.string(label, name, x["j"]))
    def string(s, label, name, j): return (label if s.keeps("label") else "", name, j if s.keeps("sender") else 0)

    @act("at", "rid")
    def store(s, at, rid):
        x, h = s.session(at, rid, "generate", "take", "deal"), s.head(at)
        if "point" not in x:
            raise Refused("early")
        s.sess = {k: v for k, v in s.sess.items() if v is not x}
        s.need(store_open=h["word"] == "open", store_hash=h["hash"] is not None, store_key=h["key"] in (x["key"], (None, x["key"][1])))
        s.lay(x["key"], x["public"], None)
        s.put(("share", at), dict(point=x["point"], name=x["name"], desc=x["desc"], j=x["j"], data=H(x["public"]), old=x["old"]))
        s.head(at, word="stored", key=x["key"])
        return True

    @act("at", "name?", "rid?")
    def echo(s, at, name=None, rid=None):
        h = s.head(at)
        s.need(echo_stored=h["word"] in HELD)
        b = s.body(at, "whole echo") if h["word"] != "open" else s.session(at, rid, "generate", "take", "deal")
        return s.echoed(b, "stored", name if name and not s.keeps("echo name") else b["name"])

    @act("at", "echoes", "word")
    def mark(s, at, echoes, word):
        h, w = s.head(at), s.net
        s.need(mark_stored=h["word"] == "stored")
        b = s.body(at, "whole mark")
        if word:
            s.need(word_design=h["key"][1] == "G", word_note=H(word[0]) == h["note"], word_valid=w.valid(word[0], word[1], "marked", h["key"], h["hash"], b["name"]))
        else:
            ps, js = b["desc"]["parties"], [e["j"] for e in echoes]
            s.need(all_others=len(js) == len(ps) - 1, distinct=rising(js) and b["j"] not in js and all(1 <= j <= len(ps) for j in js))
            for e in echoes:
                vk = e["vk"] if "vk" in e and not s.keeps("echo key") else ps[e["j"] - 1][1]
                s.need(echo_valid=w.valid(vk, e["sig"], *s.string("stored", e["name"] if "name" in e and not s.keeps("on name") else b["name"], e["j"])))
        s.head(at, word="marked")
        return True

    @act("at", "rid", "message", "report?", "of?", "old?")
    def sign(s, at, rid, message, report=None, of=None, old=None):
        """The release on an approved message, or on the report if message is None."""
        x, w = s.session(at, rid, "sign"), s.net
        if message is None:
            i = of if of is not None and not s.keeps("own share") else at
            h = s.head(i)
            s.need(marked=h["word"] == "marked")
            b = x if i == at else s.body(i, "whole mark")
            own = (h["hash"], h["number"], b["name"], h["key"][0], old if old and not s.keeps("stored fields") else b.get("old"))
            message = signed(h["key"][1], *(report if report and not s.keeps("report formed") else own))
        else:
            s.need(message_approved=any(m == message and (i == at or not s.keeps("message place")) for i, m in s.msgs))
        w.use(x["name"], x["j"], x["ek"], x["point"], x["public"], x["key"][0], x["crowd"])
        w.release(x["name"], x["j"], x["point"], message)
        del s.sess[at, rid]
        return True

    @act("at", "rid", "part", "value")
    def add(s, at, rid, part, value):
        s.session(at, rid, "sign", "generate", "take", "deal")
        s.need(added_word=s.head(at)["word"] in HELD)
        s.put(("added", at, part) if s.keeps("added apart") else (part, at), value)
        return True

    @act("at", "data")
    def restore(s, at, data):
        h = s.head(at)
        s.need(data_named=lambda: h["word"] in HELD and H(data) == s.body(at, "whole begin")["data"], copy_lost=lambda: s.disk.read(("data", h["key"], H(data))) != data)
        return s.lay(h["key"], data, None) or True

    @act("key")
    def show(s, key): return (s.files.get(key) or (None, None))[1]

    def holds(s):
        """All values on disk and in memory."""
        seen = Net()
        seen.show([list(s.disk.d.values()), list(s.disk.soft.values()), list(s.sess.values())])
        return seen.known, seen.forms


class Operator(Party):
    """It speaks to its host on the channel, and keeps duties (D1) to (D6) in the steps below (Table 3 of specs/key-files.md). A play may also have it say any word."""

    def __init__(s, w, name, host=None, corrupt=False):
        super().__init__(w, name, corrupt)
        s.host, s.count, s.mine, s.listed, s.approved, s.asked, s.told = host, 0, {}, {}, {}, None, {}
        s.keys, s.keyed, s.ends, s.seen = {}, {}, set(), None
        s.sk, s.vk = w.pair("sig")

    def say(s, word, **args):
        s.count += 1
        return dict(start=s.host.life, count=s.count, word=word, args=args, tag=H(s.host.chan, s.host.life, s.count, word, wire(args)))

    def do(s, word, **args): return s.host.told(**s.say(word, **args))
    def sig(s, *m): return s.net.sign(s.sk, *m)

    def reboot(s):
        """A restart leaves the ledger."""
        s.asked, s.seen = None, None
        s.mine, s.approved = s.mine if s.keeps("births kept") else {}, s.approved if s.keeps("approved kept") else {}

    def look(s):
        """What the host tells at this time."""
        s.seen = s.seen if s.seen and not s.keeps("told now") else s.do("tell")
        if not s.seen:
            raise Refused("down")
        return s.seen

    def enlist(s):
        """A key enters the list from an own head. It is entered for this place, whose committee joins its list."""
        for i, h in s.look()["heads"].items() if s.keeps("list by head") else ():
            if h and h["word"] != "wiped" and h["key"] and h["key"][0]:
                s.keys.setdefault(h["key"], set()).add(h["hash"]), s.keyed.setdefault((s.name, i, s.keeps("entry keys") and h["tag"]), h["key"])

    def timely(s, key, number, files):
        """(D1): not ahead of the clock, or next after the highest file of this key that is ahead."""
        ahead = []
        for f in files:
            try:
                ahead += [s.host.order(f, "slip valid")[0]] if (f["pk"], f["design"]) == key or not s.keeps("slip key") else []
            except Refused:
                pass
        ahead = [n for n in ahead if n > s.net.now or not s.keeps("slip ahead")]
        return number <= s.net.now or number - 1 == max(ahead, default=0)

    @step("purpose", "key", "number", "note", "file", "desc?", "answers?", "files?", "shown?")
    def naming(s, purpose, key, number, note, file, desc=None, answers=(), files=(), shown=None):
        if purpose == "move":
            s.need(ahead=s.timely(key, number, files), behind=number >= s.net.now - DAY, listed=(file["pk"], file["design"]) in s.keys)
            o = s.order(file, "signed to hand")
            s.need(ask_at_birth=lambda: s.safe(file, o, desc, answers, shown))
        got = s.do("birth", purpose=purpose, key=key, number=number, note=note, file=file)
        if got:
            s.mine[got[1:]] = (got[0], key, note)
        return got

    @step("desc", "j")
    def confirm(s, desc, j):
        if not 1 <= j <= len(desc["parties"]):
            raise Refused("no place")
        keys = desc["parties"][j - 1]
        s.need(lists_mine=keys in s.mine, one_list=s.listed.setdefault(keys, H(desc)) == H(desc))
        return s.sig("confirm", H(desc), j)

    @step("j", "keys")
    def born(s, j, keys): return dict(j=j, keys=keys, key=s.mine[keys][1], note=s.mine[keys][2], sig=s.sig("born", j, keys, *s.mine[keys][1:]))

    @step("hash", "ops")
    def notice(s, hash, ops): s.told[hash] = ops

    def from_(s, desc, words, *m):
        """The parties for which a valid word of their own operator came. Operators are those that were named, and a notice does not change them."""
        ops, w = s.net.ops.get(H(desc), ()) if s.keeps("named") else s.told.get(H(desc), s.net.ops.get(H(desc), ())), s.net
        return [x["j"] for x in words if 1 <= x["j"] <= len(ops) and w.valid(ops[x["j"] - 1] if s.keeps("own operator") else x["by"], x["sig"], *m, x["j"], *x.get("more", ()))]

    @step("at", "tag", "role", "key", "desc", "source", "name", "data", "file", "words", "files?")
    def approve(s, at, tag, role, key, desc, source, name, data, file, words, files=()):
        s.need(all_confirm=set(s.from_(desc, words, "confirm", H(desc))) == set(range(1, len(desc["parties"]) + 1)))
        if source:
            old = s.approved.setdefault(key, [])
            read = old if s.keeps("each approved") else sorted(old)[-1:]
            s.need(ahead=s.timely(key, desc["number"], files), above_approved=all(desc["number"] > n or H(desc) == x or n > s.net.now for n, x in read))
            old.append((desc["number"], H(desc)))
        return s.do("approve", at=at, tag=tag, role=role, key=key, desc=desc, source=source, name=name, data=data, file=file)

    def ask(s):
        s.asked = s.fresh()
        return s.asked

    @step("nonce", "desc", "j", "name")
    def answer(s, nonce, desc, j, name):
        """What the host says of the place of party j."""
        if not 1 <= j <= len(desc["parties"]):
            raise Refused("no place")
        heads = [h for h in s.look()["heads"].values() if h and (h["tag"] == H(*desc["parties"][j - 1]) or not s.keeps("answer keys") and h["name"] == name)]
        for h in sorted(heads, key=lambda h: not h["whole"])[:1]:
            more = (nonce, h["key"], h["name"], h["whole"], h["hash"])
            return dict(j=j, by=s.vk, more=more, sig=s.sig("answer", H(desc), j, *more))

    def whole(s, desc, answers, key, name, hash, but=None, count=None):
        """True if enough places of this description are said to be whole, in answer to the last question. With no name given, answers count for one name at a time."""
        ok = [x for x in answers if x["j"] != but and x["more"][3] and (x["more"][0] == s.asked or not s.keeps("anew")) and (x["more"][4] == hash or not s.keeps("answer hash"))]
        if name is not None:
            lots = [[x for x in ok if x["more"][1:3] == (key, name) or not s.keeps("names share")]]
        else:
            lots = [[x for x in ok if x["more"][1] == key and (x["more"][2] == y["more"][2] or not s.keeps("one name"))] for y in ok]
        s.asked = None
        said = [s.from_(desc, lot, "answer", H(desc)) for lot in lots]
        return any(len(set(js) if s.keeps("each once") else js) >= (count or plus(desc)) for js in said)

    def held(s, key, shown): return s.look()["files"].get(key) if s.keeps("told file") else shown or s.look()["files"].get(key)

    def order(s, file, rule):
        """The order of a valid file, from bytes that its signature fixes."""
        o = s.host.order(file, "valid to hand")
        return o if s.keeps(rule) else (file["number"], file["hash"])

    def safe(s, file, o, desc, answers, shown):
        """The question of (D2), where the file would close a record, a head fails or the number is ahead of the clock. o is the order of the file."""
        key, heads = (file["pk"], file["design"]), s.look()["heads"].values()
        near = o[0] > s.net.now or any(not h or h["key"] == key and h["word"] in LIVE and (h["number"], h["hash"] or b"") < o for h in heads)
        if not near or o[0] == 0 or s.held(key, shown) == file:
            return True
        s.need(asked_list=bool(desc) and H(desc) == file["hash"])
        return s.whole(desc, answers, key, file["name"], file["hash"])

    @step("file", "desc", "answers", "shown?")
    def hand(s, file, desc, answers, shown=None):
        s.enlist()
        s.need(listed=(file["pk"], file["design"]) in s.keys)
        o = s.order(file, "signed to hand")
        s.need(ask=lambda: s.safe(file, o, desc, answers, shown))
        return s.do("take", file=file)

    @step("at", "desc", "j", "key", "answers", "shown?")
    def closing(s, at, desc, j, key, answers, shown=None):
        """The word that closes a failing head by (D4): its keys were never shown or are to end, the host holds a higher file, or others are whole. The network carries it."""
        last, f = [k for k, (i, _, _) in s.mine.items() if i == at][-1:], s.held(key, shown)
        if last:
            s.need(last_birth=s.listed.get(last[0]) == H(desc))
            born, entered = s.mine[last[0]][1], s.keyed.get((s.name, at, s.keeps("entry keys") and H(*last[0])))
            own = key in (born, entered) if s.keeps("place key") else H(desc) in s.keys.get(key, ())
            its = key == (born if born[0] else entered or key)      # answers are on the key of this birth, if it has one
            higher = f and s.order(f, "signed to close") > (desc["number"], H(desc))
            ends = any(k == key and (x == H(desc) or not s.keeps("end committee")) for k, x in s.ends)
            s.need(others_whole=lambda: own and (higher or ends) or its and s.whole(desc, answers, key, None, H(desc), j))
        return s.say("close", at=at)

    @step("key", "hash")
    def ending(s, key, hash):
        s.ends.add((key, hash))
        return s.do("end", key=key, hash=hash)

    @step("key", "file", "desc?", "answers?")
    def announce(s, key, file, desc=None, answers=()):
        own = [h for h in s.look()["heads"].values() if h and h["word"] in HELD and h["hash"] in s.listed.values()]
        s.need(own_key=any(h["key"] == key and (not file or (h["hash"], h["name"]) == (file["hash"], file["name"])) for h in own))
        s.need(first_file=lambda: file and (file["pk"], file["design"]) == key and file["hash"] in s.listed.values() and s.host.order(file, "valid")[0] == 0)
        if any(note for _, k, note in s.mine.values() if k == key) and key[1] == "G" and (s.keeps("however marked") or any(h["word"] == "marked" for h in own)):
            s.need(whole_list=lambda: file and (not desc or H(desc) == file["hash"]), all_whole=lambda: file and desc and s.whole(desc, answers, key, file["name"], file["hash"], count=len(desc["parties"])))
        s.keys.setdefault(key, set())
        return key


class Dealer(Party):
    def __init__(s, w, design, corrupt=False, pk=None):
        super().__init__(w, "dealer", corrupt)
        (s.sk, s.vk), s.pk, s.done = w.pair("sig"), pk or w.key(), set()
        s.key, s.note = (s.pk, design), H(s.vk)

    def reboot(s): s.done = s.done if s.keeps("dealt kept") else set()

    @step("desc", "words", "name?", "ends?")
    def deal(s, desc, words, name=None, ends=None):
        w, ops = s.net, s.net.ops.get(H(desc), ())
        sure = {x["j"] for x in words if "by" in x and 1 <= x["j"] <= len(ops) and w.valid(ops[x["j"] - 1], x["sig"], "confirm", H(desc), x["j"])}
        born = {x["j"] for x in words if "keys" in x and 1 <= x["j"] <= min(len(ops), len(desc["parties"])) and w.valid(ops[x["j"] - 1], x["sig"], "born", x["j"], x["keys"], x["key"], x["note"]) and
                ((x["keys"], x["key"], x["note"]) == (desc["parties"][x["j"] - 1], s.key, s.note) or not s.keeps("born for"))}
        dealt, keys = s.pk if s.keeps("any design") else s.key, [k for p in desc["parties"] for k in p]
        s.need(deals_once=dealt not in s.done, dealer_design=desc["design"] == s.key[1], dealer_zero=desc["number"] == 0, dealer_note=desc["note"] == s.note, dealer_keys=len(set(keys)) == len(keys),
               dealer_from_one=1 <= desc["T"], dealer_up_to_N=plus(desc) <= len(desc["parties"]), dealer_confirms=len(sure) == len(desc["parties"]), all_born=len(born) == len(desc["parties"]))
        s.done, s.name_, s.hash = s.done | {dealt}, name or s.fresh(), H(desc)
        poly = w.poly(Lin(5) if s.corrupt else w.val[s.pk], desc["T"])
        w.sharing.setdefault(s.name_, dict(poly=poly, desc=desc))
        under = dict(desc, parties=[(e, None) for e in ends]) if ends and not s.keeps("own end") else desc
        out = {j: dict(dealer=s.vk, hash=s.hash, j=j, pk=s.pk, data=w.data[s.pk], name=s.name_, to=to) for j, to in w.seal(poly, under, s.pk, not s.corrupt).items()}
        return w.show({j: dict(m, sig=w.sign(s.sk, "dealing", m)) for j, m in out.items()})

    def word(s): return s.vk, s.net.sign(s.sk, "marked", s.key, s.hash, s.name_)


class Outsider(Party):
    @step("key", "hash", "file")
    def accept(s, key, hash, file):
        """key and hash come by the rule of the design, which is ideal here."""
        key = key if s.keeps("outsider key") else (file["pk"], file["design"])
        s.need(outsider_file=(file["pk"], file["design"], file["hash"]) == (*key, hash) and s.net.valid(key[0], file["sig"], signed(key[1], file["hash"], file["number"], file["name"], key[0], file.get("old"))))
        return key
