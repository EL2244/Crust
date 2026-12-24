"""The host and the store of the count (proofs/resets-short-keys.md, section 9, Tables C and D), and the small algebra of the toy.

A secret is a short vector of nine values, its image is A x[:4] + x[4:] modulo a prime of 31 bits, and a challenge is a number from 1 to 1,024.
A signature (w, z) passes if z is short and its image is w + c t. No play inverts an image.
"""
import copy

from _inputs_kit import *

P, K, M, WIDE, TOP = 2**31 - 1, 4, 5, 2**17, 15  # TOP is the largest count: four bits in the toy


def ints(n, *a): return np.frombuffer(flow(8 * n, *a), np.uint64).astype(object)
def uniform(n, *a): return np.array([int(v) % P for v in ints(n, "u", *a)], np.int64)
def short(b, *a): return np.array([int(v) % (2 * b + 1) - b for v in ints(K + M, "s", *a)], np.int64)
@functools.lru_cache(None)
def matrix(dom): return uniform(M * K, "A", dom).reshape(M, K)
def times(a, x): return np.array([int(a) * int(v) % P for v in x], np.int64)
def img(dom, x): return np.array([(sum(int(a) * int(v) for a, v in zip(row, x[:K])) + int(e)) % P for row, e in zip(matrix(dom), x[K:])], np.int64)
def centre(x): return (x + P // 2) % P - P // 2
def chal(mu, w): return int.from_bytes(H("c", mu, w % P)[:4], "little") % 1024 + 1
def commit(*a): return H("cm", *a), uniform(M, "pad", *a)
def verify(dom, t, msg, w, z): return int(abs(z).max()) < WIDE and (img(dom, z) == (w + times(chal(H(t, msg), w), t)) % P).all()
def lagrange(at, xs, i):
    r = 1
    for j in xs:
        if j != i:
            r = r * (at - j) * pow(i - j, -1, P) % P
    return r
def interpolate(at, pts): return sum(times(lagrange(at, list(pts), i), v) for i, v in pts.items()) % P


class Store(Party):
    """counts[name] = [value, lid, last date]. A crash keeps what was written."""

    def __init__(s, net, key):
        super().__init__(net, "store")
        s.key, s.counts, s.marks, s.now, s.late, s.held = key, {}, set(), 0, None, None

    def link(s, lid): return H(s.key, lid if s.keeps("a key for each list") else 0)
    def say(s, lid, dg, ok, name, count): return dict(dg=dg, ok=ok, name=name, count=count, tag=s.net.F(s.link(lid), "answer", dg, ok, name, count))

    def write(s, name, row):
        if s.keeps("written first"):
            s.counts[name] = row
        else:
            s.late, s.counts[name] = (name, copy.deepcopy(s.counts.get(name))), row

    def crash(s):
        if s.late:
            name, old = s.late
            s.counts.pop(name) if old is None else s.counts.__setitem__(name, old)
        s.late = s.held = None

    @step("op", "name", "count", "lid", "date", "dg", "tag", "pause?")
    def call(s, op, name, count, lid, date, dg, tag, pause=False):
        s.need(caller=tag == s.net.F(s.link(lid), "call", op, name, count, lid, date, dg))
        try:
            if op == "make":
                s.need(make_refuses=name not in s.counts, mark_tested=lid not in s.marks)
                row = [0, lid, date]
            elif op == "close" and name not in s.counts:
                if lid in s.marks or not s.keeps("close files a new name"):
                    return s.say(lid, dg, True, name, count)
                row = [TOP, lid, date]
            else:
                s.need(missing_refused=name in s.counts)
                have = s.counts.get(name, [0, lid, date])
                s.need(name_on_this_list=have[1] == lid)
                if op == "close" and s.keeps("close from any count"):
                    row = [TOP] + have[1:]
                else:
                    s.need(equal=have[0] == count, no_wrap=count < TOP)
                    row = [(have[0] + (op != "compare")) % (TOP + 1)] + have[1:]
        except Refused as e:
            s.net.refused.append((s.name, "call", e.args[0]))
            return s.say(lid, dg, False, name, count)
        if pause and not s.keeps("one act"):  # another call may run between test and write, and the answer still follows the write
            s.held = (name, row, s.say(lid, dg, True, name, count))
            return dict(held=True)
        s.write(name, row)
        return s.say(lid, dg, True, name, count)

    def resume(s):
        """The write and the answer of a call that was tested before."""
        held, s.held = s.held, None
        if held:
            s.write(*held[:2])
            return held[2]

    def tick(s, now, cut=False):
        """The clock of the store moves, and it drops the counts of ended lists. cut is a crash between the two writes."""
        s.now = now
        for lid in sorted({r[1] for r in s.counts.values() if now > r[2] or not s.keeps("kept to the date")}):
            acts = [lambda: s.keeps("mark at a drop") and s.marks.add(lid), lambda: [s.counts.pop(n) for n, r in list(s.counts.items()) if r[1] == lid]]
            for act in (acts if s.keeps("mark first") else acts[::-1])[:1 if cut else 2]:
                act()


class Host(Party):
    """All memory lies in m, which a snapshot copies. plan[step] = (call before the tests, call as the last act)."""
    plan, design, bad = {}, "", False

    def __init__(s, w, i, lst, returns=False, dom=0):
        super().__init__(w.net, "%s%d" % (s.design, i))
        s.w, s.i, s.lst, s.returns, s.dom, s.fault, s.machine, s.again = w, i, lst, returns, dom, None, 0, None
        s.lid, s.sk = H("list", s.design, lst), w.sk[i]
        key = H(w.storekey[i], s.lid if s.keeps("a key for each list") else 0)
        s.m = dict(runs={}, cache={}, wait={}, early=set(), ok=[], app=None, ended=[], src=w.net.rng.bytes(32), drawn=0, dead=False, epoch=w.net.rng.bytes(8), count=0, now=w.now)
        w.hosts.append(s)
        s.load(key=key, check=H("store", key))

    @step("key", "check")
    def load(s, key, check):
        """A start of the host, on the key of the link and its check value from the disk. The key lies outside m, so after a failed load no return gives one back."""
        s.key = None
        s.m.update(runs={}, cache={}, wait={}, early=set())
        s.need(check_value_on_the_key=check == H("store", key))
        s.key = key

    def pairkey(s, j): return s.w.pair(s.lid, s.i, j)

    def seed(s):
        """Fresh bytes, or bytes of a generator whose state lies in memory and returns with it."""
        s.m["drawn"] += 1
        return H(s.m["src"], s.m["drawn"]) if s.returns else s.net.rng.bytes(32)

    def clock(s):
        """The time in memory, which returns with it, or the true time in a world with steady clocks."""
        return s.w.now if s.w.steady else s.m["now"]

    def approve(s, *what): s.m["ok"].append(plain(what))

    def spend(s, *what):
        if plain(what) not in s.m["ok"]:
            raise Refused("approval")
        s.m["ok"].remove(plain(what))

    def base(s, ok, why):
        if not ok:
            raise Refused("base: " + why)

    def lost(s, x):
        """A fault of the machine loses one value."""
        x = x.copy()
        if s.fault is not None:
            x[s.fault] = 0
        return x

    def calls(s, st): return s.plan.get(st, (None, None))

    def renames(s, p): return False

    def ask(s, op, run, phase, st, req, reply=None):
        s.base(s.key, "no key")
        r = s.m["runs"][run]
        if op != "make" and not s.keeps("count formed"):
            r["count"] = s.w.store(s).counts.get(r["name"], [r["count"]])[0]
        words = s.m["app"] if s.keeps("words read once") else s.again
        if isinstance(words, tuple) and not s.keeps("lengths in the digest"):
            words = "".join(words)
        parts = dict(name=r["name"], count=r["count"], request=req, words=words, reply=reply)
        dg = H(s.key if s.keeps("keyed digest") else 0, op, st, [v if s.keeps("digest holds the " + k) else 0 for k, v in parts.items()])
        c = dict(op=op, name=r["name"], count=r["count"], lid=s.lid, date=s.lst["date"], dg=dg)
        s.m["wait"][run] = dict(op=op, phase=phase, st=st, req=req, reply=reply, dg=dg)
        if op == "raise" and not s.keeps("raised on a pass"):
            r["count"] += 1
        return dict(call=dict(c, tag=s.net.F(s.key, "call", *c.values())))

    def end(s, run, found=True):
        s.m["runs"].pop(run, None), s.m["wait"].pop(run, None)
        if found and s.design == "flurry" and s.keeps("the process ends"):
            s.m.update(dead=True, runs={}, wait={})

    @step("st", "run")
    def head(s, st, run):
        """The transport names step and run before the request is whole."""
        if s.calls(st)[1] == "raise" and run in s.m["runs"] and run not in s.m["wait"] and not s.keeps("last"):
            return s.ask("raise", run, "head", st, None)

    @step("st", "run", "req")
    def body(s, st, run, req):
        s.base(s.key, "no key"), s.base(not s.m["dead"], "ended"), s.base(s.bad or s.clock() <= s.lst["date"], "date")
        key = (st, run, H(req))
        if key in s.m["cache"]:
            return dict(reply=s.m["cache"][key])
        s.need(alone=run not in s.m["wait"])
        first = s.calls(st)[0]
        if first:
            s.base(run in s.m["runs"], "run")
            getattr(s, st + "_first")(s.m["runs"][run], **req)
            return s.ask(first, run, "first", st, req)
        return s.go(st, run, req)

    def go(s, st, run, req):
        last, key = s.calls(st)[1], (st, run, H(req))
        if st in s.starts:
            s.base(run not in s.m["runs"], "name")
            s.m["runs"][run] = dict(count=0)
        s.base(run in s.m["runs"], "run")
        r = s.m["runs"][run]
        try:
            reply = getattr(s, st + "_" * (st == "answer"))(r, **req)
        except Refused:
            if r.get("over") or st in s.starts:
                s.m["runs"].pop(run)
            raise
        if last == "make":
            r["count"] = 0
            if not s.keeps("name formed"):
                r["name"] = H(run)
        if (st, run) in s.m["early"]:
            s.m["early"].remove((st, run))
            last = None
        if not last or "name" not in r:
            s.m["cache"][key] = reply
            return dict(reply=reply)
        if not s.keeps("cache after the pass"):
            s.m["cache"][key] = reply
        out = s.ask(last, run, "last", st, req, reply)
        return out if last != "make" or s.keeps("reply after make") else dict(out, reply=reply)

    @step("run", "dg", "ok", "name", "count", "tag")
    def answer(s, run, dg, ok, name, count, tag):
        p = s.m["wait"].get(run)
        s.base(s.key, "no key"), s.base(p, "no call")
        s.need(answer_authentic=tag == s.net.F(s.key, "answer", dg, ok, name, count), answer_on_this_digest=dg == p["dg"])
        del s.m["wait"][run]
        if p["op"] == "close":
            return s.m["ended"].append(s.m["runs"].pop(run)["name"]) if ok or not s.keeps("an end waits for the yes") else None
        if not ok:
            if s.keeps("refusal ends") or p["op"] == "make":
                s.end(run)
            return
        if p["op"] == "raise" and s.keeps("raised on a pass"):
            s.m["runs"][run]["count"] = (s.m["runs"][run]["count"] + 1) % (TOP + 1)
        if p["phase"] == "head":
            s.m["early"].add((p["st"], run))
        elif p["phase"] == "first":
            return s.go(p["st"], run, p["req"])
        elif s.renames(p):  # a second last call, on a new name
            s.m["runs"][run].update(name=s.seed(), count=0)
            return s.ask("make", run, "last", p["st"], p["req"], p["reply"])
        else:
            s.m["cache"][p["st"], run, H(p["req"])] = p["reply"]
            return dict(reply=p["reply"])

    @step("run")
    def timeout(s, run):
        if s.m["wait"].get(run, {}).get("op") == "close":
            if s.keeps("an end waits for the yes"):
                return s.ask("close", run, "end", "end", None)
            s.m["ended"].append(s.m["runs"][run]["name"])
        if run in s.m["wait"]:
            s.end(run, False) if s.keeps("no answer ends") else s.m["wait"].pop(run)

    def retire(s, run):
        """The application ends a run. The host keeps its name, and lists it under ended when it reports the end."""
        r = s.m["runs"][run] = {k: s.m["runs"][run][k] for k in ("name", "count")}
        if s.keeps("an end closes"):
            return s.ask("close", run, "end", "end", None)
        s.m["ended"].append(s.m["runs"].pop(run)["name"])


class World:
    """Keys, stores and the network. how is the way in which it carries a call: true, replay, forge, silent, hold or pause."""

    def __init__(w, net, n=5):
        w.net, w.stores, w.seen, w.calls, w.names, w.zero = net, {}, [], [], 0, False
        w.hosts, w.now, w.steady = [], 0, False
        w.sk, w.vk = map(dict, zip(*[((i, k[0]), (i, k[1])) for i in range(1, n + 1) for k in [net.pair("sig")]]))
        w.storekey, w.root = {i: net.rng.bytes(32) for i in w.sk}, net.rng.bytes(32)

    def pair(w, lid, i, j): return H(w.root, lid, min(i, j), max(i, j))

    def store(w, h):
        at = (h.i, 0 if h.keeps("one store") else h.machine)
        return w.stores.setdefault(at, Store(w.net, w.storekey[h.i])) if at not in w.stores else w.stores[at]

    def snap(w, h): return copy.deepcopy(h.m), None if h.keeps("store apart") else copy.deepcopy(w.store(h).counts)

    def back(w, h, x):
        h.m = copy.deepcopy(x[0])
        if x[1] is not None:
            w.store(h).counts = copy.deepcopy(x[1])

    def tick(w, h, now, cut=False):
        """Time moves at all hosts and at the store of h."""
        w.now = now
        for g in w.hosts:
            g.m["now"] = now
        w.store(h).tick(now, cut)

    def wipe(w, h):
        """The store loses its disk and starts empty."""
        store = w.store(h)
        store.counts, store.marks = {}, set()
        if store.keeps("no old key at an empty start"):
            store.key = w.net.rng.bytes(32)
        if not store.keeps("a list gets one key"):
            h.key = store.link(h.lid)

    def twin(w, h, machine=0):
        t = copy.copy(h)
        t.m, t.machine = copy.deepcopy(h.m), machine
        return t

    def carry(w, h, run, out, how="true"):
        while out and "call" in out and "reply" not in out:
            c = out["call"]
            w.calls.append(c)
            if how == "hold":
                return out
            if how == "silent":
                return h.timeout(run=run)
            if w.zero:  # the carrier answers under a key of zeros
                out = h.answer(run=run, dg=c["dg"], ok=True, name=c["name"], count=c["count"], tag=w.net.F(bytes(32), "answer", c["dg"], True, c["name"], c["count"]))
                continue
            a = w.store(h).call(**c, pause=how == "pause")
            if a is None:
                return h.timeout(run=run)
            if "held" in a:
                return out
            if a["ok"]:
                w.seen.append(a)
            elif how == "replay":
                a = next((o for o in w.seen if o["dg"] == c["dg"]), next((o for o in w.seen if (o["name"], o["count"]) == (c["name"], c["count"])), a))
            elif how == "forge":
                a = dict(a, ok=True, tag=w.net.rng.bytes(32))
            out = h.answer(run=run, **a)
        if out and "call" in out:
            h.answer(run=run, **w.store(h).call(**out["call"]))
        return out

    def do(w, h, st, run, /, how="true", mid=None, **req):
        """One step. mid runs between the naming of the step and its request. words go to the application of the host, apart from the request, and again is what it gives at a second read."""
        h.m["app"] = req.pop("words", None)
        h.again = req.pop("again", h.m["app"])
        if mid != "resume":
            w.carry(h, run, h.head(st=st, run=run), how)
            if mid:
                mid()
        out = w.carry(h, run, h.body(st=st, run=run, req=req), how)
        return out and out.get("reply")

    def name(w):
        w.names += 1
        return "r%d" % w.names
