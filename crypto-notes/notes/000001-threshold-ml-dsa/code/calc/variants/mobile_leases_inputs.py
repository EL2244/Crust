"""Leases and the two duties on a log as messages (proofs/adaptive-mobile.md, Tables C and D, section 10).

Run:  python3 mobile_leases_inputs.py   (about a minute)

Machines, operators and a node of a log take messages and make the tests of the tables. Keys, signatures, triggers and the run of the design are ideal.
Shares are linear forms, so the rank of the view decides whether the key shows. Parts of wk are points over a prime field of 521 bits, and a set of parts gives wk only if it interpolates to it.
A read of a machine shows its memory, its slot and all that it ever wrote. A value that fails its check serves nothing. Dealers deal once all operators have confirmed, and hear nothing from new places.
Each play must fail under all rules and work with the rule of its row dropped. Plays keep f0 reads in the window and g2 late places, and on a log f cheaters, unless their text says that operators slip.
"""
import sys
from fractions import Fraction
from itertools import combinations

from _inputs_kit import *

BIG, LEASE, FIRST, SLOW = 2 ** 521 - 1, 10, 30, 2
SIZES = ((4, 1, 1), (5, 2, 1), (6, 1, 2))      # N, f0, g2


def byt(x): return x.to_bytes(66, "big")
def ev(poly, j): return sum((c * j ** k for k, c in enumerate(poly)), Lin(0))


def at_zero(points):
    out = 0
    for j, y in points.items():
        t = int.from_bytes(y, "big")
        for k in points:
            t = t if k == j else t * k * pow(k - j, -1, BIG) % BIG
        out += t
    return byt(out % BIG)[2:]


class World(Net):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.now, w.machines, w.key, w.weak, w.shut = 0, [], w.secret(1)[0], set(), None
        w.gsk, w.gvk = w.pair("sig")

    def on(w, rule):
        w.met.add(rule)
        return rule not in w.drop

    def use(w, k):
        """A key in the hands of the adversary, or bytes that serve nothing."""
        return k if k in w.close() else w.rng.bytes(32)

    def seal(w, key, m, *label):
        if isinstance(m, Lin):
            return m + w.stream(key, 1, *label)[0]
        pad = w.F(key, "pad", *label, size=len(m))
        w.rule((pad, xor(m, pad)), m), w.rule((m, xor(m, pad)), pad)
        return xor(m, pad)

    def open(w, key, c, *label): return c - w.stream(key, 1, *label)[0] if isinstance(c, Lin) else xor(c, w.F(key, "pad", *label, size=len(c)))
    def join(w, a, b, out): return w.rule((a, b), out) or out
    def tag(w, key, label, name, a, b, body): return w.F(key, "tag", label if w.on("label") else None, name if w.on("tag name") else None, (a, b) if w.on("lines") else None, body)
    def pad(w, ct, name, a, b): return ("answer", ct, name, (a, b) if w.on("lines in the pad") else None)
    def poly(w, degree): return [w.key] + list(w.stream(w.rng.bytes(32), degree, "poly"))

    def caps(w, ek, coins):
        """An encapsulation. One ciphertext in 256 to a weak key shows its secret. Under all rules a peer gives one ciphertext for a request, so a weak key then serves the adversary with this chance for each peer."""
        ct, ss = w.encaps(ek, coins)
        if ek in w.weak and H(ct)[0] == 0:
            w.rule((ct,), ss)
        return ct, ss

    def tick(w, dt):
        for _ in range(dt):
            w.now += 1
            [m.timer() for m in w.machines]


class Store(Party):
    """A machine with one place, a slot, a disk that keeps all that was written, memory and a clock."""

    def __init__(s, w, name, rate=1):
        super().__init__(w, name)
        s.rate, s.slot, s.cur, s.flash, s.mem, s.out, s.lasting = Fraction(rate), None, {}, [], {}, None, s.fresh()
        w.machines.append(s)

    def clock(s): return s.net.now * s.rate

    def guard(s, kind):
        wk = s.mem.get("wk")
        if s.slot is None or kind != "slot" and wk is None:
            raise Refused("shut")
        return s.slot if kind == "slot" else wk if kind == "wk" else s.net.join(s.slot, wk, H("both", s.slot, wk))

    def put(s, label, value, kind="slot"):
        key, nonce = s.guard(kind), s.fresh()
        c = s.net.seal(key, value, label, nonce) if isinstance(value, (bytes, Lin)) else wire(value)
        s.cur[label] = (kind, nonce, c, s.net.F(key, "check", label, nonce))
        s.flash.append(c)

    def get(s, label):
        if label not in s.cur:
            raise Refused("not held")
        kind, nonce, c, check = s.cur[label]
        key = s.guard(kind)
        if check != s.net.F(key, "check", label, nonce):
            raise Refused("load")
        return s.net.open(key, c, label, nonce) if isinstance(c, (bytes, Lin)) else wire(c)

    def peek(s, label, other=None):
        try:
            return s.get(label)
        except Refused:
            return other

    def erase(s):
        s.out, s.slot, s.mem, s.cur = s.peek("receipt"), None, {}, {}

    def read(s): s.net.show([s.slot, s.lasting, s.flash, s.mem])
    def timer(s): pass


class Mach(Store):
    """The steps of Table D."""

    def main(s): return "slot" if not s.keeps("under wk") else "wk" if not s.keeps("under slot") else "both"
    def alone(s, rule): return "slot" if s.keeps(rule) else "both"
    def names(s): return s.peek("names", [])
    def peers(s, d): return [j for j in range(1, len(d["lines"]) + 1) if j != s.get("me")]
    def point(s, j): return j if s.keeps("point zero") else j - 1
    def by(s, name): return name if s.keeps("by name") else None

    def timer(s):
        [s.put(label, v, s.alone("slot parts")) for label, v in s.mem.pop("later", [])]
        for ask in [a for a in s.mem.get("asks", []) if s.clock() >= a["at"] + s.get("desc")["lease"]]:
            s.mem["left"] = s.mem.get("left", []) + [ask["dk"]] * (not s.keeps("key dies")) + [y for _, y in ask["got"]] * (not s.keeps("parts die"))
            s.mem["asks"].remove(ask)
        if "wk" in s.mem and s.clock() >= s.mem["until"]:
            if not s.names() and s.keeps("first ends"):
                s.erase()
            elif s.keeps("lock"):
                s.mem = {} if s.keeps("lock ends sessions") else {"session": s.mem.get("session")}

    def start(s):
        s.mem = {}
        if s.slot and s.peek("stored") is False and s.keeps("start erases"):
            s.erase()

    @step("first")
    def birth(s, first):
        s.slot, s.mem = s.fresh(), dict(wk=s.fresh(64), until=s.clock() + first)
        (dk, ek), string = s.net.pair("kem"), s.fresh(64)
        s.put("dk", dk, s.main()), s.put("receipt", string, s.alone("slot receipt")), s.put("coins", s.fresh(), s.alone("slot coins"))
        s.put("born", dict(first=first, line=(ek, H(string)))), s.put("stored", False)
        s.keeps("wk in memory") or s.put("wk", s.mem["wk"])
        return ek, H(string)

    @step("desc")
    def take(s, desc):
        born = s.get("born")
        if born["line"] not in desc["lines"] or s.peek("desc"):
            raise Refused("Table A")
        s.need(range=desc["f0"] + desc["g2"] <= len(desc["lines"]) - 1 - desc["g1"], first_from_birth=desc["first"] == born["first"])
        s.put("desc", desc), s.put("me", desc["lines"].index(born["line"]) + 1), s.put("order", desc["order"], s.alone("slot heads"))
        return True

    @step("run")
    def hello(s, run):
        s.guard("wk")
        d = s.get("desc")
        out = {j: s.net.encaps(d["lines"][j - 1][0], s.fresh()) for j in s.peers(d)}
        s.mem["run"] = dict(id=run, ss={j: v[1] for j, v in out.items()})
        return {j: v[0] for j, v in out.items()}

    @step("cts", "degree?")
    def parts(s, cts, degree=None):
        w, d, me, r, wk = s.net, s.get("desc"), s.get("me"), s.mem.get("run"), s.guard("wk")
        if not r or "k" in r or sorted(cts) != s.peers(d):
            raise Refused("order")
        half = lambda ss, a, b: w.F(ss, "pair", a, b, r["id"])
        r["k"] = {j: w.join(a, b, xor(a, b)) for j in cts for a, b in [(half(r["ss"][j], me, j), half(w.decaps(s.get("dk"), cts[j]), j, me))]}
        degree = d["f0"] + d["g2"] - 1 if s.keeps("degree") or degree is None else degree
        draw = lambda: [int.from_bytes(s.fresh(66), "big") % BIG for _ in range(degree)]
        cf = [int.from_bytes(wk, "big")] + (draw() if s.keeps("fresh poly") else s.mem.setdefault("poly", draw()))
        y = {j: byt(sum(c * s.point(j) ** k for k, c in enumerate(cf)) % BIG) for j in cts}
        for n in range(1, len(y) + 1):
            [w.rule([y[j] for j in U], wk) for U in combinations(y, n) if at_zero({s.point(j): y[j] for j in U}) == wk]
        r["hash"], r["own"], out = {j: H("part", me, j, v) for j, v in y.items()}, s.fresh(), {}
        del r["ss"]
        for j, k in r["k"].items():
            c = w.seal(w.F(k, "part", me, j), y[j], "part") if s.keeps("parts hidden") else y[j]
            extra = None if s.keeps("by pair") else w.seal(w.F(k, "own", me, j), r["own"], "own")
            out[j] = (c, extra, w.tag(w.F(k, "run tag", me, j), "part", r["id"], me, j, c))
        return out

    @step("share", "parts")
    def store(s, share, parts):
        w, d, me, r = s.net, s.get("desc"), s.get("me"), s.mem.get("run")
        if not r or "k" not in r or sorted(parts) != s.peers(d) or any(len(c) != 66 for c, _, _ in parts.values()):
            raise Refused("order")
        s.need(part_tag=all(t == w.tag(w.F(r["k"][j], "run tag", j, me), "part", r["id"], j, me, c) for j, (c, _, t) in parts.items()))
        name, later = H("name", d, r["id"]), []
        ends = lambda a, b: (a, b) if s.keeps("ordered pair") else tuple(sorted((a, b)))
        use = lambda u: u if s.keeps("two uses") else "use"
        s.put(("share", name), w.open(w.decaps(s.get("dk"), share[0]), share[1], "share"), s.main())
        for j, (c, extra, _) in parts.items():
            k = r["k"][j]
            later.append((("part", s.by(name), j), w.open(w.F(k, "part", j, me), c, "part") if s.keeps("parts hidden") else c))
            s.put(("hash", s.by(name), j), r["hash"][j], s.alone("slot hashes"))
            for u, a, b in (("req", me, j), ("req", j, me), ("ans", me, j), ("ans", j, me)):
                one = u == "req" and extra is not None
                s.put((u, name, a, b), (r["own"] if a == me else w.open(w.F(k, "own", j, me), extra, "own")) if one else w.F(k, use(u), *ends(a, b)), s.alone("slot keys"))
            s.keeps("run keys go") or s.put(("run", name, j), k)
        if s.keeps("parts before echo"):
            [s.put(label, v, s.alone("slot parts")) for label, v in later]
        else:
            s.mem["later"] = later
        s.put("names", s.names() + [name]), s.put("stored", True)
        del s.mem["run"]
        return name

    @step("name")
    def session(s, name):
        if "wk" not in s.mem and not s.keeps("refusal changes nothing"):
            s.mem = {}
        s.mem["session"] = s.get(("share", name))
        return True

    @step("name")
    def ask(s, name):
        s.guard("wk")
        n = s.peek("count", 0)
        s.keeps("fresh challenge") or s.put("count", n + 1)
        s.mem["ch"] = (name, s.fresh() if s.keeps("fresh challenge") else H("challenge", n), s.clock())
        return s.mem["ch"][1]

    @step("name", "asker", "challenge")
    def grant(s, name, asker, challenge):
        me = s.get("me")
        if len(challenge) != 32:
            raise Refused("form")
        return s.net.tag(s.get(("ans", name, me, asker)), "lease", name, me, asker, challenge if s.keeps("covers challenge") else b"")

    @step("tags", "challenge?", "count?", "length?")
    def lease(s, tags, challenge=None, count=None, length=None):
        d, me = s.get("desc"), s.get("me")
        s.guard("wk")
        if "ch" not in s.mem:
            raise Refused("order")
        name, ch, at = s.mem["ch"]
        ch = ch if s.keeps("open challenge") or challenge is None else challenge
        count = d["f0"] + d["g2"] if s.keeps("lease count") or count is None else count
        s.need(lease_tag=lambda: all(t == s.net.tag(s.get(("ans", name, j, me)), "lease", name, j, me, ch if s.keeps("covers challenge") else b"") for j, t in tags), distinct_tags=len({j for j, _ in tags}) == len(tags))
        if len(tags) < count or not {j for j, _ in tags} <= set(s.peers(d)):
            raise Refused("few")
        s.mem["until"] = max(s.mem["until"], (at if s.keeps("time of draw") else s.clock()) + (d["lease"] if s.keeps("lease length") or length is None else length))
        del s.mem["ch"]
        return True

    @step("name")
    def want(s, name):
        d, me = s.get("desc"), s.get("me")
        if "wk" in s.mem or name not in s.names():
            raise Refused("order")
        dk, ek = s.net.pair("kem")
        if not s.keeps("fresh key"):
            s.peek("once") or s.put("once", dk)
            dk = s.get("once")
            ek = flow(32, "kem", dk)
        s.mem["asks"] = ([] if s.keeps("one request") else s.mem.get("asks", [])) + [dict(name=name, dk=dk, ek=ek, at=s.clock(), got=[])]
        return ek, {j: s.net.tag(s.get(("req", name, me, j)), "ask", name, me, j, H(ek) if s.keeps("covers key") else b"") for j in s.peers(d)}

    @step("name", "asker", "ek", "tag", "owner?")
    def answer(s, name, asker, ek, tag, owner=None):
        w, me = s.net, s.get("me")
        s.need(request_tag=lambda: tag == w.tag(s.get(("req", name, asker, me)), "ask", name, asker, me, H(ek) if s.keeps("covers key") else b""))
        part = s.get(("part", s.by(name), asker if s.keeps("one part") or owner is None else owner))
        coins = w.F(s.get("coins") if s.keeps("coins of place") else s.lasting, name, asker if s.keeps("asker in coins") else 0, ek) if s.keeps("derived coins") else s.fresh()
        ct, ss = w.caps(ek, coins)
        c = w.seal(ss, part, *w.pad(ct, name, me, asker))
        return me, ct, c, w.tag(s.get(("ans", name, me, asker)), "answer", name, me, asker, (H(ek) if s.keeps("open request") else b"", ct, c))

    @step("line", "ct", "c", "tag", "name?")
    def unlock(s, line, ct, c, tag, name=None):
        w, d, me, asks = s.net, s.get("desc"), s.get("me"), s.mem.get("asks")
        if not asks or line not in s.peers(d) or len(c) != 66:
            raise Refused("order")
        ask = asks[-1]
        name = ask["name"] if s.keeps("one name") or name is None else name
        part = w.open(w.decaps(ask["dk"], ct), c, *w.pad(ct, name, line, me))
        got = ask["got"] if s.keeps("count on the request") else [x for a in asks for x in a["got"]]
        s.need(answer_tag=lambda: tag == w.tag(s.get(("ans", name, line, me)), "answer", name, line, me, (H(ask["ek"]) if s.keeps("open request") else b"", ct, c)),
               part_hash=lambda: H("part", me, line, part) == s.get(("hash", s.by(name), line)), distinct_parts=line not in dict(got))
        got = got + [(line, part)]
        ask["got"].append((line, part))
        if len(got) < d["f0"] + d["g2"]:
            return False
        s.mem = dict(wk=at_zero({s.point(j): y for j, y in got}), until=(ask["at"] if s.keeps("lease from request") else s.clock()) + d["lease"])
        if s.peek("dk") is None:      # a false wk opens nothing
            s.mem = {}
        return bool(s.mem)

    @step("order", "sig")
    def trigger(s, order, sig):
        if not s.net.valid(s.net.gvk, sig, "report", order) or order <= s.get("order"):
            raise Refused("Table A")
        s.erase()
        return s.out


class Op(Party):
    """An operator. Its ledger holds what was named, the birth at its own machine with its time, and the description with the time of its entry. Its clock has the fastest rate."""

    def __init__(s, w, terms, first):
        super().__init__(w, "operator")
        s.terms, s.first, s.got, s.last, s.born = terms, first, set(), None, w.now

    @step("desc")
    def confirm(s, desc):
        same = lambda *x: all(desc[k] == s.terms[k] for k in x)
        s.need(named_f0=same("f0"), named_g2=same("g2"), named_times=same("lease", "first"), first_at_the_operator=desc["first"] == s.first)
        s.desc, s.named = desc, s.net.now
        return True

    @step("string")
    def receipt(s, string):
        d = s.desc
        s.got |= {j for j, (_, h) in enumerate(d["lines"]) if string and h == H(string)}
        s.last = s.net.now if s.last is None and len(s.got) >= len(d["lines"]) - d["g2"] else s.last

    @step("time?")
    def close(s, time=None):
        slow, born, d = SLOW if s.keeps("ratio of rates") else 1, s.named if s.keeps("after naming") else s.born, s.desc if s.keeps("times of the description") else s.terms
        now = s.net.now if s.keeps("own clock") or time is None else time
        if s.last is None:
            raise Refused("receipts")
        s.need(wait_lease=now >= s.last + slow * d["lease"], wait_first=now >= born + slow * d["first"])
        return True


class Com:
    """A committee. The first f0 lines may be read in the window, and the last g2 lines are late, on the slowest clock. L is the first late line."""

    def __init__(K, w, size, delay=0, long=FIRST, g2=None, shown={}):
        K.w, (K.N, K.f0, K.g2) = w, size
        K.all, K.T, K.count = list(range(1, K.N + 1)), K.f0 + 1, K.f0 + K.g2
        K.X, K.late = K.all[:K.f0], K.all[K.N - K.g2:]
        K.L, K.rest, K.reads, K.closed, K.echo, lines, ops = K.late[0], K.all[K.f0:K.N - K.g2], set(), False, {}, [], []
        terms = dict(f0=K.f0, g2=K.g2 if g2 is None else g2, g1=1, lease=LEASE, first=FIRST, order=5)
        K.m = {j: Mach(w, j, Fraction(1, SLOW) if j in K.late else 1) for j in K.all}
        for j in K.all:
            j == K.L and w.tick(delay)
            lines.append(K.m[j].birth(first=long if j == K.L else FIRST)), ops.append(Op(w, terms, long if j == K.L else FIRST))
        K.desc, K.op = w.show(dict(terms, lines=lines, **shown)), ops[0]
        K.confirmed = all([o.confirm(desc=K.desc) for o in ops])
        K.confirmed and [m.take(desc=K.desc) for m in K.m.values()]

    def run(K, run, to=None, alter=False, **more):
        """The run of the design. Gives the name."""
        w = K.w
        if not K.confirmed:
            return None
        poly = w.poly(K.f0)
        share = w.show({j: (ct, w.seal(ss, ev(poly, j), "share")) for j in K.all for ct, ss in [w.encaps(K.desc["lines"][j - 1][0], w.rng.bytes(32))]})
        cts = w.show({j: m.hello(run=run) for j, m in K.m.items()})
        if None in cts.values():
            return None
        parts = w.show({j: m.parts(cts={i: cts[i][j] for i in K.all if i != j}, **more) for j, m in K.m.items()})
        flip = lambda c, e, t: (c[:-1] + bytes([c[-1] ^ 1]), e, t) if alter else (c, e, t)
        name = H("name", K.desc, run)
        K.echo[name] = {j for j in to or K.all if K.m[j].store(share=share[j], parts={i: flip(*parts[i][j]) for i in K.all if i != j})}
        return name

    def read(K, *lines):
        for j in lines:
            K.closed or K.reads.add(j)
            assert len(K.reads) <= K.f0
            K.m[j].read()

    def tags(K, name, j, ch, peers): return [(i, t) for i in peers if i != j for t in [ch and K.w.show(K.m[i].grant(name=name, asker=j, challenge=ch))] if t]
    def renew(K, name, j, peers=None): return K.m[j].lease(tags=K.tags(name, j, K.w.show(K.m[j].ask(name=name)), peers or K.all))
    def answers(K, name, j, req, peers): return [a for i in peers if i != j and req for a in [K.w.show(K.m[i].answer(name=name, asker=j, ek=req[0], tag=req[1][i]))] if a]
    def give(K, j, answers, **more): return any([K.m[j].unlock(line=i, ct=ct, c=c, tag=t, **more) for i, ct, c, t in answers])
    def unlock(K, name, j, peers=None): return K.give(j, K.answers(name, j, K.w.show(K.m[j].want(name=name)), peers or K.all))

    def serve(K, name, until):
        while K.w.now < until:
            [K.renew(name, j) for j in K.all]
            K.w.tick(5)
        [K.renew(name, j) for j in K.all]

    def retire(K, to=None):
        """A higher trigger reaches these places. Read places give their receipts and stay."""
        w = K.w
        for j in K.rest if to is None else to:
            K.op.receipt(string=w.show(K.m[j].trigger(order=9, sig=w.sign(w.gsk, "report", 9))))
        [K.op.receipt(string=w.use(K.m[j].peek("receipt"))) for j in K.reads]

    def end(K, act=None, **more):
        """Waits for the close of the window, reads all machines and gives True if the key shows."""
        for _ in range(300):
            if K.op.close(**more):
                K.closed = True
                K.read(*K.all)
                return K.w.fixes() > 0
            act and act()
            K.w.tick(1)

    def signers(K, lines, noise=None):
        """After an outage an honest network serves these places, in three tries. noise is what a cheater sends around each true answer. Gives the most that load one name."""
        for j in lines * 3:
            for name in K.m[j].names():
                req = K.w.show(K.m[j].want(name=name))
                for a in K.answers(name, j, req, lines):
                    noise and noise(j, name, req)
                    K.give(j, [a])
        return max((sum(bool(K.m[j].session(name=name)) for j in lines) for name in K.echo), default=0)

    def lost(K, lines, noise=None): return any(len(e) == K.N for e in K.echo.values()) and K.signers(lines, noise) < K.T
    def cut(K): [m.start() for m in K.m.values()]


def ready(w, size, **more):
    K = Com(w, size)
    R = K.run(b"1", **more)
    K.serve(R, 70), K.read(*K.X)
    return K, R, K.m[K.L], K.X + K.late


def plain(w, size, how=None):
    """The late places get all true tags that are left. L runs a session, or has unlocked once in the window, or holds two names."""
    K, R, L, near = ready(w, size, **(dict(degree=size[1] + size[2] - 2) if how == "degree" else {}))
    if how == "two":
        K.run(b"2"), K.read(*K.X)
    if how == "asked":
        L.start(), K.unlock(R, K.L)
    L.session(name=R), K.retire()
    return K.end(lambda: [K.renew(R, j, near) for j in K.late], **(dict(time=10 ** 6) if how == "clock" else {}))


def printed(w, size, how):
    """Whoever assembles the description prints other values than the operators named."""
    K = Com(w, size, shown=dict(f0=dict(f0=size[1] - 1), g2=dict(g2=size[2] - 1), lease=dict(lease=3 * LEASE))[how])
    R = K.run(b"1")
    if not R:
        return False
    K.serve(R, 70), K.read(*K.X), K.retire()
    return K.end() is (None if how == "g2" else True)


def joined(w, size):
    """L asks in the window, and one honest peer answers. It asks again after all honest peers have erased."""
    K, R, L, near = ready(w, size)
    L.start()
    K.give(K.L, K.answers(R, K.L, w.show(L.want(name=R)), K.rest[:1]))
    K.retire()
    t = w.now
    return K.end(lambda: w.now == t + SLOW * LEASE - 2 and K.give(K.L, K.answers(R, K.L, w.show(L.want(name=R)), near)))


def copied(w, size):
    """A read place asks for its own part, under a key of the adversary and under the one-time key of L."""
    K, R, L, near = ready(w, size)
    L.start()
    req, x, (dk, ek) = w.show(L.want(name=R)), K.X[0], w.pair("kem")
    K.answers(R, K.L, req, K.rest), w.tell(dk)
    [w.show(K.m[j].answer(name=R, asker=x, ek=e, tag=w.tag(w.use(K.m[x].get(("req", R, x, j))), "ask", R, x, j, H(e)))) for j in K.rest for e in (ek, req[0])]
    K.retire()
    return K.end()


def leased(w, size, how):
    """The network tries to keep the lease of L alive after its peers have erased."""
    K, R, L, near = ready(w, size)
    old = w.show(L.ask(name=R))
    held, ahead = K.tags(R, K.L, old, K.all), {ch: K.tags(R, K.L, ch, K.all) for n in range(80) for ch in [H("challenge", n)]} if how == "ahead" else {}
    how == "long" and L.lease(tags=held, length=1000)
    K.retire()
    t = w.now

    def act():
        if how == "hold":
            return w.now == t + SLOW * LEASE - 1 and L.lease(tags=held)
        ch = w.show(L.ask(name=R))
        true = K.tags(R, K.L, ch, near)
        if ch:
            L.lease(**dict(ahead=dict(tags=ahead.get(ch, true)), old=dict(tags=held), named=dict(tags=held, challenge=old), junk=dict(tags=[(j, w.rng.bytes(32)) for j in K.all if j != K.L]), again=dict(tags=true[:1] * K.count),
                           count=dict(tags=true, count=len(true)), long=dict(tags=true, length=1000), mirror=dict(tags=[(j, L.grant(name=R, asker=j, challenge=ch)) for j in K.all if j != K.L]))[how])
    return K.end(act)


def asked(w, size, how):
    """L is locked and asks for parts in the window. Answers are recorded, held back, given in part or drawn again."""
    K, R, L, near = ready(w, size)
    L.start()
    req = w.show(L.want(name=R))
    how == "weak" and w.weak.add(req[0])
    got = [K.answers(R, K.L, req, K.rest) for _ in range(1500 if how == "weak" else 1)][0] + K.answers(R, K.L, req, near)
    how == "part" and K.give(K.L, got[:1])
    K.retire()
    t = w.now
    return K.end(lambda: how == "hold" and w.now == t + SLOW * LEASE - 1 and K.give(K.L, got))


def stolen(w, size, how):
    """The adversary asks the peers for the parts of L under a key of its own."""
    K, R, L, near = ready(w, size)
    (dk, ek), x = w.pair("kem"), K.X[0]
    w.tell(dk)
    if how == "swap":
        L.start()
        true = w.show(L.want(name=R))[1]
    for j in K.rest:
        as_ = lambda a, key: w.tag(w.use(key), "ask", R, a, j, H(ek))
        msg = dict(junk=lambda: dict(asker=K.L, tag=w.rng.bytes(32)), swap=lambda: dict(asker=K.L, tag=true[j]), owner=lambda: dict(asker=x, tag=as_(x, K.m[x].get(("req", R, x, j))), owner=K.L),
                   shared=lambda: dict(asker=K.L, tag=as_(K.L, K.m[x].get(("req", R, K.L, x)))), grant=lambda: dict(asker=K.L, tag=L.grant(name=R, asker=j, challenge=H(ek))))[how]()
        w.show(K.m[j].answer(name=R, ek=ek, **msg))
    K.retire()
    return K.end()


def unstored(w, size, how):
    """L joins the run and never gets its last message. The committee is given up on a higher trigger."""
    K = Com(w, size, delay=20 * (how == "born"), long=100 if how == "long" else FIRST)
    R = K.run(b"1", [j for j in K.all if j != K.L])
    if not K.confirmed:
        return False
    K.read(*K.X)
    how == "start" and K.m[K.L].start()
    K.retire()
    return K.end()


def outage(w, size, how=None):
    """All places have echoed, and all lose power. Line 1 is read or fails, and the others try to unlock."""
    K = Com(w, size, g2=size[0] - 1 - size[1] if how == "range" else None)
    R, sound = K.run(b"1", alter=how == "alter"), K.all[1:]
    if how != "cut":
        w.tick(1)
    if how in ("retry", "name"):
        S = K.run(b"2", K.all[:K.N // 2] if how == "retry" else None)
        w.tick(1)
    K.read(1), K.cut()
    old = {j: K.answers(R, j, w.show(K.m[j].want(name=R)), sound) for j in sound}

    def noise(j, name, req):
        other = dict(name=S if name == R else R) if how == "name" else {}
        at = other.get("name", name)
        ct, ss = w.encaps(req[0], w.rng.bytes(32))
        c = w.seal(ss, byt(7) if how in ("false", "junk") else w.use(K.m[1].get(("part", at, j))), *w.pad(ct, at, 1, j))
        key = w.rng.bytes(32) if how == "junk" else w.use(K.m[1].get(("ans", at, 1, j)))
        if how == "session":
            K.m[j].session(name=name)
        else:
            K.give(j, old[j] if how == "old" else [(1, ct, c, w.tag(key, "answer", at, 1, j, (H(req[0]), ct, c)))] * (K.count if how == "again" else 1), **other)
    return K.lost(sound, noise if how in ("false", "again", "name", "junk", "old", "session") else None)


def stuck(w, size):
    """All places lock, and then all get the higher trigger. Gives True if the window does not close."""
    K = Com(w, size)
    K.run(b"1"), w.tick(1), K.cut(), K.retire(K.all)
    return K.end() is None


def honest(w, size, how):
    K = Com(w, size)
    R = K.run(b"1")
    ok = len(K.echo[R]) == K.N
    if how == "retry":
        S = K.run(b"2", K.all[:2])
        ok = ok and K.echo[S] == {1, 2}
    K.serve(R, 70)
    ok = ok and all(m.session(name=R) for m in K.m.values())
    if how == "outage":
        w.tick(SLOW * LEASE)
        ok = ok and not any("wk" in m.mem or m.session(name=R) for m in K.m.values())
    else:
        K.cut()
    up = K.all[K.N - 1 - K.count:]
    ok = ok and K.signers(up) == len(up) and K.renew(R, K.L, up)
    K.read(*K.X), K.retire()
    return ok and K.end() is False and not any("wk" in K.m[j].mem for j in K.late) and not K.unlock(R, K.L) and all(K.m[j].slot is None for j in K.rest)


SEEN = dict(lease=0, parts=0, names=0, closed=0, outage=0)


def walk(w, size, steps=150):
    """Random acts of the network, restarts, retries and reads within f0. Gives True if the key shows after the close, or if a whole name is lost while no trigger came."""
    K, rng = Com(w, size), w.rng
    names, seen, some = [K.run(b"1")], [], lambda: [j for j in K.all if rng.random() < .6]
    retire = rng.random() < .7
    for t in range(steps):
        a, j, R = int(rng.integers(10)), int(rng.choice(K.all)), names[int(rng.integers(len(names)))]
        if a < 2:
            w.tick(int(rng.integers(1, 8)))
        elif a < 4:
            seen.append(("lease", j, K.tags(R, j, w.show(K.m[j].ask(name=R)), some())))
        elif a < 6:
            seen.append(("parts", j, K.answers(R, j, w.show(K.m[j].want(name=R)), some())))
        elif a < 8 and seen:
            kind, j, got = seen[-1 - int(rng.integers(min(len(seen), 4)))]
            SEEN[kind] += bool(K.m[j].lease(tags=got) if kind == "lease" else K.give(j, got[:int(rng.integers(len(got) + 1))]))
            K.m[j].session(name=R)
        elif a == 8 and rng.random() < .3:
            K.m[j].start()
        elif a == 8:
            [K.unlock(R, i) or K.renew(R, i) for i in some()]
        elif a == 9 and j in K.X:
            K.read(j)
        elif a == 9 and len(names) < 3 and all("wk" in m.mem for m in K.m.values()):
            names.append(K.run(bytes([t]), some() or None))
        if retire and t == steps - 12:
            K.read(*K.X), K.retire(K.rest + [x for x in K.late[1:] if rng.random() < .3])
    SEEN["names"] += len(names) - 1
    if retire:
        out = K.end()
        SEEN["closed"] += out is not None
        return bool(out)
    SEEN["outage"] += 1
    K.cut()
    return K.lost(K.all[K.N - 1 - K.count:])


class Log(Store):
    """The steps of Table C, for a machine or a node of the log. What lies outside all slots is in s.kept."""

    def __init__(s, w, name):
        super().__init__(w, name)
        s.kept = {}

    def text(s, label, trig): return (label if s.keeps("word label") else None, trig[0] if s.keeps("word list") else None, trig[2] if s.keeps("word name") else None, trig[3] if s.keeps("word hash") else None)
    def timer(s): [s.put(label, v) for label, v in s.mem.pop("later", [])]

    @step("order", "kept", "key")
    def birth(s, order, kept, key):
        """kept stands for the design: it says whether the log keeps the data. A place of the first committee has no key."""
        s.slot = s.fresh()
        (dk, ek), (sk, vk) = s.net.pair("kem"), s.net.pair("sig")
        s.put("dk", dk), s.put("sk", sk), s.put("line", (ek, vk)), s.put("kept", kept)
        s.keeps("order from birth") and s.put("order", order)
        key and s.keeps("key from birth") and s.put("key", key)
        return True

    @step("cut")
    def show(s, cut):
        """The keys leave. cut is a crash at the first write or message of this step."""
        if s.keeps("note before the keys"):
            if cut:
                return None
            s.put("shown", True)
        cut or s.put("shown", True)
        return s.get("line")

    @step("desc", "key")
    def told(s, desc, key):
        s.peek("order") is None and s.put("order", desc["order"])
        key and s.peek("key") is None and s.put("key", key)
        s.put("desc", desc)
        return True

    @step("key")
    def bind(s, key):
        s.need(bind_once=s.peek("key") is None)
        if s.peek("note"):      # a place that has stored a share is a place of its key and of no other
            raise Refused("Table A")
        s.keeps("bind") and s.put("key", key)
        return True

    @step()
    def give_up(s):
        s.need(keys_shown=not s.peek("shown"))
        if s.peek("note"):
            raise Refused("Table A")
        s.erase()

    def enough(s, trig, desc, words, count, lines):
        lines = desc["lines"] if s.keeps("word lines") or lines is None else lines
        count = desc["f"] + 1 if s.keeps("word count") or count is None else count
        s.need(lines_in_range=all(1 <= j <= len(lines) for j, _ in words), word_signed=lambda: all(s.net.valid(lines[j - 1][1], x, *s.text("kept", trig)) for j, x in words), distinct_words=len({j for j, _ in words}) == len(words))
        return len(words) >= count

    @step("trig", "sig", "desc", "data", "words", "count?", "lines?")
    def take(s, trig, sig, desc, data, words, count=None, lines=None):
        """trig holds the hash of the description, the order, the name, the hash of the data and the key."""
        if not s.net.valid(trig[4], sig, "final", trig) or H(desc) != trig[0]:
            raise Refused("base")
        if s.slot is None or s.peek("key") != trig[4]:
            raise Refused("no place of this key")
        if s.peek("order", trig[1]) < trig[1]:
            s.keeps("form from birth") or s.get("desc")
            kept = s.get("kept") if s.keeps("keeper from birth") else desc["kept"]
            if not kept and data and (H(data) == trig[3] or not s.keeps("old hash")):
                s.put(("data", trig[2]), data)
            if not kept and not s.enough(trig, desc, words, count, lines) and (s.keeps("each lower place") or s.get("order") == desc["source"]):
                s.need(erase_on_words=False)
                s.kept[trig[2]] = (trig, desc, data)      # the form that keeps a copy beside the erased place
            s.erase()
        elif s.get("line") in desc["lines"]:
            s.need(own_order=s.peek("order", trig[1]) == trig[1])
            s.put(("trig", trig[2]), (trig, desc))
        return True

    @step("name", "data")
    def keep(s, name, data):
        trig, desc = s.get(("trig", name))
        if sorted(data) != list(range(1, len(desc["lines"]) + 1)):
            raise Refused("form")
        s.need(new_hash=H(data) == trig[3])
        if s.keeps("write first"):
            s.put(("data", name), data)
        else:
            s.mem["later"] = [(("data", name), data)]
        return s.net.sign(s.get("sk"), *s.text("kept", trig))

    @step("name")
    def vote(s, name):
        """A signature of the base on the same fields, which needs no data."""
        return s.net.sign(s.get("sk"), *s.text("vote", s.get(("trig", name))[0]))

    @step("name")
    def share(s, name):
        j = s.get(("trig", name))[1]["lines"].index(s.get("line")) + 1
        ct, c = s.get(("data", name))[j]
        v = s.net.open(s.net.decaps(s.get("dk"), ct), c, "share")
        if v != s.net.true[name][j]:
            raise Refused("base")
        s.put(("share", name), v), s.put("note", True)
        s.keeps("keeps data") or s.cur.pop(("data", name))
        return True

    @step("name")
    def give(s, name): return s.kept[name][2] if name in s.kept else s.get(("data", name))

    @step("trig", "sig", "desc", "data")
    def enter(s, trig, sig, desc, data):
        """At a node."""
        s.need(node_tests=lambda: s.net.valid(s.net.gvk, sig, "final", trig) and H(desc) == trig[0] and H(data) == trig[3])
        s.kept[trig[2]] = (trig, desc, data)
        return True

    @step("name", "words", "count?", "lines?")
    def forget(s, name, words, count=None, lines=None):
        if name not in s.kept:
            raise Refused("not held")
        trig, desc, _ = s.kept[name]
        if not s.enough(trig, desc, words, count, lines):
            raise Refused("few")
        del s.kept[name]
        return True


class LogOp(Party):
    """An operator on a log. Its ledger holds the bound that was named and the birth at its own machine. By Table B this machine stores the description before the confirmation leaves."""

    def __init__(s, w, f, order, line, machine, key):
        super().__init__(w, "operator")
        s.f, s.order, s.line, s.machine, s.key = f, order, line, machine, key

    @step("desc")
    def confirm(s, desc):
        s.need(order_shown=desc["order"] == s.order, named_f=desc["f"] == s.f)
        if s.line not in desc["lines"]:
            raise Refused("Table B")
        s.keeps("told first") and s.machine.told(desc=desc, key=s.key)
        return True


class Chain:
    """N = 3f + 1 old machines, a node and a new list whose first f places cheat. T = 2f + 1."""

    def __init__(C, w, f, kept, born=7, **more):
        C.w, C.f, C.N, C.ops, w.true = w, f, 3 * f + 1, {}, {}
        C.old, C.node = [Log(w, ("old", j)) for j in range(C.N)], Log(w, "node")
        [(m.birth(order=5, kept=more.get("old", kept), key=w.gvk), m.show(cut=False), m.told(desc=dict(order=5), key=w.gvk)) for m in C.old]
        C.new, C.desc = C.listed(7, kept, born, **more)
        C.bad, C.good = list(C.new)[:f], list(C.new)[f:]
        [C.new[j].read() for j in C.bad]

    def listed(C, order, kept, born=None, first=False, cut=False, bound=None, old=None):
        new = {j: Log(C.w, (order, j)) for j in range(1, C.N + 1)}
        [m.birth(order=born or order, kept=kept, key=None if first else C.w.gvk) for m in new.values()]
        lines = [m.show(cut=cut and j == C.N) or m.show(cut=False) for j, m in new.items()]
        C.ops[order] = [LogOp(C.w, C.f, born or order, x, m, None if first else C.w.gvk) for x, m in zip(lines, new.values())]
        return new, C.w.show(dict(lines=lines, order=order, source=5, f=C.f if bound is None else bound, kept=kept))

    def output(C, new, desc, name, false=()):
        """The run of the design, once all operators have confirmed. Its output is public."""
        w = C.w
        if not all([o.confirm(desc=desc) for o in C.ops[desc["order"]]]):
            return None
        poly = w.poly(2 * C.f)
        w.true[name] = {j: ev(poly, j) for j in new}
        data = w.show({j: (ct, w.seal(ss, w.true[name][j] + (j in false), "share")) for j in new for ct, ss in [w.encaps(desc["lines"][j - 1][0], w.rng.bytes(32))]})
        trig = (H(desc), desc["order"], name, H(data), w.gvk)
        out = dict(trig=trig, sig=w.sign(w.gsk, "final", trig), desc=desc, data=data)
        desc["kept"] and C.old[0].peek("kept", True) and C.node.enter(**out)
        return out | dict(words=[])

    def junk(C, out): return {j: (C.w.rng.bytes(32), Lin(j)) for j in out["data"]}
    def forget(C, out, words, **more): return [m.take(**out | dict(words=words) | more) for m in C.old] + [C.node.forget(name=out["trig"][2], words=words, **more)]
    def false(C, out, lines): return [(j, C.w.sign(C.w.use(C.new[j].get("sk")), *C.node.text("kept", out["trig"]))) for j in lines]

    def holders(C, outs):
        """An honest network serves the sound places from all sound holders. Time passes, so a late write lands unless a cut came first. Gives the most that take a true share under one name."""
        for out in outs:
            name = out["trig"][2]
            for p in (C.new[j] for j in C.good):
                C.w.tick(1)
                p.peek("key") and p.told(desc=C.desc, key=C.w.gvk), p.take(**out | dict(data=None))
                any(d and p.keep(name=name, data=d) for m in C.old + [C.node] + [C.new[j] for j in C.good] for d in [m.give(name=name)])
                C.w.tick(1)
        return max(sum(bool(C.new[j].share(name=out["trig"][2])) or C.new[j].peek(("share", out["trig"][2])) is not None for j in C.good) for out in outs)

    def lost(C, *outs): return all(m.slot is None for m in C.old) and C.holders(outs) < 2 * C.f + 1


def moved(w, f, kept, how):
    """A final output installs the new list, the old machines erase, and the network tries to have its data or the keys of its places dropped."""
    C = Chain(w, f, kept, 5 if how == "order" else 7, **dict(note=dict(cut=True), low=dict(bound=f - 1), keeper=dict(old=False)).get(how, {}))
    out = C.output(C.new, C.desc, b"R")
    if not out:
        return False
    [m.take(**out | (dict(data=None) if how == "keeper" else {})) for m in C.old]
    one, outs = C.good[:1], [out]
    [C.new[j].take(**out) for j in C.good]
    if how == "seized":
        [m.kept.clear() for m in C.old if m.slot is None]
    elif how == "low":
        C.forget(out, C.false(out, C.bad))
    elif how == "stale":      # false data follow the true ones. Gives True if the new places get no shares.
        [m.take(**out | dict(data=C.junk(out))) for m in C.old]
        return C.holders(outs) < 2 * f + 1
    elif how == "node":
        own = [w.pair("sig") for _ in C.new]
        desc = dict(out["desc"], lines=[(w.pair("kem")[1], vk) for _, vk in own])
        trig = (H(desc),) + out["trig"][1:]
        C.node.enter(trig=trig, sig=out["sig"], desc=desc, data=out["data"])
        C.node.forget(name=b"R", words=[(j, w.sign(sk, *C.node.text("kept", trig))) for j, (sk, _) in enumerate(own, 1)])
    elif how == "rebind":      # operators slip: a late place, which has no share yet, is bound to a key of the adversary
        C.forget(out, [(j, C.new[j].keep(name=b"R", data=out["data"])) for j in C.good]), [C.new[j].share(name=b"R") for j in C.good[:-1]]
        sk, vk = w.pair("sig")
        trig = (H(out["desc"]), 99, b"Z", H(0), vk)
        [(C.new[j].bind(key=vk), C.new[j].take(trig=trig, sig=w.sign(sk, "final", trig), desc=out["desc"], data=None, words=[])) for j in C.good[-1:]]
    elif how in ("give up", "order", "note"):
        [C.new[j].give_up() for j in C.good[-1:]]
        C.forget(out, C.false(out, C.bad) + [(j, x) for j in one for x in [C.new[j].keep(name=b"R", data=out["data"])] if x])
    elif how in ("junk", "cut", "uncut", "taken"):
        words = [(j, C.new[j].keep(name=b"R", data=C.junk(out) if how == "junk" else out["data"])) for j in one]
        how == "cut" and [C.new[j].mem.clear() for j in one]
        how == "taken" and [C.new[j].share(name=b"R") for j in one]
        C.forget(out, C.false(out, C.bad) + [x for x in words if x[1]])
    elif how == "vote":
        C.forget(out, C.false(out, C.bad) + [(j, C.new[j].vote(name=b"R")) for j in one])
    elif how in ("other", "torn"):      # a second final output on the same list; a torn one holds a false share, which the base excludes
        outs.append(C.output(C.new, C.desc, b"S", C.good[-1:] if how == "torn" else ()))
        [C.new[j].take(**outs[1]) for j in one]
        word = [(j, C.new[j].keep(name=b"S", data=outs[1]["data"])) for j in one]
        [C.forget(o, C.false(o, C.bad) + word) for o in outs]
    elif how == "unsigned":
        C.forget(out, [(j, w.rng.bytes(32)) for j in C.good])
    elif how == "again":
        C.forget(out, C.false(out, C.bad[:1] * (f + 1)))
    elif how == "range":
        C.forget(out, [(j - k, x) for j, x in C.false(out, C.bad) for k in (0, C.N)])
    elif how == "count":
        C.forget(out, C.false(out, C.bad), count=f)
    elif how == "lines":
        own = [w.pair("sig") for _ in C.new]
        C.forget(out, [(j, w.sign(sk, *C.node.text("kept", out["trig"]))) for j, (sk, _) in enumerate(own, 1)], lines=[(w.pair("kem")[1], vk) for _, vk in own])
    return C.lost(*outs)


def fork(w, f, kept):
    """The old list makes outputs toward lists of order 7 and 8. The first gets its words. Then the second becomes final, and the network keeps its data."""
    C = Chain(w, f, kept)
    new, desc = C.listed(8, kept)
    R, S = C.output(C.new, C.desc, b"R"), C.output(new, desc, b"S")
    [m.take(**R) for m in C.old + list(C.new.values())]
    C.forget(R, [(j, m.keep(name=b"R", data=R["data"])) for j, m in C.new.items()]), C.holders([R])
    [m.take(**S | dict(data=None)) for m in C.old + list(C.new.values()) + list(new.values())]
    return C.lost(R)


def copy(w, f, kept):
    """A cheater lists the keys of a sound place of the list of order 7 as its own in a list of order 6. This place is asked to keep the data of the lower output, and the network carries its word to the higher one. The two outputs bear two names."""
    C = Chain(w, f, kept)
    low, desc = C.listed(6, kept)
    j = C.good[0]
    desc["lines"][0] = C.ops[6][0].line = C.desc["lines"][j - 1]
    S = C.output(low, desc, b"S")
    C.new[j].take(**S)
    word = C.new[j].keep(name=b"S", data=S["data"])
    [(m.told(desc=desc, key=w.gvk), m.take(**S), m.keep(name=b"S", data=S["data"])) for m in list(low.values())[1:]]
    R = C.output(C.new, C.desc, b"R")
    words = C.false(R, C.bad) + [(j, word)]
    [m.take(**R) for m in C.old + list(low.values())]
    C.forget(R, words), [m.take(**R | dict(words=words)) for m in low.values()]
    return all(m.slot is None for m in low.values()) and C.lost(R)


def launch(w, f, kept):
    """The first committee. f sound places are late in its key generation. Gives True if fewer than T sound places get shares."""
    C = Chain(w, f, kept, first=True)
    out = C.output(C.new, C.desc, b"R")
    [C.new[j].told(desc=C.desc, key=w.gvk) for j in C.good[:-f]]
    [C.new[j].bind(key=w.gvk) for j in C.good[-f:]]
    return C.holders([out]) < 2 * f + 1


def unshown(w, f, kept):
    """A place whose keys never left is given up."""
    m = Log(w, "m")
    m.birth(order=7, kept=kept, key=w.gvk), m.show(cut=True), m.give_up()
    return m.slot is None


def untold(w, f, kept, born=7):
    """An output toward a list that is never installed, and that hears nothing but the word of its operators. A higher trigger reaches all machines, and all are read."""
    C = Chain(w, f, kept, born)
    if not C.output(C.new, C.desc, b"R"):
        return False
    new, desc = C.listed(9, kept)
    [m.told(desc=desc, key=w.gvk) for m in new.values()]
    out = C.output(new, desc, b"S")
    out["words"] = [(j, m.keep(name=b"S", data=out["data"])) for j, m in new.items() if m.take(**out)]
    [(m.take(**out), m.read()) for m in C.old + list(C.new.values())]
    return all(m.slot is None for m in C.old) and w.fixes() > 0


def late(w, f, kept):
    """f + 1 sound places keep the data, the old places erase and the node drops its copy, and the others take their shares late."""
    C = Chain(w, f, kept)
    out = C.output(C.new, C.desc, b"R")
    [m.take(**out) for m in C.old + [C.new[j] for j in C.good]]
    live = all((m.slot is None) == kept for m in C.old)
    C.forget(out, [(j, C.new[j].keep(name=b"R", data=C.old[0].give(name=b"R") or C.node.give(name=b"R"))) for j in C.good[:f + 1]])
    return live and not C.node.kept and all(m.slot is None for m in C.old) and C.holders([out]) == 2 * f + 1 and not w.fixes()


bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def each(f, *a): return [lambda w, z=z: f(w, z, *a) for z in SIZES]
def both(f, *a, kept=(False, True)): return [lambda w, z=z, k=k: f(w, z, k, *a) for z in (1, 2) for k in kept]
def olds(how): return both(moved, how, kept=(False,))
def logs(how): return both(moved, how, kept=(True,))


C = (("order from birth, told first", "the order from birth, with the description before the confirmation (Table B): the key shows after a higher trigger", both(untold)),
     ("key from birth, told first", "the key, with this rule of Table B: the same", both(untold)), ("form from birth, told first", "the form from the design, with this rule of Table B: the same", both(untold)),
     ("order shown", "the description shows this order, beside a lower birth (operators slip): lost", logs("order")), ("order shown", "beside a higher birth: shown", both(untold, 20)),
     ("named f", "f as named: lost", both(moved, "low")), ("keeper from birth", "who keeps the data, from the birth (operators slip): lost", logs("keeper")),
     ("bind", "a word binds late places of the first committee: too few shares", both(launch, kept=(True,))), ("bind once", "once, at a late place (operators slip): lost", logs("rebind")),
     ("keys shown", "no giving up once keys are shown: lost", both(moved, "give up")), ("note before the keys", "the note before the keys leave: lost", both(moved, "note")),
     ("node tests", "the tests at a node: lost", logs("node")), ("old hash", "the hash of the data at a lower place: no shares", olds("stale")), ("each lower place", "each lower place waits: lost in a fork", both(fork, kept=(False,))), ("erase on words", "old places erase on signatures, and not beside a copy that they keep: lost", olds("seized")),
     ("new hash", "their hash at a new place: lost", both(moved, "junk")), ("write first", "the write before the word: lost", both(moved, "cut")),
     ("keeps data", "a new place keeps the data: lost", both(moved, "taken")), ("word label", "the label of the word: lost", both(moved, "vote")),
     ("own order, word list, word name, word hash", "the own order at a new place, with both hashes and the name in the word, beside a copy of keys in a lower list: lost", both(copy)),
     ("word signed", "signatures on words: lost", both(moved, "unsigned")), ("distinct words", "distinct lines: lost", both(moved, "again")), ("lines in range", "lines inside the list: lost", both(moved, "range")),
     ("word count", "the count from the description: lost", both(moved, "count")),
     ("word lines", "keys from the description: lost", both(moved, "lines")))
D = (("wk in memory", "wk in memory alone: shown", each(plain)), ("under wk", "secrets under wk: shown", each(plain)), ("under slot", "secrets under the slot too: shown", each(plain)),
     ("range", "f0 + g2 below N - g1 (operators slip): lost", each(outage, "range")), ("first at the operator", "the first lease of the birth, at the operator (operators slip): shown", each(unstored, "long")),
     ("named f0", "f0 as named: shown", each(printed, "f0")), ("named g2", "g2 as named: the window stays open", each(printed, "g2")),
     ("named times, times of the description", "lengths as named, with lengths of the description at the close: shown", each(printed, "lease")),
     ("degree", "the degree is formed: shown", each(plain, "degree")), ("point zero", "no part at 0: shown", each(plain)), ("parts hidden", "parts are encrypted: shown", each(plain)),
     ("run keys go", "keys of the run are not kept under the slot alone: shown", each(plain)), ("part tag", "the tag on a part: lost", each(outage, "alter")),
     ("parts before echo", "parts before the echo: lost", each(outage, "cut")), ("by name", "parts by name: lost", each(outage, "retry")),
     ("slot parts", "parts under the slot alone: lost", each(outage)), ("slot hashes", "hashes: lost", each(outage)), ("slot coins", "the key for coins: lost", each(outage)), ("slot keys", "keys of tags: lost", each(outage)),
     ("slot receipt", "the receipt: the window stays open", each(stuck)), ("slot heads", "what step 4 reads: the window stays open", each(stuck)),
     ("by pair", "keys by pair: shown", each(stolen, "shared")), ("ordered pair, lines", "ordered pairs and both lines in a tag: shown", each(leased, "mirror")),
     ("two uses, label", "two uses and the label, where a request is tagged by the hash of its key: shown", each(stolen, "grant")),
     ("fresh challenge", "a fresh challenge: shown", each(leased, "ahead")), ("covers challenge", "the tag covers it: shown", each(leased, "old")),
     ("lease tag", "tags for a lease: shown", each(leased, "junk")), ("distinct tags", "distinct peers: shown", each(leased, "again")), ("open challenge", "the own open challenge: shown", each(leased, "named")),
     ("lease count", "the count is formed: shown", each(leased, "count")), ("lease length", "the length is formed: shown", each(leased, "long")), ("time of draw", "the lease runs from the draw: shown", each(leased, "hold")),
     ("lock", "the lock: shown", each(plain)), ("lock ends sessions", "it ends sessions: shown", each(plain)), ("refusal changes nothing", "a refused step changes nothing: no unlock", each(outage, "session")),
     ("one request, count on the request", "one open request, with the count on it: shown", each(joined)), ("asker in coins, lines in the pad", "the asker in the coins, with both lines in the pad: shown", each(copied)),
     ("fresh key", "a fresh one-time key: shown", each(plain, "asked")), ("key dies", "its secret is erased: shown", each(asked, None)), ("parts die", "opened parts are erased: shown", each(asked, "part")),
     ("request tag", "the tag on a request: shown", each(stolen, "junk")), ("covers key", "it covers the key: shown", each(stolen, "swap")), ("one part", "the part of the asker: shown", each(stolen, "owner")),
     ("coins of place", "the key for coins goes with the place: shown", each(plain, "asked")), ("derived coins", "coins from the request, beside a weak key: shown", each(asked, "weak")),
     ("part hash", "the hash of a part: no unlock beside a cheater", each(outage, "false")), ("distinct parts", "distinct peers: the same", each(outage, "again")), ("one name", "one name: the same", each(outage, "name")),
     ("lease from request", "the lease runs from the request: shown", each(asked, "hold")), ("ratio of rates", "the ratio of rates: shown", each(plain)), ("own clock", "the own clock: shown", each(plain, "clock")), ("wait lease", "the wait after the last receipt: shown", each(plain)),
     ("wait first", "the wait for first leases: shown", each(unstored, None)), ("after naming", "it runs from the entry of the description: shown", each(unstored, "born")))
IDLE = (("order from birth", "the order from birth alone", both(untold)), ("key from birth", "the key from birth alone", both(untold)), ("form from birth", "the form from birth alone", both(untold)),
        ("told first", "the description before the confirmation alone", both(untold)),
        ("own order", "the own order alone", both(copy)), ("own order, word list", "it and the hash of the list in a word", both(copy)), ("own order, word name", "it and the name", both(moved, "other") + both(copy)),
        ("own order, word hash", "it and the hash of the data", both(moved, "other") + both(copy)), ("own order, word name, word hash", "it, the name and the hash of the data", both(moved, "other") + both(copy)),
        ("own order, word list, word name", "it, the hash of the list and the name", both(copy)), ("own order, word list, word hash", "it and both hashes", both(copy)),
        ("word list, word name, word hash", "all three fields of the word", both(moved, "other") + both(copy)),
        ("fresh poly", "a fresh polynomial", each(plain, "two") + each(outage, "retry") + each(outage, "name")), ("ordered pair", "ordered pairs alone", each(leased, "mirror")), ("lines", "both lines alone", each(leased, "mirror")),
        ("two uses", "two uses alone", each(stolen, "grant")), ("label", "the label alone", each(stolen, "grant")), ("tag name", "the name in a tag", each(plain, "two") + each(outage, "name")),
        ("answer tag", "the tag on an answer", each(outage, "junk")), ("open request", "the request in this tag", each(outage, "old")), ("start erases", "erasure at a start", each(unstored, "start")),
        ("first ends", "erasure at the end of the first lease", each(unstored, None)), ("first from birth", "the first lease of the birth, at the machine", each(unstored, "long")),
        ("named times", "lengths as named alone", each(printed, "lease")), ("times of the description", "lengths of the description alone", each(printed, "lease")),
        ("one request", "one open request alone", each(joined)), ("count on the request", "the count on it alone", each(joined)), ("asker in coins", "the asker in the coins alone", each(copied)), ("lines in the pad", "both lines in the pad alone", each(copied)))

if __name__ == "__main__":
    controls(check, C + D, IDLE, both(late) + both(unshown)[:1] + [p for how in ("outage", "retry", "restart") for p in each(honest, how)], World)
    check("outside the premises: a later final output with a false share loses the key under all rules where old places keep the data, %d of 2" % (n := sum(moved(World(f), f, False, "torn") for f in (1, 2))), n == 2)
    check("with the write after the word and no cut the key stays: %d of 4 lose it, and %d of 4 late runs end well" % (n := sum(p(World(i, ("write first",))) for i, p in enumerate(both(moved, "uncut"))), m := sum(p(World(i, ("write first",))) for i, p in enumerate(both(late)))), n == 0 and m == 4)
    walks = lambda drop, n: sum(walk(World(1000 + i, drop), SIZES[i % 3]) for i in range(n))
    check("walks of 150 acts under all rules: %d of 90 show or lose the key" % (n := walks((), 90)), n == 0)
    check("in them %(lease)d leases and %(parts)d unlocks on messages that were held back, %(names)d retries, %(closed)d closed windows and %(outage)d outages" % SEEN, all(SEEN.values()))
    found = {rule: walks((rule,), 30) for rule in ("key dies", "lock", "wait lease", "ratio of rates", "by name", "parts die", "distinct parts")}
    check("walks with one rule dropped, of 30 each: " + ", ".join("%s %d" % x for x in found.items()), sum(map(bool, found.values())) >= 5)
    print("rows: %d for Table C, %d for Table D, %d idle" % (len(C), len(D), len(IDLE)))
    print("all checks passed" if not bad else "failed: %d" % len(bad))
    sys.exit(bool(bad))
