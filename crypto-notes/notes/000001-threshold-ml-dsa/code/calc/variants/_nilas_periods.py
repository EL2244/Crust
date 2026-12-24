"""Parties for nilas_periods_inputs.py. Each step takes one message and makes the tests of Tables A and B in proofs/nilas.md.

Keys, sessions and signatures are those of Nilas at ML-DSA-65, on rounded normal draws and SHAKE256. Seeds of Commit are public in all runs.
need() and keeps() name a rule that has a row of plays. base() makes a test of specs/nilas.md that has none here.
"""
from functools import reduce
from types import SimpleNamespace as Obj

from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey
from sympy import nextprime

from _inputs_kit import Net, Party, Refused, rising, step, wire
from _one_request_parts import *

VOUCH, CAL, NET, SKEW = b"nilas/vouch", (100, 200, 300, 400, 500), 1, 3
stock = lambda seed: MLDSA65PrivateKey.from_seed_bytes(seed)
public = lambda seed: stock(seed).public_key().public_bytes_raw()


def passes(pk, ctx, m, sig):
    """The verifier of a library."""
    try:
        return MLDSA65PublicKey.from_public_bytes(pk).verify(sig, m, ctx) is None
    except InvalidSignature:
        return False


class Tree:
    """A hash of one ML-DSA-65 key for each period, with seeds from a chain."""
    name, E = "tree", 4

    def keygen(coins, E):
        ks = [flow(32, "first", coins)]
        while len(ks) < E:
            ks.append(flow(32, "next", ks[-1]))
        leaves = tuple(flow(32, "leaf", e, public(flow(32, "seed", k))) for e, k in enumerate(ks))
        return flow(32, "root", leaves), dict(e=0, k=ks[0], leaves=leaves)

    def update(sk, coins): return dict(sk, e=sk["e"] + 1, k=flow(32, "next", sk["k"]))
    def expand(sk): return dict(e=sk["e"], seed=flow(32, "seed", sk["k"]), leaves=sk["leaves"])
    def sign(x, ctx, m, coins): return dict(e=x["e"], pk=public(x["seed"]), leaves=x["leaves"], sig=stock(x["seed"]).sign(m, ctx))

    def verify(vk, e, ctx, m, v):
        return 0 <= e < len(v["leaves"]) and flow(32, "root", v["leaves"]) == vk and v["leaves"][e] == flow(32, "leaf", e, v["pk"]) and passes(v["pk"], ctx, m, v["sig"])


class Links:
    """Each key signs the next one, which Update derives from it, or from coins if it is given some. The signatures are Schnorr's in a small group, so their coins show the key."""
    name, E, n = "links", 4, 2**127 + 6225
    p = 2 * n + 1
    num = lambda *a: int.from_bytes(flow(32, *a), "little") % Links.n
    up = lambda x: pow(4, x, Links.p)

    def mark(x, m, coins):
        k = Links.num("nonce", coins)
        return Links.up(k), (k + Links.num("c", Links.up(k), m) * x) % Links.n

    def good(y, m, sig): return Links.up(sig[1]) == sig[0] * pow(y, Links.num("c", sig[0], m), Links.p) % Links.p
    def keygen(coins, E): return Links.up(Links.num("key", coins)), dict(e=0, x=Links.num("key", coins), chain=())

    def update(sk, coins):
        coins = coins or flow(64, "derived", sk["x"])
        x = Links.num("key", coins)
        return dict(e=sk["e"] + 1, x=x, chain=sk["chain"] + ((Links.up(x), Links.mark(sk["x"], ("link", sk["e"] + 1, Links.up(x)), coins)),))

    def expand(sk): return dict(sk)
    def sign(x, ctx, m, coins): return dict(e=x["e"], chain=x["chain"], sig=Links.mark(x["x"], (ctx, m), coins))

    def verify(vk, e, ctx, m, v):
        for j, (y, sig) in enumerate(v["chain"], 1):
            if not Links.good(vk, ("link", j, y), sig):
                return False
            vk = y
        return len(v["chain"]) == e and Links.good(vk, (ctx, m), v["sig"])


class Hedged(Links):
    """The nonce hashes key, coins and message, so chosen coins give nothing."""
    name = "hedged"
    def sign(x, ctx, m, coins): return Links.sign(x, ctx, m, flow(64, x["x"], coins, ctx, m))


class Keyed(Links):
    """The nonce hashes key and coins. It bears known coins, and not coins that repeat."""
    name = "keyed"
    def sign(x, ctx, m, coins): return Links.sign(x, ctx, m, flow(64, x["x"], coins))


class Once(Tree):
    """Lamport's one-time keys, four for each period, under an index that the signer keeps. Table A bars this scheme."""
    name = "once"
    cut = lambda x: [x[o:o + 16] for o in range(0, len(x), 16)]
    hidden = lambda seed, j: Once.cut(SH(seed + bytes([j]), 8192))
    shown = lambda seed, j: tuple(SH(x, 16) for x in Once.hidden(seed, j))
    places = lambda ctx, m: [2 * b + int(x) for b, x in enumerate(np.unpackbits(np.frombuffer(flow(32, ctx, m), np.uint8)))]

    def keygen(coins, E):
        ks = [flow(32, "first", coins)]
        while len(ks) < E:
            ks.append(flow(32, "next", ks[-1]))
        leaves = tuple(SH(b"".join(Once.shown(flow(32, "seed", k), j)), 32) for k in ks for j in range(4))
        return flow(32, "root", leaves), dict(e=0, k=ks[0], leaves=leaves)

    def sign(x, ctx, m, coins, j=0): return dict(e=x["e"], j=j, leaves=x["leaves"], shown=Once.shown(x["seed"], j), sig=tuple(Once.hidden(x["seed"], j)[o] for o in Once.places(ctx, m)))

    def verify(vk, e, ctx, m, v):
        return (flow(32, "root", v["leaves"]) == vk and 0 <= e < len(v["leaves"]) // 4 and 0 <= v["j"] < 4 and v["leaves"][4 * e + v["j"]] == SH(b"".join(v["shown"]), 32)
                and [SH(x, 16) for x in v["sig"]] == [v["shown"][o] for o in Once.places(ctx, m)])


class Other(Tree):
    """A second suite with keys of the same form."""
    name = "other"
    def verify(vk, e, ctx, m, v): return Tree.verify(vk, e, ctx + b"2", m, v)


class Mirror(Tree):
    """A suite with the same E and keys of the same form, whose leaves stand in the other order."""
    name = "mirror"

    def keygen(coins, E):
        ks = [flow(32, "first", coins)]
        while len(ks) < E:
            ks.append(flow(32, "next", ks[-1]))
        leaves = tuple(flow(32, "leaf", j, public(flow(32, "seed", k))) for j, k in enumerate(reversed(ks)))
        return flow(32, "root", leaves), dict(e=0, k=ks[0], leaves=leaves)

    def verify(vk, e, ctx, m, v): return 0 <= e < Mirror.E and Tree.verify(vk, Mirror.E - 1 - e, ctx, m, v)


class Squares:
    """Update squares the key modulo a number whose factors no party uses, and Verify takes E from the suite."""
    name, E, n = "squares", 4, nextprime(3 << 126) * nextprime(7 << 125)
    num = lambda *a: int.from_bytes(flow(48, *a), "little") % Squares.n
    times = lambda x, vs, e, y, m: reduce(lambda a, j: a * vs[j] % Squares.n, np.flatnonzero(np.unpackbits(np.frombuffer(flow(4, e, y, m), np.uint8))), x)

    def keygen(coins, E):
        sq = tuple(pow(Squares.num("key", coins, j), 2, Squares.n) for j in range(32))
        return tuple(pow(x, 2**E, Squares.n) for x in sq), dict(e=0, sq=sq)

    def update(sk, coins): return dict(e=sk["e"] + 1, sq=tuple(x * x % Squares.n for x in sk["sq"]))
    def expand(sk): return dict(sk)

    def sign(x, ctx, m, coins, E=4):
        r = Squares.num("nonce", coins, ctx, m)
        y = pow(r, 2**(E - x["e"]), Squares.n)
        return dict(e=x["e"], y=y, z=Squares.times(r, x["sq"], x["e"], y, (ctx, m)))

    def verify(vk, e, ctx, m, v, E=4): return 0 <= e < E and 0 < v["y"] < Squares.n and pow(v["z"], 2**(E - e), Squares.n) == Squares.times(v["y"], vk, e, v["y"], (ctx, m))


class Shorter(Squares):
    """The same scheme in a suite for two periods."""
    name, E = "shorter", 2
    def sign(x, ctx, m, coins): return Squares.sign(x, ctx, m, coins, 2)
    def verify(vk, e, ctx, m, v): return Squares.verify(vk, e, ctx, m, v, 2)


SCHEMES = {x.name: x for x in (Tree, Links, Hedged, Keyed, Once, Other, Mirror, Squares, Shorter)}


def ahead(scheme, sk, e):
    while sk["e"] < e:
        sk = scheme.update(sk, None)
    return sk


class Toy(Net):
    """The net, with the true time and a hook at points inside a change."""
    time, hook = CAL[0], None

    def by(n, rule):
        n.met.add(rule)
        return rule not in n.drop


class Crash(Exception):
    pass


def base(ok):
    if not ok:
        raise Refused("base")


def at(cal, d): return max((e for e in range(len(cal) - 1) if cal[e] <= d < cal[e + 1]), default=None)
def lies(cal, terms): return at(cal, terms[0]) if at(cal, terms[0]) == at(cal, terms[1]) else None
def fit(lst, t): return len(t) == 2 and 0 <= t[0] <= t[1] <= lst.last
def statement(lid, S, pk, terms): return flow(64, "stmt", lid, S, pk, terms)
def known(*a): return flow(32, "public", *a)
def out(g, n): return flow(64, "out", g, n)
def stream(seed, lasting, lid, i): return flow(144, "draw-share", seed, lasting, lid, i)
def nonce(seed, hedge, kid, made): return flow(80, "draw-nonce", seed, hedge, kid, made)
def npad(kid, i, op, bw): return flow(64, "nonce", kid, i, op), rng(flow(32, "npad", kid, i, op)).integers(0, 1 << bw, (6, 256))
def row_of(T): return ROWS[min(t for t in ROWS if T <= t)]


def read(p, suite, T, last, cal, keys):
    """A list, as each role reads it."""
    base(suite in SCHEMES and 2 <= T <= len(keys) == len(set(keys)) and len(cal) == SCHEMES[suite].E + 1)
    p.need(rising=rising(cal))
    return Obj(suite=suite, scheme=SCHEMES[suite], T=T, last=last, cal=cal, keys=keys, row=row_of(T), lid=flow(64, "list", suite, T, last, [cal] * p.net.by("calendar in lid"), keys))


def session(lst, kid, S, mu, q, ops):
    """Lines 2 to 4 of Answer."""
    g, bw = exponents(lst.T, "spin", kid, mu, q["salt"], q["F"]), lst.row["bw"]
    pads = [npad(kid, j, op, bw) for j, op in zip(S, ops)]
    base(len(ops) == lst.T and [cm for cm, _ in pads] == list(q["F"]))
    return g, challenge("stock", lst.row, dec((q["total"] - sum(X(e, p) for e, (_, p) in zip(g, pads))) % (1 << bw), bw) % Q, mu)


class Host(Party):
    """A party with its host, its disk and its identity signer. seeds is "fresh", "known" or "later" (secret until the source is read), and renew is "hash" or "draw".
    fault says what a dropped rule leaves: the kind of source that Update reads, a part of a secret, a key that a step holds, or the line of a change that line 1 follows. It also names coins that repeat and a crash after a vouch."""

    def __init__(s, net, i, suite, cal, seeds, renew, corrupt=False, skew=0, fault=None, rate=99):
        super().__init__(net, i, corrupt)
        s.i, s.skew, s.told, s.raw, s.terms, s.cheat, s.fault, s.rate = i, skew, None, None, None, None, fault, rate
        s.disk, s.gen, s.signer, scheme = {}, {}, {}, SCHEMES[suite]      # the signer outlives a crash of the host
        coins, lasting = s.draw("set-up", "set-up source"), s.draw("set-up", "set-up source")
        vk, first = scheme.keygen(coins, len(cal) - 1)
        s.entry, s.first = (vk, suite, cal), first if corrupt else None
        if not s.keeps("set-up coins"):
            s.disk["coins"] = coins
        if not s.keeps("set-up leftovers"):
            s.disk["keys"] = [scheme.expand(ahead(scheme, first, e)) for e in range(len(cal) - 1)]
        s.write(dict(suite=suite, cal=cal, seeds=seeds, renew=renew, vk=vk, e=0, sk=first, lasting=lasting))
        s.start()

    def draw(s, use, forward, secret=None):
        """64 bytes from the source for this use. It hashes its state forward, keeps one state or is public."""
        open_, kept = secret is True or secret and not s.keeps(secret), forward is not True and (forward is None or not s.keeps(forward))
        g, n = s.gen.setdefault(use, (known(use, s.i) if open_ else s.fresh(), 0))
        s.gen[use] = (g, n + 1) if open_ or kept else (flow(32, "step", g), 0)
        if s.corrupt or s.keeps("draw stored") and s.keeps("stored before use"):
            s.disk["gen"] = dict(s.gen)
        if not s.keeps("state replaced"):
            s.disk.setdefault("earlier", []).append(dict(gen={use: (g, n)}))
        return out(g, n)

    def now(s): return s.told or s.net.time + s.skew
    def point(s, name): s.net.hook and s.net.hook(s, name)

    def write(s, rec):
        s.disk["gen"] = dict(s.gen)
        if s.keeps("one record"):
            s.disk["record", rec["e"]] = rec
        else:
            s.disk["record", rec["e"]] = {k: v for k, v in rec.items() if k != "lasting"}
            s.point("key written")
            s.disk["lasting"] = rec["lasting"]

    def start(s):
        s.stop()
        s.up, s.gen = True, dict(s.disk["gen"])
        if s.keeps("coins at start"):
            s.signer.pop("coins", None)
        if s.keeps("signer at start"):
            s.signer = {k: x for k, x in s.signer.items() if k == "coins"}
        if names := sorted(k for k in s.disk if k[0] == "record"):
            s.load(dict(lasting=s.disk.get("lasting")) | s.disk[names[-1]])
            if s.keeps("earlier record"):
                [s.disk.pop(k) for k in names[:-1]]
            if s.keeps("change at start"):
                s.move(True)

    def load(s, rec):
        s.rec, s.scheme = rec, SCHEMES[rec["suite"]]
        s.signer[rec["e"]] = s.scheme.expand(rec["sk"])

    def stop(s): s.up, s.runs, s.junk, s.rec, s.gen, s.allowed, s.names, s.given, s.busy, s.ending, s.inside, s.due, s.going = False, {}, [], None, {}, set(), set(), [], False, False, set(), set(), set()

    def timer(s):
        if s.up and s.keeps("timer") and not ((s.going or s.ending) and s.keeps("no change in an end")):
            s.due = set(s.inside) if s.keeps("waits for a step") else set()      # each step that runs, also one that began in the wait
            s.due or s.move()

    def done(s, who, name):
        """The end of Offer or Finish, the steps that a play can hold."""
        s.inside.discard((who, name))
        if not s.keeps("stored before use"):
            s.disk["gen"] = dict(s.gen)
        s.due and s.timer()
        s.going and s.leave()

    def dates(s):
        """The erasure of a run at its last date, a duty of the base."""
        if s.up and s.keeps("erasure by dates"):
            s.runs = {k: r for k, r in s.runs.items() if r.kid is None or s.now() <= r.opened[2][1]}

    def move(s, start=False):
        while s.rec and not s.corrupt and s.now() >= s.rec["cal"][s.rec["e"] + 1] and s.change() and (start or s.keeps("repeats")):
            pass

    def wipe(s):
        s.allowed = set()
        if not s.keeps("names stay"):
            s.names = set()
        for name, r in list(s.runs.items()):
            if r.kid is None and not s.keeps("offers go"):
                continue
            del s.runs[name]
            s.junk += [dict(kid=r.kid, s=r.s)] * (not s.keeps("shares go")) + [dict(kid=r.kid, hedge=r.hedge)] * (not s.keeps("hedges go"))
            s.junk += [dict(kid=r.kid, y=[x["y"] for x in r.nonces.values()])] * (not s.keeps("nonces go"))

    def forget(s, old, rule):
        if s.keeps("old record"):
            s.disk.pop(("record", old["e"]), None)
        s.point("record gone")
        if s.keeps("copy of the signer"):
            s.signer.pop(old["e"], None)
        s.junk += [dict(lasting=old["lasting"][:63 if s.fault == "part" else 64])] * (not s.keeps(rule))

    def change(s):
        old = s.rec
        if old["e"] + 2 == len(old["cal"]):
            return s.keeps("last change") and s.end()
        s.busy, place = True, 0 if s.keeps("runs first") else s.fault if s.fault in (3, 4) else 2
        line_1 = lambda after: place == after and (s.point("not wiped"), s.wipe(), s.point("wiped"))
        line_1(0)
        coins = None if s.keeps("Update draws nothing") else s.draw("update", s.fault == "fresh" or None, s.fault == "known")
        new = dict(old, e=old["e"] + 1, sk=s.scheme.update(old["sk"], coins))
        if old["seeds"] != "fresh" and s.keeps("lasting moves"):
            new["lasting"] = flow(64, "next", old["lasting"]) if old["renew"] == "hash" else s.draw("lasting", "new lasting forward", "new lasting secret")
            new["lasting"] = new["lasting"] if s.keeps("64 bytes") else new["lasting"][:1] + bytes(63)
        line_1(2)
        s.disk.pop("index", None)
        first = s.keeps("write first")
        s.write(new) if first else s.forget(old, "old lasting")
        line_1(3)
        s.point("between")
        s.forget(old, "old lasting") if first else s.write(new)
        s.load(new)
        line_1(4)
        s.busy = False
        s.going and s.leave()
        return True

    def end(s):
        s.busy = s.ending = True
        s.wipe()
        s.forget(s.rec, "secret at the end")
        s.disk.pop("lasting", None)
        s.rec = None

    def backup(s): return wire({k: v for k, v in s.disk.items() if k != "gen" or not s.keeps("sources out of a backup")})

    def restore(s, backup):
        own = dict(gen=s.disk["gen"])
        s.disk = wire(backup) | own if s.keeps("no source from a backup") else own | wire(backup)
        s.start()

    def leave(s):      # a word of its caller
        s.going = s.inside | ({"change"} if s.busy and s.rec else set()) if s.keeps("end waits") else set()
        if not s.going:
            s.keeps("leave") and s.rec and s.end()
            s.up = False

    def state(s):
        """What Corrupt returns."""
        runs = [dict(kid=r.kid, s=r.s, hedge=r.hedge) for r in s.runs.values()]
        return wire(dict(disk=s.disk, rec=s.rec, signer=s.signer, junk=s.junk, runs=runs, gen=s.gen, sk=s.first))

    def enter(s):
        base(s.up)
        s.keeps("timer") or s.busy or s.move()
        base(s.rec)
        s.need(whole_change=not s.busy, no_start_in_the_wait=not (s.due or s.going))

    def run(s, who, name, *stages):
        s.enter()
        r = s.runs.get((who, name))
        base(r and r.stage in stages)
        return r

    @step("who", "name", "lid", "rho", "now?")
    def offer(s, who, name, lid, rho, now=None):
        if now and not s.keeps("own clock"):
            s.told = now
            s.move()
            s.told = None
        s.enter()
        lst = read(s, **s.raw)
        base((who, name) not in s.names and lst.keys[s.i] == s.rec["vk"] and lid == lst.lid and rho == RHO and sum(x == who and t > s.now() - 20 for x, t in s.given) < s.rate)
        s.need(suite_at_Offer=lst.suite == s.rec["suite"], calendar_at_Offer=lst.cal == s.rec["cal"])
        s.names.add((who, name)), s.given.append((who, s.now())), s.inside.add((who, name))
        s.point("in an offer")
        seed = s.draw("seed", "seeds forward") if s.rec["seeds"] == "fresh" else s.draw("seed", None, s.rec["seeds"] == "known")
        st = stream(seed, s.rec["lasting"], lid, s.i)
        v, (cm, p) = draw(st[112:], lst.row["s"]), pad(lid, s.i, st[:48])
        s.runs[who, name] = Obj(lst=lst, e=s.rec["e"], op=st[:48], hedge=st[48:112], s=v[:5], cm=cm, kid=None, stage="offer", nonces={}, made=0)
        s.done(who, name)
        return cm, (image(v) + p) % Q

    @step("who", "name", "terms", "S", "F", "salt", "total")
    def open(s, who, name, terms, S, F, salt, total):
        r = s.run(who, name, "offer")
        del s.runs[who, name]      # an abort ends the run
        base(terms == s.terms and len(S) == r.lst.T == len(F) and rising(S) and 0 <= S[0] and S[-1] < len(r.lst.keys) and s.i in S and F[S.index(s.i)] == r.cm
             and shaped(total, (6, 256), Q) and fit(r.lst, terms))
        s.need(terms_at_Open=lies(s.rec["cal"], terms) == r.e)
        r.S, r.p, r.kid = S, S.index(s.i), flow(64, "key", r.lst.lid, S, F, salt, terms)
        a = exponents(r.lst.T, "turn", r.kid)
        r.s, r.opened, r.stage, s.runs[who, name] = X(a[r.p], r.s), (F, total, terms, a), "open", r
        return r.op

    @step("who", "name", "ops")
    def finish(s, who, name, ops):
        r = s.run(who, name, "open")
        (F, total, terms, a), pads = r.opened, [pad(r.lst.lid, j, op) for j, op in zip(r.S, ops)]
        del s.runs[who, name]
        base(len(ops) == r.lst.T and [cm for cm, _ in pads] == list(F))
        pk = pk_encode(RHO, power2round((total - sum(X(e, p) for e, (_, p) in zip(a, pads))) % Q)[0])
        if s.scheme is Once:
            base((j := s.disk.get("index", 0)) < 4 or s.corrupt)
            s.disk["index"] = j + 1
        held = s.signer[s.rec["e"]]
        s.inside.add((who, name))
        s.point("in a step")
        r.tr, r.ledger, r.waiting, r.stage, s.runs[who, name] = SH(pk, 64), np.zeros(128, np.int64), 0, "finished", r
        key, want = held if s.fault == "held" else s.signer[s.rec["e"]], lies(r.lst.cal, terms)
        if s.corrupt:
            key = s.scheme.expand(ahead(s.scheme, s.first, s.cheat or want or 0))
        elif not s.keeps("own clock"):      # the terms of a request move the record to their period
            while want and s.rec["e"] < want:
                s.change()
            key = s.signer[s.rec["e"]]
        elif not s.keeps("present key"):      # the key of a later period is derived, and the record stays
            key = s.scheme.expand(ahead(s.scheme, s.rec["sk"], want or 0))
        s.signer["coins"] = bytes(64) if s.fault == "stuck" else s.draw("vouch", "coins of a vouch")
        v = s.scheme.sign(key, VOUCH, statement(r.lst.lid, r.S, pk, terms), s.signer["coins"], *[j % 4 for _ in range(s.scheme is Once)])
        if s.fault == "crash" and not s.corrupt:      # the host fails once the vouch has left
            return s.start() or v
        if s.keeps("coins go"):
            del s.signer["coins"]
        s.done(who, name)
        return v

    @step("who", "name", "slot")
    def commit(s, who, name, slot):
        r = s.run(who, name, "open", "finished")
        base(slot not in r.nonces)
        st, bw = nonce(known("commit", s.i), r.hedge, r.kid, r.made), r.lst.row["bw"]
        v, (cm, p) = draw(st[48:], r.lst.row["y"]), npad(r.kid, s.i, st[:48], bw)
        r.made, r.nonces[slot] = r.made + 1, dict(y=v[:5], op=st[:48], cm=cm, mu=None)
        return cm, (enc(image(v), bw) + p) % (1 << bw)

    @step("who", "name", "slot", "salt", "F", "total", "ctx", "msg")
    def reveal(s, who, name, slot, ctx, msg, **q):
        r = s.run(who, name, "finished")
        x = r.nonces.pop(slot, None)
        base(x and not x["mu"] and (r.kid, ctx, msg) in s.allowed and len(q["F"]) == r.lst.T and q["F"][r.p] == x["cm"] and shaped(q["total"], (6, 256), 1 << r.lst.row["bw"]))
        s.allowed.remove((r.kid, ctx, msg))
        r.waiting, r.nonces[slot] = r.waiting + 1, dict(x, mu=mu_of(r.tr, ctx, msg), q=q)
        return x["op"]

    @step("who", "name", "slot", "ops")
    def answer(s, who, name, slot, ops):
        r = s.run(who, name, "finished")
        x = r.nonces.pop(slot, None)
        base(x and x["mu"])
        g, ch = session(r.lst, r.kid, r.S, x["mu"], x["q"], ops)
        base((r.ledger + charge(ch[3]) + (2402 * (r.waiting - 1) << 32) <= r.lst.row["B"] << 32).all())
        r.ledger, r.waiting = r.ledger + charge(ch[3]), r.waiting - 1
        return X(g[r.p], x["y"]) + mul(ch[3], r.s)


class Writer(Party):
    @step("suite", "T", "last", "cal", "entries")
    def write(s, suite, T, last, cal, entries):
        s.need(one_suite=all(e[1] == suite for e in entries), one_calendar=all(e[2] == cal for e in entries))
        return dict(suite=suite, T=T, last=last, cal=cal, keys=tuple(e[0] for e in entries))


def vouched(p, lst, S, pk, terms, vouches, rule):
    """The places whose vouch fails, at the period that the taker forms."""
    a, b = [len(lst.cal) - 2 if d < lst.cal[0] and not p.keeps("some period") else at(lst.cal, d) for d in terms]      # the index -1 reads the last period
    p.need(some_period=None not in (a, b))
    e = a if p.keeps("first date") else b
    p.need(last_date=e == b)
    m, own = statement(lst.lid, S, pk, terms), p.keeps(rule)
    return [i for i, v in zip(S, vouches) if own and v["e"] != e or v["e"] is None or not lst.scheme.verify(lst.keys[i], v["e"], VOUCH, m, v)]


class Verifier(Party):
    def __init__(s, net, raw): super().__init__(net, "verifier"); s.raw = raw

    @step("S", "pk", "terms", "vouches", "now", "ctx", "msg", "sig")
    def takes(s, S, pk, terms, vouches, now, ctx, msg, sig):
        base(s.raw)
        lst = read(s, **s.raw)
        base(len(S) == lst.T == len(vouches) and rising(S) and 0 <= S[0] and S[-1] < len(lst.keys) and fit(lst, terms))
        return not vouched(s, lst, S, pk, terms, vouches, "period formed") and terms[0] <= now <= terms[1] and passes(pk, ctx, msg, sig)


class Lead(Party):
    """The coordinator, on the true time. send(lead, i, step, fields) is the network, and a round takes one unit of time."""

    def __init__(s, net, name, raw, send, tick, corrupt=False):
        super().__init__(net, name, corrupt)
        s.send, s.tick, s.stock, s.named, s.silent, s.lst = send, tick, {}, set(), set(), None
        s.load(**raw)

    @step("suite", "T", "last", "cal", "keys")
    def load(s, **raw): s.lst = read(s, **raw)
    def delay(s): return NET + SKEW * s.keeps("wider delay")
    def period(s): return at(s.lst.cal, s.net.time)

    def ask(s, names, what, last=None, **msg):
        if last and not s.corrupt and s.net.time > last - s.delay():      # the drop of a key at its last date
            return None
        s.tick()
        got = {i: s.send(s, i, what, dict(msg, name=n)) for i, n in names.items()}
        s.silent.update(i for i, r in got.items() if r is None)
        return None if any(r is None for r in got.values()) else got

    def fill(s, S, **more):
        """Offers for the stock."""
        if s.keeps("wait after an edge") and s.net.time < s.lst.cal[s.period()] + s.delay():
            return None
        if s.keeps("stop before an edge") and s.net.time >= s.lst.cal[s.period() + 1] - s.delay():
            return None
        e, names = s.period(), {i: s.fresh(16) for i in S}
        got = s.ask(names, "offer", lid=s.lst.lid, rho=RHO, **more)
        s.stock.update({i: (e, names[i], got[i]) for i in got or ()})
        return got

    def key(s, S, terms, cancel=None):
        """cancel holds public shares that a false sum takes out."""
        if s.keeps("terms of the period") and lies(s.lst.cal, terms) != s.period():
            return None
        if s.keeps("stock dropped"):
            s.stock = {i: x for i, x in s.stock.items() if x[0] == s.period()}
        if (lack := [i for i in S if i not in s.stock]) and not s.fill(lack):
            return None
        lid, taken, last = s.lst.lid, {i: s.stock.pop(i) for i in S}, terms[1] * s.keeps("drop from Open on")
        k = Obj(S=S, terms=terms, names={i: taken[i][1] for i in S}, F=tuple(taken[i][2][0] for i in S), salt=s.fresh(), seen=[], slots=0, lid=lid)
        k.kid = flow(64, "key", lid, S, k.F, k.salt, terms)
        k.a, less = dict(zip(S, exponents(len(S), "turn", k.kid))), {i: taken[i][2][1] - (cancel or {}).get(i, np.zeros((6, 256), np.int64)) for i in S}
        if not (ops := s.ask(k.names, "open", last, terms=terms, S=S, F=k.F, salt=k.salt, total=sum(X(k.a[i], less[i]) for i in S) % Q)):
            return None
        k.t = {i: X(k.a[i], less[i] - pad(lid, i, ops[i])[1]) % Q for i in S}
        k.pk = pk_encode(RHO, power2round(sum(k.t.values()) % Q)[0])
        if not (v := s.ask(k.names, "finish", last, ops=tuple(ops[i] for i in S))):
            return None
        k.vouches = tuple(v[i] for i in S)
        if not s.corrupt and (false := s.test(k)) != []:
            return s.named.update((false or [])[:1])
        return k

    def test(s, k):
        try:
            return vouched(s, s.lst, k.S, k.pk, k.terms, k.vouches, "period at the coordinator")
        except Refused:
            return None

    def sign(s, k, ctx, msg, answers=True):
        """One session. Gives a signature or None."""
        k.slots += 1
        bw, mu = s.lst.row["bw"], mu_of(SH(k.pk, 64), ctx, msg)
        if not (got := s.ask(k.names, "commit", k.terms[1], slot=k.slots)):
            return None
        q = dict(salt=s.fresh(), F=tuple(got[i][0] for i in k.S))
        q["total"] = sum(X(g, got[i][1]) for g, i in zip(exponents(len(k.S), "spin", k.kid, mu, q["salt"], q["F"]), k.S)) % (1 << bw)
        if not (ops := s.ask(k.names, "reveal", k.terms[1], slot=k.slots, ctx=ctx, msg=msg, **q)) or not answers:
            return None
        ops = tuple(ops[i] for i in k.S)
        g, ch = session(s.lst, k.kid, k.S, mu, q, ops)
        if not (z := s.ask(k.names, "answer", k.terms[1], slot=k.slots, ops=ops)):
            return None
        k.seen.append((k.slots - 1, dict(zip(k.S, g)), ch[3], z))
        return (sig := combine(k.pk, sum(z.values()), ch)) and sig_encode(*sig)
