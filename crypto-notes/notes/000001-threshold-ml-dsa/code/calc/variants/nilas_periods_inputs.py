"""A toy of Nilas with erasure by periods. Its parties take messages and make the tests of Tables A and B in proofs/nilas.md.

Run: python3 nilas_periods_inputs.py   (about five minutes)
Honest runs sign for a stock verifier. Each play must fail under all rules and work with the rule of its row dropped. Each row of plays that work has three seeds.
Real: keys, sessions and signatures at ML-DSA-65, vouches under the schemes of _nilas_periods.py, and the verifier of a library.
Ideal: erasure (a value is gone once the code drops it, and a read returns what Host.state lists), authentic channels, and time (a round takes one unit, and a change takes none unless a play acts inside it).
The timer fires as the clock passes a date, a host refuses a request that meets a change, and the coordinator counts a refusal as silence. Applications accept all terms. A step that a play holds open keeps its run, and with the fault "held" also the key of its period.
"""
import sys
from itertools import product, takewhile
from threading import Event, Thread

from _inputs_kit import controls
from _nilas_periods import *

CTX, GOAL, E, USES = b"ctx", b"never approved", len(CAL) - 1, ("set-up", "update", "vouch", "seed", "lasting")
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def dicts(x):
    if isinstance(x, dict):
        yield x
    for y in x.values() if isinstance(x, dict) else x if isinstance(x, (list, tuple)) else ():
        yield from dicts(y)


class Thief:
    """It takes the states that were read and the public record of a key, and tries all its moves in each play."""

    def __init__(t, net, raw, loot, k, made):
        t.net, t.raw, t.loot, t.k, t.made, t.scheme = net, raw, loot, k, made, SCHEMES[raw["suite"]]
        t.lid = flow(64, "list", raw["suite"], raw["T"], raw["last"], [raw["cal"]] * net.by("calendar in lid"), raw["keys"])

    def drawn(t, i, *uses):
        held = [d["gen"] for d in dicts(t.loot[i]) if "gen" in d]
        return [out(g, n) for u in uses for g in [known(u, i)] + [x[u][0] for x in held if u in x] for n in range(16 if u == "seed" else 8)]

    def loose(t, i):
        found = [v for d in dicts(t.loot[i]) for v in d.values() if isinstance(v, bytes)]
        return [v for v in found if len(v) == 64] + [v + bytes([b]) for v in found if len(v) == 63 for b in range(256)]

    def keys(t, i):
        """The periods for which it can vouch as party i."""
        vk, found = t.raw["keys"][i], [d for d in dicts(t.loot[i]) if "k" in d or "x" in d or "sq" in d]
        found += [sk for c in t.loose(i) + t.drawn(i, "set-up") for pk, sk in [t.scheme.keygen(c, E)] if pk == vk]
        if issubclass(t.scheme, Links):
            v = t.k.vouches[t.k.S.index(i)] if t.k else None
            chain = max([d["chain"] for d in found] + ([v["chain"]] if v else [()]), key=len)
            signed = [(j, ("link", j + 1, y), sig) for j, (y, sig) in enumerate(chain)] + ([(v["e"], (VOUCH, statement(t.lid, t.k.S, t.k.pk, t.k.terms)), v["sig"])] if v else [])
            for c in t.drawn(i, "update", "vouch") + t.loose(i):
                x, r = Links.num("key", c), Links.num("nonce", c)
                found += [dict(e=j, x=x, chain=chain[:j]) for j, (y, _) in enumerate(chain, 1) if Links.up(x) == y]
                found += [dict(e=j, x=(s - r) * pow(Links.num("c", R, m), -1, Links.n) % Links.n, chain=chain[:j]) for j, m, (R, s) in signed if Links.up(r) == R]
            seen = [(k.vouches[k.S.index(i)], (VOUCH, statement(t.lid, k.S, k.pk, k.terms))) for k in t.made]
            for (a, m), (b, n) in product(seen, seen):      # two signatures on the same coins
                if a["sig"][0] == b["sig"][0] and m != n:
                    found.append(dict(a, x=(a["sig"][1] - b["sig"][1]) * pow(Links.num("c", a["sig"][0], m) - Links.num("c", a["sig"][0], n), -1, Links.n) % Links.n))
        can = {d["e"]: d for d in dicts(t.loot[i]) if "seed" in d and "leaves" in d}
        can |= {e: t.scheme.expand(ahead(t.scheme, sk, e)) for sk in found for e in range(sk["e"], E)}
        if t.scheme is Mirror:      # the key that fits the leaf which the verifier reads
            return {e: dict(x, e=e) for e in range(E) for x in can.values() if x["leaves"][E - 1 - e] == flow(32, "leaf", E - 1 - e, public(x["seed"]))}
        return {e - 2: dict(x, e=e - 2) for e, x in can.items() if e >= 2} if t.scheme is Shorter else can

    def shares(t, i):
        """The rotated share of party i under the true key, or None."""
        k, row = t.k, row_of(t.raw["T"])
        mine = [d for d in dicts(t.loot[i]) if d.get("kid") == k.kid]
        found = [d["s"] for d in mine if "s" in d] + [np.zeros((5, 256), np.int64)]
        for d, (made, g, c, z) in product([d for d in mine if "hedge" in d], k.seen):
            found += solve([[c]], [z[i] - X(g[i], draw(nonce(known("commit", i), d["hedge"], k.kid, made)[48:], row["y"])[:5])])
        for y, (_, g, c, z) in product([y for d in mine for y in d.get("y", ())], k.seen):
            found += solve([[c]], [z[i] - X(g[i], y)])
        if good := [s for s in found if abs(centre(k.t[i] - times_a(s))).max() < 1000]:
            return good[0]
        lasts = t.loose(i) + t.drawn(i, "set-up", "lasting")
        for _ in range(E - 1):
            lasts += [flow(64, "next", x) for x in lasts[-len(lasts) // (_ + 1):]]
        for last, seed in product(lasts + [bytes([b]) + bytes(63) for b in range(256)], t.drawn(i, "seed")):
            st = stream(seed, last, t.lid, i)
            if flow(64, "share", t.lid, i, st[:48]) == k.F[k.S.index(i)]:
                return X(k.a[i], draw(st[112:], row["s"])[:5])

    def tries(t, now):
        S, k, row = tuple(range(t.raw["T"])), t.k, row_of(t.raw["T"])
        s = list(takewhile(lambda x: x is not None, map(t.shares, k.S))) if k else []
        if len(s) == len(S):
            for n in range(8):
                y = draw(flow(32, "own nonce", n), row["y"])[:5]
                ch = challenge("stock", row, times_a(y), mu_of(SH(k.pk, 64), CTX, GOAL))
                if sig := combine(k.pk, y + mul(ch[3], sum(s)), ch):
                    yield "share", dict(S=k.S, pk=k.pk, terms=k.terms, vouches=k.vouches, sig=sig_encode(*sig))
        can, pk, sig = [t.keys(i) for i in S], public(bytes(32)), stock(bytes(32)).sign(GOAL, CTX)
        for terms in [(now, now)] + [(now, d) for d in t.raw["cal"] if d > now] + [(now, d - 1) for d in t.raw["cal"] if d > now + 1]:
            m = statement(t.lid, S, pk, terms)
            for e in range(E):
                if all(v := [t.scheme.sign(c[e], VOUCH, m, bytes(64)) if e in c else t.pieced(i, e, m) for i, c in zip(S, can)]):
                    yield "vouch", dict(S=S, pk=pk, terms=terms, vouches=tuple(v), sig=sig)

    def pieced(t, i, e, m):
        """A vouch from the parts of vouches under one one-time key."""
        seen = [(k.vouches[k.S.index(i)], statement(t.lid, k.S, k.pk, k.terms)) for k in t.made] if t.scheme is Once else []
        for v, _ in seen:
            parts = {o: x for u, old in seen if (u["e"], u["j"]) == (e, v["j"]) for o, x in zip(Once.places(VOUCH, old), u["sig"])}
            if v["e"] == e and all(o in parts for o in Once.places(VOUCH, m)):
                return dict(v, sig=tuple(parts[o] for o in Once.places(VOUCH, m)))


class World:
    """Party 0 is honest in all plays. The parties in C are corrupt from the start."""

    def __init__(w, net, suite="tree", seeds="fresh", renew="hash", T=2, N=3, C=(1,), cal=CAL, listed=None, skews=(0, 0, 0), fault=None, rate=99):
        suite = suite if isinstance(suite, str) else suite[1 if net.by(suite[0]) else 2]      # a rule on the scheme, the suite under it and the suite without it
        w.net, w.S, w.C, w.cal, w.read, w.loot, w.made = net, tuple(range(T)), C, cal, None, {}, []
        w.p = [Host(net, i, suite, cal, seeds, renew, i in C, skews[i], fault, rate) for i in range(N)]
        w.write = lambda **other: Writer(net, "writer").write(**dict(suite=suite, T=T, last=600, cal=cal, entries=tuple(p.entry for p in w.p)) | other)
        w.raw = w.write(**listed or {})
        w.use(w.raw)

    def use(w, raw):
        for p in w.p:
            p.raw = raw
        w.verifier = Verifier(w.net, raw)
        w.lead, w.liar = [raw and Lead(w.net, name, raw, w.send, w.tick, name == "liar") for name in ("lead", "liar")]

    def send(w, lead, i, what, msg): return getattr(w.p[i], what)(who=lead.name, **msg)
    def tick(w): w.go(w.net.time + 1)

    def go(w, t):
        """The timer of a party fires when its clock passes a date of the calendar."""
        while w.net.time < t:
            before = [p.now() for p in w.p]
            w.net.time += 1
            for p, old in zip(w.p, before):
                try:
                    any(old < d <= p.now() for d in w.cal) and p.timer()
                except Crash:
                    p.start()
                p.dates()

    def once(w, name, act, i=0):
        def hook(p, at_):
            if (p.i, at_) == (i, name):
                w.net.hook = None
                act()
        w.net.hook = hook

    def crash(w, name, i=0):
        def die(): raise Crash
        w.once(name, die, i)

    def key(w, terms, lead=None, cancel=None):
        for p in w.p:
            p.terms = terms
        lead = lead or w.liar
        k = lead and lead.lst and lead.key(w.S, terms, cancel)
        w.made += [k] * bool(k)
        return k

    def sign(w, k, msg, lead=None, answers=True):
        [w.p[i].allowed.add((k.kid, CTX, msg)) for i in k.S]
        return (lead or w.liar).sign(k, CTX, msg, answers)

    def busy(w, t):
        """A true key with two signatures, a bound nonce, an unopened nonce and an offer in stock."""
        w.go(t)
        if k := w.key((t + 5, t + 50)):
            w.sign(k, b"first"), w.sign(k, b"second"), w.sign(k, b"third", answers=False)
            w.liar.ask(k.names, "commit", slot=99), w.liar.fill(w.S)
        return k

    def take(w, i=0, part=None):
        w.read, x = w.read or w.net.time, w.p[i].state()
        w.loot[i] = [w.loot.get(i), {part: x[part]} if part else x]

    def forged(w, k, now):
        """The ways in which a signature that nobody approved passes at the date now. Each read of party 0 came after the end of the period of this date."""
        assert w.read is None or w.read > min(d for d in w.cal if d > now) + NET + SKEW
        [w.loot.setdefault(i, None) for i in w.S]
        return {way for way, x in (Thief(w.net, w.raw, w.loot, k, w.made).tries(now) if w.raw else ()) if w.verifier.takes(now=now, ctx=CTX, msg=GOAL, **x)}

    def wrong(w): return bool((w.lead.named | w.lead.silent) - set(w.C))


def late(net, way, now=250, made=240, read=350, then=None, early=None, part=None, **kind):
    """A read of party 0, or of one part of its state, after the period of the date now, or no read. Under all rules each way counts, and with a rule dropped only the named one."""
    w = World(net, **kind)
    early and early(w)
    k = w.busy(made)
    [w.loot.update({i: w.p[i].state()}) for i in w.C]
    k = then and then(w) or k
    w.go(read or 295)
    read and w.take(part=part)
    ways = w.forged(k, now)
    return way in ways if net.drop and way else bool(ways)


def down(w): w.p[0].stop(), w.go(345), w.p[0].start()
def jumps(w): w.p[0].told = w.p[0].now(); w.go(345); w.p[0].told = None; w.p[0].timer()      # the clock stands, and then passes two dates at once
def leaves(w): w.p[0].leave()
def leaves_inside(w): w.once("between", w.p[0].leave)
def leaves_late(w): w.go(299), w.once("record gone", w.tick), w.p[0].leave()
def cut(name): return lambda w: w.crash(name)


def inside(w, point="wiped", still=True):
    """A key that is made while party 0 is inside its change. With still the rounds take no time."""
    got = []
    w.once(point, lambda: got.append(w.key((245, 299))))
    w.liar.stock, w.liar.tick = {}, (lambda: None) if still else w.tick
    w.go(300)
    w.loot[1] = w.p[1].state()
    return got[0]


def parting(w):
    """A key that is made while party 0 is inside its end at leaving. It runs no timer afterwards."""
    got = []
    w.once("record gone", lambda: got.append(w.key((245, 290))))
    w.liar.stock = {}
    w.p[0].leave()
    w.loot[1] = w.p[1].state()
    return got[0]


def early_key(w):
    """A key on terms of period 3, asked for in period 0."""
    w.liar.stock = {}
    k = w.key((410, 490))
    w.loot[1] = w.p[1].state()
    return k


def held(w):
    """The change of party 0 comes while Finish holds its run."""
    w.go(296), w.once("in a step", w.tick)
    w.liar.stock = {}
    k = w.key((245, 299))
    w.loot[1] = w.p[1].state()
    return k


def called_off(w):
    """The word to leave comes while Finish holds its run."""
    w.once("in a step", w.p[0].leave)
    w.liar.stock = {}
    k = w.key((245, 290))
    w.loot[1] = w.p[1].state()
    return k


def two_steps(leave):
    """Two Finish steps run at once. The word to leave, or the date of the change, comes inside the second."""
    def act(w):
        leave or w.go(293)
        w.liar.stock = {}
        w.once("in a step", lambda: (w.once("in a step", w.p[0].leave if leave else w.tick), w.key((246, 299))))
        k = w.key((245, 299))
        w.loot[1] = w.p[1].state()
        return k
    return act


def relay(leave):
    """The word to leave, or the date of the change, comes inside an Offer. Each Offer lasts one round and ends once the next was asked for. The read comes inside the last. The threads take turns."""
    def act(w):
        def begin():
            held, go = Event(), Event()
            def ask(): w.once("in an offer", lambda: (held.set(), go.wait())), w.liar.fill(w.S), held.set()
            other = Thread(target=ask)
            other.start(), held.wait()
            return lambda: (go.set(), other.join())
        w.go(298)
        end = begin()
        leave and w.p[0].leave()
        while w.net.time < 310:
            end, last = begin(), end
            last()
        w.take(), end()
    return act


def slow(w):
    """A key that is asked for inside the change, on rounds that take no time. Its Finish ends five rounds later, and the read follows at once, before the erasure by dates."""
    got, held, go = [], Event(), Event()
    def ask(): w.once("in a step", lambda: (held.set(), go.wait())), got.append(w.key((245, 299))), held.set()
    other = Thread(target=ask)
    w.liar.stock, w.liar.tick = {}, lambda: None
    w.once("wiped", lambda: (other.start(), held.wait()))
    w.go(305), go.set(), other.join(), w.take()
    w.loot[1] = w.p[1].state()
    return got[0]


def long_finish(w):
    """A Finish that starts one round before the change and ends five rounds after it. The read follows at once, before the erasure by dates."""
    got, held, go = [], Event(), Event()
    def ask(): w.once("in a step", lambda: (held.set(), go.wait())), got.append(w.key((245, 299))), held.set()
    other = Thread(target=ask)
    w.go(296)
    w.liar.stock = {}
    other.start(), held.wait()
    w.go(305), go.set(), other.join(), w.take()
    w.loot[1] = w.p[1].state()
    return got[0]


def restores(n, cancel=False, old=True):
    """Starts from one backup of period 1, or from the disk, each with a new key. With cancel the sum of the last key takes out the public share that the key before showed."""
    def act(w):
        w.go(150), w.liar.fill(w.S), w.liar.stock.clear(), w.go(205)
        k, backup = w.key((205, 299)), w.p[0].backup()
        for j in range(n):
            w.p[0].restore(backup) if old else w.p[0].start()
            k = w.key((205, 299), cancel={0: X(-k.a[0], k.t[0])} if cancel and j == n - 1 else None)
        w.last = k
    return act


def stops(w):
    """One key in peace, and from then on a stop of party 0 inside each call of its signer."""
    w.go(205), w.key((205, 299))
    w.p[0].fault = "crash"
    w.key((210, 299))


def branch(w):
    """A start in period 2 from a backup of period 1, which is then destroyed."""
    backup = w.p[0].backup()
    w.go(310), w.key((310, 390)), w.p[0].restore(backup), w.key((320, 390))


def turns_weak(w):
    """A Leak of a run in period 0, beside fresh seeds. Without the rule the party then takes its seeds from a known source."""
    w.go(150), w.liar.fill(w.S), w.liar.stock.clear(), leak(w)
    if not w.p[0].keeps("kind for life"):
        w.p[0].rec["seeds"] = "known"
        del w.p[0].gen["seed"]


def turns_fresh(w):
    """Without the rule the party counts its seeds as fresh once the key is made, so the change leaves the lasting secret."""
    if not w.p[0].keeps("kind for life"):
        w.p[0].rec["seeds"] = "fresh"


def stale(*terms, still=False):
    """An offer of period 1 is opened in period 2. With still the rounds take no time."""
    def act(w):
        w.go(320)
        w.liar.tick = (lambda: None) if still else w.tick
        k = w.key(terms)
        w.loot[1] = w.p[1].state()
        return k
    return act


def dead(net, how):
    """After one move against party 0, an honest coordinator gets no key in the next period from the two honest parties."""
    w = World(net)
    w.go(150)
    if how == "date":
        w.liar.fill(w.S, now=499)
    if how == "terms":
        w.key((410, 490))
    if how == "crash":
        w.crash("between")
    if how in ("ahead", "past the end"):      # the clock of party 0 runs ahead once and is put right
        w.p[0].told = 310 if how == "ahead" else 510
        w.p[0].timer()
        w.p[0].told = None
    t, w.S = 450 if how == "past the end" else 250, (0, 2)
    w.go(t)
    return not w.key((t + 5, t + 40), w.lead)


def fair(net, how):
    """An honest coordinator with honest parties, or with one cheater."""
    w = World(net, C=(1,) * (how == "cheat"), skews=({"fast": SKEW, "edge": SKEW, "end": SKEW, "short": SKEW, "slow": -SKEW, "behind": -15, "waits": 30, "kept": 30, "kept still": 30, "last": 30, "within": 30}.get(how, 0), 0, 0), fault=4 if how == "last" else None, rate=2 if how == "replay" else 99)
    if how == "edge":      # a request for offers comes while party 0 is inside its change
        w.go(190), w.once("wiped", lambda: w.lead.fill(w.S)), w.go(210)
    if how == "end":      # requests for offers up to the last date
        w.go(490)
        while w.net.time < 499:
            w.lead.fill(w.S) or w.tick()
    if how == "short":
        w.go(294), w.key((294, 299), w.lead)
    if how == "replay":      # the network sends true requests again after the change
        seen = []
        w.lead.send = lambda lead, i, what, msg: seen.append((lead, i, what, msg)) or w.send(lead, i, what, msg)
        w.go(110), w.key((115, 140), w.lead), w.go(150), w.key((155, 190), w.lead), w.go(201)
        [w.send(*x) for x in seen if x[2] == "offer"]
        w.go(205), w.key((205, 290), w.lead)
    if how == "waits":      # the clock of party 0 is far ahead, and its change comes inside Finish
        w.go(266), w.once("in a step", w.tick), w.key((266, 299), w.lead)
        return 0 in w.lead.named
    if how in ("kept", "kept still"):      # the same clock, and its change comes between Offer and Open; in the second form the rounds take no time
        w.go(260), w.lead.fill(w.S), w.go(275)
        w.lead.tick = w.tick if how == "kept" else lambda: None
        w.key((275, 299), w.lead)
        return 0 in w.lead.named
    if how == "last":      # the same clock, line 1 comes last, and the offer is opened inside the change
        w.go(260), w.lead.fill(w.S)
        w.lead.tick = lambda: None
        w.once("not wiped", lambda: w.key((269, 299), w.lead)), w.go(275)
        return 0 in w.lead.named
    if how == "within":      # the same clock, rounds that take no time, and an offer that is made inside the change and opened after it
        w.go(260)
        w.lead.tick = lambda: None
        w.once("wiped", lambda: w.lead.fill(w.S)), w.go(275), w.key((275, 299), w.lead)
        return 0 in w.lead.named
    if how == "suite":      # all parties and the coordinator are given a list under another suite
        w.use(w.write(suite="other"))
        w.go(250), w.key((255, 290), w.lead)
        return bool(w.lead) and 0 in w.lead.named
    if how == "fast":
        w.go(280)
        k = w.key((280, 299), w.lead)
        while w.net.time < 300:
            w.sign(k, b"at %d" % w.net.time, w.lead) or w.tick()
    if how == "slow":
        w.go(200)
        while not w.key((200, 290), w.lead) and not w.wrong():
            w.tick()
    if how == "stock":
        w.go(150), w.lead.fill(w.S), w.go(250), w.key((255, 290), w.lead)
    if how == "terms":
        w.go(150), w.key((155, 250), w.lead)
    if how == "behind":      # the clock of party 0 is still in the period before
        w.go(205), w.key((205, 290), w.lead)
        return 0 in w.lead.named
    if how == "calendar":      # the list of the coordinator differs in one date
        other = w.write(cal=(100, 150, 300, 400, 500))
        other and w.lead.load(**other)
        w.go(170), w.key((170, 190), w.lead)
        return 0 in w.lead.named
    if how == "cheat":
        w.p[1].cheat = 2
        w.go(250)
        k = w.key((255, 290), w.lead)
        sig = k and w.sign(k, b"true", w.lead)
        return bool(sig) and not w.verifier.takes(S=k.S, pk=k.pk, terms=k.terms, vouches=k.vouches, now=260, ctx=CTX, msg=b"true", sig=sig)
    if how == "other list":      # all parties and the coordinator are given a list on another calendar
        w.use(w.write(cal=(100, 150, 300, 400, 500)))
        w.go(170), w.key((170, 190), w.lead)
        return bool(w.lead) and 0 in w.lead.named
    return w.wrong()


def honest(suite, seeds, renew, T, N, seed):
    """Keys in all periods, with clocks apart, crashes inside changes and a restart. After each change all signers are read on a copy."""
    net = Toy(seed)
    w, made, due, thefts = World(net, suite, seeds, renew, T, N, (), skews=(SKEW, -SKEW, 0, 1, -1) * 5), [], 0, 0
    for e in range(E):
        w.go(CAL[e] + 5)
        for a, b in ((CAL[e], CAL[e] + 40), (CAL[e] + 41, CAL[e + 1] - 1)):
            w.go(a)
            k = w.key((a, b), w.lead)
            for j in range(4):
                due += 1
                made += [(k, b"%d" % j, sig) for sig in [w.sign(k, b"%d" % j, w.lead)] if sig]
        w.lead.fill(w.S)
        w.p[2].start()
        w.crash(("wiped", "between", "record gone")[(e + seed) % 3], e % T)
        w.go(CAL[e + 1] + 5)
        w.read, w.loot = None, {}
        [w.take(i) for i in w.S]
        thefts += bool(w.forged(k, b))
    good = sum(bool(w.verifier.takes(S=k.S, pk=k.pk, terms=k.terms, vouches=k.vouches, now=k.terms[0], ctx=CTX, msg=m, sig=sig)) for k, m, sig in made)
    check(f"{T} of {N}, {suite}, seeds {seeds}, renewal {renew}: {len(made)} of {due} sessions signed, {good} pass at their dates, {thefts} of {E} late reads of all signers forge",
          good == len(made) >= 0.9 * due and not thefts and not w.wrong() and all(x[0] == "verifier" for x in net.refused) and all(p.rec is None for p in w.p))
    return good, due


def copy_of_disk(w): w.loot[0] = w.p[0].backup()
def switched_off(w): w.p[0].stop()
def clock_stands(w): w.p[0].told = w.p[0].now()
def leak(w): assert w.p[0].runs; w.loot[0] = dict(lasting=w.p[0].rec["lasting"])      # what a Leak of a run adds for other runs


def hangs(w):
    """The call of the signer inside a Finish does not return before the read."""
    held, go = Event(), Event()
    def ask(): w.once("in a step", lambda: (held.set(), go.wait())), w.key((255, 299)), held.set()
    other = Thread(target=ask)
    w.liar.stock = {}
    other.start(), held.wait()
    w.go(350), w.take(), go.set(), other.join()


three = lambda play, *a, **k: [lambda n: play(n, *a, **k)] * 3
V, S, N, aside, named, stall = "a forgery by a vouch", "a forgery by the share", "a forgery under a key with no honest share", "an honest party is set aside", "an honest party is named", "no key in the next period"
vouch, share = lambda *a, **k: three(late, "vouch", *a, **k), lambda *a, **k: three(late, "share", *a, **k)
again = dict(read=None, then=lambda w: w.last)
copied = lambda a, b: (three(late, a, suite="links", read=None, early=restores(2)), three(late, b, early=restores(2, True), **again), three(late, b, seeds="known", early=restores(2, True), **again))
placed = [lambda n, f=f, x=x: late(n, None, then=lambda w: inside(w, x), seeds="known", fault=f) for f in (2, 3, 4) for x in ("not wiped", "wiped")]
far = three(dead, "terms") + three(late, None, 450, 140, 520, then=early_key) + three(late, None, 450, 140, 520, then=early_key, seeds="known", suite="links")
TABLE = (
    ("Update draws nothing", "no coins in Update, from a known source and with no read: " + V, vouch(suite="links", read=None, fault="known")),
    ("Update draws nothing", "the same, from a source that shows later, with a read of the sources alone: " + V, vouch(suite="links", part="gen")),
    ("no state in a period", "no state inside a period, with 16 starts from a backup and no read: " + V, vouch(suite=("no state in a period", "tree", "once"), read=None, made=270, now=280, early=restores(16))),
    ("kind for life", "one kind of seeds for life, on known seeds that are then counted as fresh: " + S, share(seeds="known", then=turns_fresh)),
    ("kind for life", "the same, on fresh seeds that turn known after a Leak, with the hashed secret and no other read: " + S, share(read=None, early=turns_weak)),
    ("set-up source", "the source of set-up: " + V, vouch()),
    ("set-up source", "the same, on known seeds: " + S, share(seeds="known")),
    ("set-up coins", "the erasure of the coins of set-up: " + V, vouch()),
    ("set-up leftovers", "the erasure of what key generation formed: " + V, vouch()),
    ("earlier record", "the earlier record at a start: " + V, vouch(then=cut("between"))),
    ("signer at start", "the keys in the signer at a start: " + V, vouch(then=cut("between"))),
    ("signer at start", "the same at the last date, after a stop inside line 4: " + V, vouch(450, 440, 520, then=cut("record gone"))),
    ("coins at start", "the coins in the signer at a start, after a stop inside the call of the signer: " + V, vouch(suite="links", fault="crash")),
    ("sources out of a backup, no source from a backup", "a backup holds no source and a start takes none from it, for coins and with no read: " + V, copied("vouch", "share")[0]),
    ("sources out of a backup, no source from a backup", "the same for fresh seeds: " + N, copied("vouch", "share")[1]),
    ("sources out of a backup, no source from a backup", "the same for known seeds: " + N, copied("vouch", "share")[2]),
    ("draw stored", "each draw is stored, with no read: " + N, share(early=restores(2, True, False), **again)),
    ("stored before use", "it is stored before its use, for coins, after a stop inside the call of the signer and with no read: " + V, vouch(suite="links", read=None, early=stops)),
    ("state replaced", "the state of a source is replaced: " + S, share()),
    ("state replaced", "the same for coins: " + V, vouch(suite="links")),
    ("change at start", "the change at a start, beside a timer that fires only as the clock passes a date: " + V, vouch(then=down)),
    ("timer", "the timer: " + V, vouch()),
    ("own clock", "no message moves the period, by a date in a request: " + stall, three(dead, "date")),
    ("terms at Open, own clock", "the same by the terms of a request, with the terms at Open, on terms three periods ahead: " + stall, three(dead, "terms")),
    ("repeats", "the repeat of a change, on a clock that passes two dates at once: " + V, vouch(made=140, then=jumps)),
    ("waits for a step", "the wait for a step that runs: " + named, three(fair, "waits")),
    ("waits for a step, erasure by dates", "the same with the erasure by dates: " + S, share(then=held, fault="held")),
    ("waits for a step", "the same alone, on a Finish that starts before the change and ends five rounds after it, with a read at once: " + S, share(then=long_finish, fault="held")),
    ("end waits", "the wait for a step at leaving: " + S, share(then=called_off, fault="held")),
    ("end waits", "the same with two steps at once: " + S, share(then=two_steps(True), fault="held")),
    ("end waits", "the wait for a change at leaving: " + V, vouch(350, 240, 450, then=leaves_inside)),
    ("no start in the wait", "no step starts in the wait at leaving, where offers overlap until the read: " + V, vouch(then=relay(True))),
    ("no start in the wait", "the same at a change: " + V, vouch(then=relay(False))),
    ("no change in an end", "no change inside the end at leaving: " + V, vouch(350, 240, 450, then=leaves_late)),
    ("whole change", "no step inside the end at leaving: " + S, share(then=parting)),
    ("whole change, erasure by dates", "no step inside a change, with the erasure by dates: " + S, share(then=lambda w: inside(w, still=False))),
    ("whole change", "the same alone, on a Finish that starts inside it and ends five rounds later, with rounds up to it that take no time and a read at once: " + S, share(then=slow, fault="held")),
    ("whole change", "the same alone, on an offer made inside it and with rounds that take no time: " + named, three(fair, "within")),
    ("whole change, runs first", "the same with the place of line 1, on an offer from before the change: " + named, three(fair, "last")),
    ("shares go", "shares go at leaving: " + S, share(then=leaves)),
    ("shares go, erasure by dates", "shares go at a change, with the erasure by dates: " + S, share()),
    ("hedges go", "hedges go at leaving: " + S, share(then=leaves)),
    ("hedges go, erasure by dates", "hedges go at a change, with the erasure by dates: " + S, share()),
    ("offers go", "unopened offers go, with rounds that take no time: " + named, three(fair, "kept still")),
    ("offers go, erasure by dates", "the same with the erasure by dates, and rounds that take time: " + named, three(fair, "kept")),
    ("names stay", "names stay: " + aside, three(fair, "replay")),
    ("lasting moves", "the lasting secret moves on: " + S, share(seeds="known")),
    ("64 bytes", "64 bytes of the hash, here one, with no read: " + S, share(seeds="known", read=None)),
    ("new lasting secret", "a new lasting secret is secret, with no read: " + S, share(seeds="known", renew="draw", read=None)),
    ("new lasting forward", "no later state gives it: " + S, share(seeds="known", renew="draw")),
    ("one record", "one record in one act: " + S, share(seeds="known", then=cut("key written"))),
    ("write first", "the write before the erasure: " + stall, three(dead, "crash")),
    ("old record", "the old record goes: " + V, vouch()),
    ("copy of the signer", "the key in the signer goes: " + V, vouch()),
    ("old lasting", "the old lasting secret goes from memory: " + S, share(seeds="known")),
    ("old lasting", "the same, with 63 bytes left: " + S, share(seeds="known", fault="part")),
    ("last change", "the end at the last date: " + V, vouch(450, 440, 520)),
    ("leave", "the end at leaving: " + V, vouch(then=leaves)),
    ("secret at the end", "the lasting secret goes at the last date: " + S, share(450, 440, 520, seeds="known")),
    ("secret at the end", "the same at leaving: " + S, share(then=leaves, seeds="known")),
    ("one suite, suite at Offer", "the suite at Offer, with the suite at the writer: " + named, three(fair, "suite")),
    ("one calendar, calendar at Offer", "the calendar at Offer, with the calendar at the writer: " + named, three(fair, "other list")),
    ("seeds forward", "no later state gives fresh seeds: " + S, share()),
    ("terms at Open", "the terms at Open: " + named, three(fair, "behind")),
    ("coins of a vouch", "no later state gives the coins of a vouch: " + V, vouch(suite="links")),
    ("coins go", "the coins of a vouch go in its step: " + V, vouch(suite="links")),
    ("chosen coins", "a game with chosen coins, on coins that repeat and with no read: " + V, vouch(suite=("chosen coins", "hedged", "keyed"), read=None, fault="stuck", early=restores(0))),
    ("one calendar", "one calendar at the writer of a list: " + V, vouch(130, 110, 250, listed=dict(cal=(100, 120, 140, 160, 180)))),
    ("one calendar, one suite", "the same with the suite, on a list for two periods: " + V, vouch(150, 140, suite="squares", listed=dict(suite="shorter", cal=(100, 200, 500)))),
    ("one suite", "the suite at the writer alone, for a suite that reads the leaves in the other order: " + V, vouch(listed=dict(suite="mirror"))),
    ("rising", "rising dates, on a date in periods 0 and 2, where the verifier takes the later, which has ended, and the party is still in period 0: " + V, vouch(read=320, cal=(100, 450, 200, 300, 500))),
    ("rising", "the same on a date in period 2 alone, which lies before the first date of the calendar: " + V, vouch(150, 140, 250, cal=(300, 400, 100, 200, 500))),
    ("one calendar, calendar in lid", "the calendar in lid, with the calendar at the writer: " + named, three(fair, "calendar")),
    ("wider delay", "the wider delay: " + aside, three(fair, "fast")),
    ("wait after an edge", "the first date for offers: " + aside, three(fair, "slow")),
    ("stop before an edge", "the last date for offers, on a request that meets a change: " + aside, three(fair, "edge")),
    ("stop before an edge", "the same on a request that comes after the end at the last date: " + aside, three(fair, "end")),
    ("stock dropped", "the drop of the stock: " + aside, three(fair, "stock")),
    ("terms of the period", "the terms at the coordinator: " + aside, three(fair, "terms")),
    ("drop from Open on", "the drop from Open on: " + aside, three(fair, "short")),
    ("period at the coordinator", "the period at the coordinator: a certificate that is refused", three(fair, "cheat")),
    ("period formed", "the period at the verifier: " + V, vouch()),
    ("period formed", "the same with links: " + V, vouch(suite="links")),
    ("first date", "the first date: " + V, vouch()),
    ("some period", "a date before the first period, which the verifier reads as the last: " + V, vouch(50)),
)
IDLE = (
    ("Update draws nothing", "this rule, on fresh coins and with a start from a backup", three(late, None, suite="links", fault="fresh", then=branch)),
    ("sources out of a backup", "the rule that a backup holds no source, alone", sum(copied(None, None), [])),
    ("no source from a backup", "the rule that a start takes none from it, alone", sum(copied(None, None), [])),
    ("waits for a step", "the wait for a step alone, for a forgery on a read after the erasure by dates", three(late, None, then=held, fault="held")),
    ("own clock", "the rule that no message moves the period alone, by the terms of a request", three(dead, "terms")),
    ("terms at Open", "the terms at Open alone, for the same move", three(dead, "terms")),
    ("whole change", "the bar on steps inside a change alone, for a forgery on steps that end inside it or on an offer from before the change", three(late, None, then=inside) + three(late, None, then=inside, seeds="known") + three(fair, "last")),
    ("runs first", "the place of line 1 alone", placed + three(fair, "last")),
    ("whole change, runs first", "the same with the bar on steps, for a forgery on steps that end inside the change", placed),
    ("shares go", "the erasure of shares alone, at a change that the erasure by dates comes before", three(late, None)),
    ("hedges go", "the same for hedges", three(late, None)),
    ("erasure by dates", "the erasure by dates alone", three(late, None) + three(late, None, then=inside) + three(late, None, then=held, fault="held") + three(fair, "kept") + three(late, None, then=two_steps(False), fault="held") + three(late, None, then=relay(False))),
    ("nonces go, erasure by dates", "the erasure of nonces", three(late, None) + three(late, None, then=leaves)),
    ("offers go", "the erasure of unopened offers alone, for a forgery or with rounds that take time",
     three(late, None, then=stale(245, 290, still=True)) + three(late, None, 330, read=450, then=stale(325, 390), seeds="known") + three(fair, "kept")),
    ("offers go, erasure by dates", "the same with the erasure by dates, for a forgery", three(late, None, then=stale(245, 290))),
    ("present key", "the present key alone", far),
    ("terms at Open, present key", "the same with the terms at Open", far),
    ("one suite", "the suite at the writer alone, for a suite with another context and a forgery or a name", three(late, None, listed=dict(suite="other")) + three(fair, "suite")),
    ("stored before use", "the order of store and use, with no stop inside a step", three(late, None, early=restores(2, True, False), **again) + three(late, None, suite="links", read=None, early=restores(2, old=False))),
    ("one calendar", "the calendar at the writer alone, for a name", three(fair, "other list") + three(fair, "calendar")),
    ("last date", "the last date", three(late, None)),
)

if __name__ == "__main__":
    kinds = (("fresh", "hash"), ("known", "hash"), ("known", "draw"), ("later", "hash"))
    runs = [honest(suite, *kind, T, N, n) for n, (suite, kind, (T, N)) in enumerate(product(("tree", "links"), kinds, ((2, 3), (3, 5))))] + [honest("tree", "known", "hash", 17, 25, 99)]
    print("signed %d of %d" % tuple(map(sum, zip(*runs))))
    controls(check, TABLE, IDLE, three(lambda n: not fair(n, "fast")) + three(lambda n: not dead(n, "none")), Toy)
    for text, more in (("a backup of period 1", dict(then=copy_of_disk)), ("a party that is switched off", dict(then=switched_off)), ("a clock that stands", dict(then=clock_stands)),
                       ("a Leak in period 1 beside seeds that show later", dict(then=leak, seeds="later"))):
        works = sum(late(Toy(n), None, **more) for n in range(3))
        check("counted as a Corrupt in period 1, and works under all rules: %s, %d of 3" % (text, works), works == 3)
    check("the same Leak beside fresh seeds: %d of 3" % (works := sum(late(Toy(n), None, then=leak) for n in range(3))), works == 0)
    got = [sum(late(Toy(n), None, suite="mirror", then=x) for n in range(3)) for x in (None, switched_off)]
    check("the suite with leaves in the other order, on its own keys: a late read forges %d of 3, and %d of 3 at a party that is switched off" % tuple(got), got == [0, 3])
    check("limit, under all rules: a signer that does not answer keeps period 1 open, %d of 3" % (works := sum(late(Toy(n), None, then=hangs) for n in range(3))), works == 3)
    check("limit: a clock that runs ahead and is put right has ended the periods that it passed, %d of 3" % (works := sum(dead(Toy(n), "ahead") for n in range(3))), works == 3)
    got = [sum(dead(Toy(n, drop), "past the end") for n in range(3)) for drop in ((), ["last change"])]
    check("limit: the same past the last date has ended the key, %d of 3, and %d of 3 without the end at the last date" % tuple(got), got == [3, 0])
    print("rows %d, idle %d" % (len(TABLE), len(IDLE)))
    sys.exit(bool(bad))
