"""Plays on Table B of proofs/outside-adaptive.md. There is Table B of proofs/seed-engine-adaptive.md, to which row B8 points. A play gives True if the move worked. Four servers with f = 1, and none is corrupt at the start unless said."""
from collections import Counter

from _outside_adaptive_servers import *

TOP, ERASED, tally = ("top",), dict(erased=True), Counter()
def world(n, bad=(), **o): w = Servers(n, 4, bad, **o); return w, w.key()
def begun(w, k, until=TOP, count=2, **more):
    """A batch, a true ask and a run on its first attempt."""
    s = scene(w, k, count=count) if count != 2 else scene(w, k); s.r = Watch(w, k, w.ask(k, s.M, s.G)[0], s.a, s.mu, **more).start().go(until=until)
    return s
def shows(n, r, j, name=TOP):
    """The view gives all pads of j at this place, so its message shows its term."""
    if (name, j) not in r.raw: return False
    ring, msg = r.raw[name, j]; x = bare(n, j, (r.g0, name), ring, msg, {l for a, l in [y for y in r.raw if len(y) == 2] if a == name})
    return x is not None and (x == n.term[j, (r.g0, name)]).all()
def top(w, k, r, a): return r.whole.get(TOP) and (word(r.log[TOP].reshape(4, -1)) == high_bits(k.g.mv(w.true[a])).ravel()).all()


def alone(kind):
    def play(n):      # a panel of Top with one server
        w, k = world(n, top=kind)
        return k and shows(n, begun(w, k).r, 1)
    return play
def stalls(**o):
    def play(n):
        w, k = world(n, **o)
        if not k: return {r for _, _, r in n.refused} == {"panels of the base"}
        s = begun(w, k, None)
        return not s.r.signature()
    return play
def no_carrier(where):
    """Server 2 is to carry the shifts, with no erased keys. The move works if t opens, or Top, Low and Release of a run that signs, with no message of it at these places. It still sends the other rounds, and Band does not run."""
    def t(n): w = Servers(n, 4, (1,)); k = w.key(panel=(1, 3)); return k and w.t.true and not w.t.sent[2]
    def run(n):
        w, k = world(n, (1,)); s = begun(w, k, None, panel=(1, 3)); sig = s.r.signature()
        return bool(sig) and verify(k.pk, sig, s.M) and not any(x[0][0] in PLACES and x[1] == 2 for x in s.r.raw if len(x) == 2)
    return dict(t=t, run=run)[where]
def unasked(**o):
    def play(n):
        w, k = world(n, (1,), **o); s = scene(w, k); r = Watch(w, k, n.rng.bytes(64), s.a, s.mu, mu=s.mu).start().go(1)
        return top(w, k, r, s.a) and not w.words
    return play
def two_requests(told=False):
    """Two halves of the servers start one attempt on two asks. The rule for Top reads the ask, or each request names its half as the panel."""
    def play(n):
        w, k = world(n, top="all" if told else "ask", **ERASED)
        if not k: return False
        b = w.batch(k); asks = {}
        for i in range(40):
            M = form(b"side %d" % i); ak = w.ask(k, M, (b.last,) * 2)[0]; asks.setdefault(ak[0] % 2, (ak, M))
            if len(asks) == 2: break
        runs = [Lead(w, k, asks[x][0], b.atts[0], mu_of(k.pk, asks[x][1]), **({"panel": who} if told else {})).start(who).go(1) for x, who in ((0, (1, 2)), (1, (3, 4)))]
        return all(top(w, k, r, b.atts[0]) for r in runs)
    return play
def far(n):      # key generation has taken the index 1
    w, k = world(n, (1,), **ERASED); n.steps.clear(); w.batch(k, index=2000)
    return all(n.steps[j] == 1998 for j in (2, 3, 4))


def falls(how=None, **o):
    """Server 2 falls after it has sent Top, Verdict or t. The move works if its store and memory give the pads of this message."""
    def play(n):
        if how == "t":
            w = Servers(n, 4, (), **ERASED); w.key(halt=True); w.fall(2); where = (w.t.name, ("t", 0)); x = bare(n, 2, where, P, w.t.sent[2][0], w.v)
            return x is not None and (x == n.term[2, where]).all()
        w, k = world(n, **ERASED | o); s = begun(w, k, "verdict" if how == "verdict" else TOP)
        if how == "closed": s.r.end()
        if how == "again": w.batch(k, index=w.index)
        if how == "failed": w.batch(k, fail=True)
        if how == "restart": w.v[2].restart()
        w.fall(2)
        if how != "verdict": return shows(n, s.r, 2)
        got = [(bare(n, 2, (s.r.g0, ("verdict", 1, 3)), RING[a], m, w.v), plus(RING[a], m, n.term[2, (s.r.g0, ("verdict", 1, 3)), a], None, -1)) for a, m in s.r.raw["verdict", 3, 2].items()]
        return all(x is not None and (x == y).all() for x, y in got)
    return play
def between(setup="own", bad=(1,), fall=False):
    """The coordinator hands out a key of its own in the fresh run, and encapsulates in place of each peer. On a set-up that it dealt it also forms the MACs. Such a dealer lies outside the game."""
    def play(n):
        w = Servers(n, 4, bad, **ERASED); k = w.key(); dk, ek = n.pair("kem"); n.tell(dk); true, name = {}, setup
        if setup != "own": name = w.setup(setup, b"dealer"); n.tell(*[x for v in w.v.values() for x in v.setups[name].pairs.values()])
        def keys(l, j, x): true[l] = x; return x if {l, j} & set(bad) else ek
        def sealed(l, j, run, pair):
            if {l, j} & set(bad): return pair
            coins = n.rng.bytes(32); ct = n.encaps(true[j], coins)[0]; n.tell(coins, ct)
            return ct, pair[1] if setup == "own" else kit.H(seeds(4, 1, setup).pairs[min(l, j), max(l, j)], "fresh", run, l, j, (ek, true[j]), ct)
        if not w.fresh(name, keys=keys, sealed=sealed) or not w.batch(k): return False
        s = begun(w, k); before = shows(n, s.r, 2)
        if not fall: return before
        w.fall(2)
        return not before and shows(n, s.r, 2)
    return play
def old_salts(n):
    w, k = world(n, **ERASED)
    if not w.fresh(salts=w.salts): return False
    s = begun(w, k); w.fall(2)
    return shows(n, s.r, 2)
def twice(n):
    w, k = world(n, (1,), **ERASED)
    if not w.fresh(parties=(1, 2, 3, 4, 1)): return False
    return shows(n, begun(w, k).r, 2)
def pairs_only(n):
    """Each honest server makes a fresh run with the cheater only, and is told this run in the request."""
    w, k = world(n, (1,), **ERASED); by = {j: dict(run=w.fresh(parties=(1, j)), index=1) for j in (2, 3, 4)}; b = all(x["run"] for x in by.values()) and w.batch(k, by=by)
    if not b: return False
    M = w.find(k, b.atts[0])
    return shows(n, Watch(w, k, w.ask(k, M, (b.last,) * 2)[0], b.atts[0], mu_of(k.pk, M)).start().go(until=TOP), 2)
def three_only(n):      # a fresh run among three, and a batch of all four that names it
    w, k = world(n, (1,), **ERASED)
    return w.fresh(parties=(1, 2, 3)) and w.batch(k) and shows(n, begun(w, k).r, 2)
def split_index(n):
    w, k = world(n, (1,), **ERASED); b = w.batch(k, by={j: dict(index=w.index + 2) for j in (3, 4)})
    if not b: return False
    M = w.find(k, b.atts[0]); r = Watch(w, k, w.ask(k, M, (b.last,) * 2)[0], b.atts[0], mu_of(k.pk, M)).start().go(until=TOP).go(1)
    return shows(n, r, 2) or top(w, k, r, b.atts[0])


def honest(N, signatures=2, O=None, bad=(), fall=None, restart=False, other=None, **o):
    """An honest coordinator. With erased keys, what a fall of server 2 would show is read after each send, and it must give no pad with an honest peer of a sent message."""
    def play(n):
        w = Servers(n, N, bad, **o)
        k, good, b, prep, at = w.key(seed=40 + tally["forms"]), 0, None, None, O; tally.update(forms=1)
        while good < signatures:
            if other and good and at != other[1]: prep, at, b = *other, None      # other preparers on the same fresh run
            if not b or not b.atts: b = w.batch(k, 8, prep, O=O if k.p["named"] else ())
            M = form(b"message %d" % tally["asks"]); ak, sig = w.ask(k, M, (b.last,) * 2, w.h, who=at)[0], None; tally.update(asks=1)
            while sig is None and b.atts:
                a = b.atts.pop(0); r = Watch(w, k, ak, a, mu_of(k.pk, M), O=at).start(); tally.update(attempts=1, chains=k.p["erased"])
                while any(x and x["out"] is not None for x in r.out.values()):
                    if k.p["erased"] and not w.v[2].corrupt:
                        known = set(n.known); n.tell(*strings({x: y for x, y in vars(w.v[2]).items() if x != "net"}, set())); seen = n.close(); tally.update(looks=1)
                        if any(x[0] == 2 and not w.v[x[1]].corrupt and y[0] in seen for x, y in n.pad.items()): return False
                        n.known = known
                    r.go(1)
                    if fall and good and not w.v[fall].corrupt: w.fall(fall)
                sig = r.end().signature(honest=True)
                if sig != stock(k.g, w.true[a], mu_of(k.pk, M)).sig or any(a in v.akeys for j, v in w.v.items() if j in r.req["O"] and not v.corrupt): return False
            if sig:
                if not verify(k.pk, sig, M): return False
                good += 1; tally.update(signed=1)
                if restart: [v.restart() for v in w.v.values()]; b = None; w.fresh()
        return not n.refused
    return play


HONEST = (honest(3), honest(4, T=3, O=(1, 2, 4)), honest(4, t="halves", top="halves", rest="halves"), honest(4, top="ask", rest="turn", bad=(1,)), honest(4, variants=("V3",)),
          honest(3, **ERASED), honest(4, rest="first", t="turn", flat=False, **ERASED), honest(4, T=3, O=(2, 3, 4), rest="turn", **ERASED), honest(5, T=3, named=True, O=(1, 2, 5), **ERASED),
          honest(5, M=4, T=3, O=(1, 2, 3), other=((2, 3, 4, 5), (2, 4, 5)), **ERASED), honest(4, restart=True, **ERASED), honest(4, fall=3, **ERASED), honest(4, bad=(1,), variants=("V1",), **ERASED))
PADS = "a fall shows the pads of a sent message"
TABLE = [
    ("size of panels", "B1, f + 1 servers or more: a term goes out with no pad", [alone("short")]),
    ("distinct servers", "B1, distinct servers: the same", [alone("repeat")]),
    ("wider panels", "B1, panels may exceed f + 1: an honest profile is refused", [stalls(), stalls(**ERASED)]),
    ("no panel for t", "B5, no panel from a message: t opens with no message of the carrier", [no_carrier("t")]),
    ("no panel in a run", "B5, the same in a run: so do Top, Low and Release", [no_carrier("run")]),
    ("no panel in a run", "B5, the same with erased keys: Top of one attempt opens on two requests", [two_requests(told=True)]),
    ("mu from the ledger, the ask is in a ledger", "B6, an ask in the ledger, with mu from it: Top opens on a message that nobody approved", [unasked(), unasked(**ERASED)]),
    ("Top from all", "B7, Top from all: Top of one attempt opens on two requests", [two_requests()]),
    ("step of the index", "B8 (B5 there), the step: a request for the index 2,000 after 1 costs each honest server 1,998 steps", [far]),
    ("MACs of a fresh run", "B8 (B4 there), MACs: " + PADS, [between(bad=(), fall=True)]),
    ("MACs of a fresh run, the pair key in the first key", "B8 (B4 there), MACs, with the pair key in the first key: a term shows with no fall", [between()]),
    ("fresh bytes go", "B8 (B4 there), the fresh bytes go: " + PADS, [falls(), falls("t")]),
    ("the set up of the run", "B8 (B5 there), the set-up of the run: a term shows with no fall, by a run on a stored set-up of a hostile dealer, who lies outside the game", [between("dealt")]),
    ("old keys of a chain go", "B8 (B6 there), old keys go: " + PADS, [falls(), falls("t")]),
    ("the attempt in the label", "B8 (B6 there), the attempt in the label: the same, from the key of a ready attempt", [falls()]),
    ("a use for first keys", "B8 (B6 there), a use for first keys, where both calls have one layout: the same at t, from the key of the chain", [falls("t")]),
    ("pads of places from the chain", "B8 (B9 there), pads of places from the chain: the same", [falls(), falls("t")]),
    ("pads of Verdict from the chain", "B8 (B9 there), pads of Verdict from the chain: the same", [falls("verdict")]),
    ("keys of a round go", "B8 (B9 there), the keys of a round go: the same", [falls(), falls("t"), falls("verdict")]),
    ("a next key with no place", "B8 (B9 there), a next key also with no place: honest runs fail", [stalls(rest="first", flat=False, **ERASED)]),
    ("chains in memory only", "B8 (B11 there), chains in memory only, on a store that keeps what is written: " + PADS, [falls(), falls("t"), falls("restart")]),
]
IDLE = [
    ("parties once", "B8 (B2 there), each party once", [twice]),
    ("own salt of a fresh run", "B8 (B2 there), the own salt", [old_salts]),
    ("the pair key in the first key", "B8 (B4 there), the pair key alone", [between()]),
    ("size of a fresh run", "B8 (B2 there), 2f + 1 parties", [pairs_only]),
    ("all preparers in the run", "B8 (B5 there), all preparers alone", [three_only]),
    ("the name reads run and index", "B8 (B5 there), run and index in the name alone", [split_index]),
    ("size of a fresh run, all preparers in the run, the name reads run and index", "B8 (B2 and B5 there), these three together", [pairs_only]),
    ("index above", "B8 (B5 there), an index above all that were taken", [falls("again")]),
    ("a use for first keys", "B8 (B6 there), the use in the first key of an attempt", [falls()]),
    ("keys go at fail", "B8 (B7 there), the drop at fail", [falls("failed")]),
    ("no chain in a store that erases", "B8 (B11 there), chains in memory only, on a store whose copy steps with the chain", [falls(), falls("t"), falls("restart")]),
    ("keys go at a close", "B10, the drop at a close", [falls("closed")]),
]
