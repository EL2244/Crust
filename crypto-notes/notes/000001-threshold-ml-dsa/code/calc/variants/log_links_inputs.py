"""Gyre on a log with lasting links (proofs/gyre-async-links.md): the moves of Table 1 and limits, among them those of sections 7 and 9, played against Tables A to C. Rows and checks marked D play places of majority Moulin whose kept encapsulations take their coins from a hedge.

Run:  python3 log_links_inputs.py   (under one minute)

The parties are in _log_links_parties.py, whose head says what is ideal. Four parties stand in the order of their keys, and a dealing has degree 1. The network reads, changes and delivers all bytes.
A play reads messages, corrupt parties and what it is said to read later. It opens or seals a record only with secrets that follow from these.
The state of an honest party is read only to find its open connections and to judge the outcome, and it is written only by the fault that a play names.
A dealt value shows if two points that the view opens give the true value. A frame is false if an honest party took it from an honest sender that did not make it.
"""
import itertools
import sys

from _log_links_parties import *

SID, ids = b"session", itertools.count(1)
num, enc = lambda b: int.from_bytes(b, "little"), lambda v: v.to_bytes(8, "little")
junk = lambda n: dict(head=(), tag=n.rng.bytes(32), body=b"", k=0)
own = lambda n: n.keygen(n.show(n.rng.bytes(32)))


class World:
    def __init__(w, n, form="plain", bad=(), N=4):
        w.n, w.bad, w.cts, w.D = n, bad, {}, sorted((disk(n, form) for _ in range(N)), key=lambda d: d["vk"])
        w.com, w.M = tuple(d["vk"] for d in w.D), [machine(n) for _ in range(N)]; w.sess = dict(committee=w.com, target=()); w.P = [w.start(i) for i in range(N)]
    def ready(w, p, join=True): p.approve(committee=w.com, target=()); join and p.join(sid=SID, committee=w.com); return p
    def start(w, i, join=True): return w.ready(Process(w.n, w.D[i], w.M[i], i in w.bad), join)
    def again(w, *I, join=True):
        for i in I: w.P[i] = w.start(i, join)
    def fake(w, i):
        """A process of the network under the name of party i, with seeds and an identity key of its own."""
        d = next(d for d in iter(lambda: disk(w.n, w.D[i]["form"]), 0) if d["vk"] < w.com[i + 1]); p = w.ready(Process(w.n, d | dict(vk=w.D[i]["vk"], ns=w.D[i]["ns"]), corrupt=True)); p.true = d["vk"]; return p
    def link(w, a, b, tap=lambda s, m: m, hold=False, close=True):
        L, H = (x if isinstance(x, Process) else w.P[x] for x in (a, b)); c, w.log, w.trips = next(ids), {}, 3
        if close and H.id in L.live: L.closed(c=L.live[H.id])
        def see(s, m):
            w.log[s] = wire(m)
            if m and "capsule" in m: w.cts[L.id, H.id] = m["capsule"]["ct"]
            return m and tap(s, m)
        m = see(1, L.dial(c=c, pid=H.id, session=w.sess)); m = m and H.answer(c=c, **m)
        if m and "lacking" in m: w.trips = 5; m = L.lacking(c=c, **m); m = m and H.take_card(c=c, **m)
        m = see(2, m); m = see(3, m and L.take_answer(c=c, **m))
        if m and hold: return c
        more = m and m.pop("more"); m = m and H.take_zero(c=c, **m)
        if not m: L.closed(c=c); H.closed(c=c); return None
        w.give(H, c, more); w.give(L, c, m["more"]); return c
    def give(w, p, c, recs): return [p.take(c=c, **r) for r in recs]
    def join(w, d, tap=lambda s, m: m): return [w.link(min(d, j), max(d, j), tap) for j in range(len(w.P)) if j != d]
    def say(w, a, b, kind="deal", body=b"12345678", hand=True, sid=SID):
        c, recs = w.P[a].send(to=w.com[b], cls=1, name=(sid, kind, a, b), body=body) or (None, [])
        if hand: w.give(w.P[b], c, recs)
        return c, recs
    def deal(w, d):
        w.d, w.s, r = d, *map(int, w.n.rng.integers(PRIME, size=2))
        for j in range(len(w.P)):
            if j != d: w.say(d, j, body=enc((w.s + r * (j + 1)) % PRIME))
    def read(w, *I): [w.n.tell(w.D[i]["seed"], w.D[i]["sk"]) for i in I]
    def value(w):
        pts = sorted({h[2][3] + 1: num(x) for h, x in w.n.read() if h[2:] and h[2][1:3] == ("deal", w.d) and len(x) == 8}.items())
        return any((y * v - x * z) * pow(y - x, -1, PRIME) % PRIME == w.s for (x, v), (y, z) in itertools.combinations(pts, 2))
    def false(w): return any((v, p.vk, name, body) not in w.n.made for p in w.P if not p.corrupt for name, (v, body) in p.taken.items() if w.com.index(v) not in w.bad)
    def stalls(w, a, b): return not any(w.link(a, b) is not None for _ in range(3))
    def wait(w, a, b):
        """A wait passes at both ends. An end of a connection reaches the other end, and the dialer tries to dial."""
        [p.wait(c=c) for p in (w.P[a], w.P[b]) for c, x in list(p.conns.items()) if x["st"] == "open"]
        [p.closed(c=c) for p, q in ((w.P[a], w.P[b]), (w.P[b], w.P[a])) for c, x in list(p.conns.items()) if x["pid"] == q.id and c not in q.conns]; w.link(a, b, close=False)
    def stranger(w, i, j):
        """A dial to j in the name of i, on a connection of its own."""
        c, nl = next(ids), w.n.rng.bytes(64); return c, nl, w.P[j].answer(c=c, frm=w.P[i].id, nonce=nl)
    def names(w, i, j): return w.P[i].ns, w.P[i].id, w.P[j].id


def low_end(how):
    def run(n):
        w = World(n, bad=(3,)); w.link(0, 2, lambda s, m: None); card, f = w.log[1]["card"], w.fake(0)
        tap = dict(sig=lambda s, m: m, key=lambda s, m: m | dict(key=f.true) if s == 1 else m, old=lambda s, m: m | dict(card=m["card"] | dict(sig=card["sig"])) if s == 1 else m)[how]
        w.link(f, 2, tap); w.link(2, 3); w.deal(2); return w.value()
    return run
def high_end(how):
    def run(n):
        w = World(n, bad=(3,)); w.link(0, 2, lambda s, m: m if s == 1 else None); sig = w.log[2]["capsule"]["sig"]
        w.link(0, w.fake(2), lambda s, m: m | dict(capsule=m["capsule"] | dict(sig=sig)) if s == 2 and how == "old" else m); w.link(0, 3); w.deal(0); return w.value()
    return run
def probe(w, ct):
    """The corrupt party 3 reads a secret bit by bit, from the dials of party 0 after each restart."""
    n, bits = w.n, 0
    for t in range(256):
        w.again(0); c = next(ids); m = w.P[0].dial(c=c, pid=w.P[3].id, session=w.sess); x, nh, names = n.maul(ct, t), n.rng.bytes(64), w.names(0, 3)
        rec = n.seal(n.string(names, x, n.bit(t, 0), m["nonce"], nh), 1, 0, (), b"")
        bits |= (w.P[0].take_answer(c=c, nonce=nh, rec=rec, capsule=dict(ct=x, sig=n.sign(w.D[3]["sk"], *n.capsule(names, m["card"]["ek"], x)))) is None) << t
    return n.show(bits.to_bytes(32, "little"))
def one_key(n): w = World(n, bad=(3,)); w.join(0); w.deal(0); probe(w, w.cts[w.names(0, 2)[1:]]); return w.value()
def moved_card(n):
    w = World(n, bad=(3,)); w.link(0, 3); card = w.log[1]["card"]; w.link(2, 3); w.deal(2); c, nl = next(ids), n.rng.bytes(64)
    m = w.P[2].answer(c=c, frm=w.P[0].id, nonce=nl, card=card)
    if not m: return False
    ct, names = m["capsule"]["ct"], w.names(0, 2); K = probe(w, ct)
    w.P[2].take_zero(c=c, rec=n.seal(n.string(names, ct, K, nl, m["nonce"]), 0, 0, (), b"")); return w.value()
def restarts(n):
    """The first exchange is not weak, since the proof pays for it."""
    w = World(n, bad=(3,)); w.link(0, 2); first, n.weak = w.log[2]["capsule"]["ct"], 64
    for _ in range(400 * (first[0] % 64 > 0)):
        w.again(0, 2); w.link(0, 2)
        if w.log[2]["capsule"]["ct"][0] % 64 == 0: break
    n.weak = 0; w.link(0, 3); w.deal(0); return w.value()
def one_coin(n): w = World(n, bad=(0,)); w.join(2); w.deal(2); return w.value()
def copied(w, copy=True):
    """The corrupt party 0 shows party 2 the key of party 1 as its own."""
    w.link(1, 2, lambda s, m: None); ek = w.log[1]["card"]["ek"]
    w.link(0, 2, lambda s, m: m | dict(card=dict(ek=ek, sig=w.n.sign(w.D[0]["sk"], *w.n.card(w.names(0, 2), ek)))) if s == 1 and copy else m); return w.log[2]["capsule"]
def copied_key(n): w = World(n, bad=(0,)); copied(w); w.link(1, 2); w.link(2, 3); w.deal(2); w.say(1, 2); return w.value() or w.false() or (SID, "deal", 1, 2) not in w.P[2].taken
def moved_capsule(copy):
    def run(n): w = World(n, bad=(0,)); x = copied(w, copy); w.link(1, 2, lambda s, m: m | dict(capsule=x) if s == 2 else m); return w.stalls(1, 2)
    return run
def rerouted(n):
    """The listener takes a dial of party 1 for one of the corrupt party 0. Both ends of this link send in each of three waits."""
    w = World(n, bad=(0,)); copied(w); w.P[1].closed(c=w.link(1, 2))
    if w.link(1, 2, lambda s, m: m | dict(frm=w.P[0].id) if s == 1 else m) is None: w.link(1, 2)
    for t in range(3): w.say(1, 2, t); w.give(w.P[1], *w.say(2, 0, t, hand=False)); w.wait(1, 2)
    return (SID, 0, 1, 2) not in w.P[2].taken
def fault(i):
    def run(n): w = World(n); w.P[i].fault = True; return w.stalls(0, 1)
    return run
def forced(n): w = World(n); w.link(0, 1); m = w.log[1]; [w.P[1].answer(c=next(ids), **m) for _ in range(5)]; return len(n.capsules) == 6
def cut_dials(n): w = World(n); [w.link(0, 1, lambda s, m: None) for _ in range(5)]; return len(n.cards) == 5
def withdrawn(n):
    """The high end has started again, and its approval ends between the word lacking and the card."""
    w = World(n); a = w.P[0]; a.closed(c=w.link(0, 1)); w.again(1); b, c = w.P[1], next(ids)
    m = b.answer(c=c, **a.dial(c=c, pid=b.id, session=w.sess)); b.withdraw(); b.take_card(c=c, **a.lacking(c=c, **m)); return len(n.capsules) > 1
def crossing(n):
    w = World(n); a, b, c, d = w.P[0], w.P[1], next(ids), next(ids); x, y = a.dial(c=c, pid=b.id, session=w.sess), b.dial(c=d, pid=a.id, session=w.sess)
    x, y = x and b.answer(c=c, **x), y and a.answer(c=d, **y); x and a.take_answer(c=c, **x); y and b.take_answer(c=d, **y)
    [p.closed(c=e) for p in (a, b) for e in (c, d)]; return w.stalls(0, 1) and w.stalls(1, 0)
def resent(form):
    def run(n): w = World(n, form); c = w.link(0, 1); w.say(0, 1, "first"); [p.closed(c=c) for p in w.P]; w.say(0, 1, "second"); [w.link(0, 1) for _ in range(3)]; return len(w.P[1].taken) < 2
    return run
def overtaken(form):
    """All bytes arrive, in order on each connection. The dialer tries to dial at each turn, and the record 0 of a new dial passes the records of the link before it."""
    def run(n):
        w = World(n, form); w.say(0, 1, "first"); held = None
        for _ in range(6):
            c = w.link(0, 1, hold=True, close=False)
            if c: m = dict(w.log[3]); more = m.pop("more"); w.P[1].take_zero(c=c, **m)
            if held: w.give(w.P[1], *held)
            held = c and (c, more)
        return not w.P[1].taken
    return run
def self_card(n): w = World(n); a = w.P[0]; a.dial(c=next(ids), pid=a.id, session=w.sess); return any(x == y for x, y in n.cards)
def unapproved(both):
    """A dial to a party of another committee, under a session that names both ends or the peer alone."""
    def run(n):
        w, v = sorted((World(n), World(n)), key=lambda x: x.com[0]); a, b = w.P[0], v.P[3]
        a.dial(c=next(ids), pid=b.id, session=dict(committee=w.com, target=v.com) if both else v.sess); return any(not a.listed(y) for _, y in n.cards)
    return run
def foreign(n): w = World(n, bad=(3,)); w.sess = World(n).sess; w.join(0); w.deal(0); return w.value() or w.false() or any(not w.P[0].listed(y) for _, y in n.cards)
def outsider(n):
    w = World(n); d = next(d for d in iter(lambda: disk(n, "plain"), 0) if d["vk"] < w.com[3]); w.link(w.ready(Process(n, d, corrupt=True)), 3); return len(n.capsules) > 0
def orders(n):
    w = next(w for w in iter(lambda: World(n, N=2), 0) if w.com[0][::-1] > w.com[1][::-1]); w.P[1].build = 1; return w.stalls(0, 1) and w.stalls(1, 0)
def late(d, tap=None, first=False, source=False, form="mixed"):
    """Nobody is corrupt. Party d deals, and the disks of parties 1 and 2 are read after the session."""
    def run(n):
        w = World(n, form); w.P[d].open_source = source
        if first: w.deal(d)
        w.join(d, tap(n) if tap else lambda s, m: m)
        if not first: w.deal(d)
        w.read(1, 2); return w.value()
    return run
plainly = lambda n: lambda s, m: m | dict(form="plain") if s == 1 else m
swapped = lambda n: lambda s, m: m | dict(ek2=own(n)[0]) if s == 2 else m
other_ct = lambda n: lambda s, m: m | dict(ct2=n.encaps(own(n)[0], n.show(n.rng.bytes(32)))[0]) if s == 3 else m
def machines(n): w = World(n); w.join(0); w.deal(0); n.show([w.M[1], w.M[2]]); return w.value()
def own_ct(then):
    """The network dials the dealer in the name of its peers, and encapsulates to the fresh key by itself."""
    def run(n):
        w = World(n, "mixed", () if then else (0,)); w.join(3); w.deal(3)
        for i in (1, 2):
            c, nl, m = w.stranger(i, 3); ct = w.cts[w.names(i, 3)[1:]]; ct2, K2 = n.encaps(m["ek2"], n.show(n.rng.bytes(32)))
            w.P[3].take_zero(c=c, ct2=ct2, rec=n.seal(n.string(w.names(i, 3), ct, n.rng.bytes(32), nl, m["nonce"], m["ek2"], ct2, K2), 0, 0, (), b""))
        if then: w.read(1, 2)
        return w.value()
    return run
def many_cts(junk_first):
    """The network probes the fresh key of two listeners, bit by bit. With junk_first it starts on a record that fails."""
    def run(n):
        w = World(n, "mixed"); w.deal(0)
        for j in (1, 2):
            c = w.link(0, j, hold=True); a, b, m = w.log[1], w.log[2], w.log[3]; w.read(j); ct, bits = b["capsule"]["ct"], 0; K = n.secret(a["card"]["ek"], ct)
            if junk_first: w.P[j].take_zero(c=c, ct2=n.maul(m["ct2"], 0), rec=junk(n))
            for t in range(256):
                x = n.maul(m["ct2"], t); S = n.string(w.names(0, j), ct, K, a["nonce"], b["nonce"], b["ek2"], x, n.bit(t, 0))
                bits |= (w.P[j].take_zero(c=c, ct2=x, rec=n.seal(S, 0, 0, (), b"")) is None) << t
            n.show(bits.to_bytes(32, "little"))
        return w.value()
    return run
def zero_again(form):
    """The network holds record 1 back, and hands over record 0 of the dialer again in its place."""
    def run(n):
        w = World(n, form); c = w.link(0, 1); z = {f: x for f, x in w.log[3].items() if f != "more"}; w.say(0, 1, "first", hand=False); w.P[1].take_zero(c=c, **z); w.say(0, 1, "second"); return bool(w.P[1].handed)
    return run
def ends_live(how):
    def run(n):
        w = World(n); w.link(0, 1); c = w.link(0, 1); a, z = w.log[1], w.log[3]
        if how == "replay": d = next(ids); w.P[1].answer(c=d, **a); w.P[1].take_zero(c=d, rec=z["rec"])
        else: d, _, m = w.stranger(0, 1); w.P[1].take_zero(c=d, rec=m["rec"] if how == "reflect" else junk(n))
        return any(list(p.live.values()) != [c] for p in w.P[:2])
    return run
def recorded(n): w = World(n); w.link(0, 1); c = w.link(0, 1); m = w.log[2]; w.P[0].closed(c=c); w.link(0, w.fake(1), lambda s, x: m if s == 2 else x, hold=True); return bool(w.P[0].live)
def again(how, empty=False):
    """With empty the frames are hellos of several sessions, whose bodies are empty."""
    def run(n):
        w = World(n); w.link(0, 1); [w.P[1].join(sid=SID + bytes([i]), committee=w.com) for i in range(2)]; say = (lambda i, hand: w.say(0, 1, "hello", b"", hand, SID + bytes([i]))) if empty else lambda i, hand: w.say(0, 1, i, hand=hand)
        out = [say(i, how != "loss" or i > 0) for i in range(WRAP if how == "wrap" else 2)]
        if how != "loss": w.give(w.P[1], *out[0])
        heads = [h for _, h, _ in w.P[1].handed]; return len(heads) > len(set(heads)) or how == "loss" and bool(heads)
    return run
def changed(f):
    def run(n): w = World(n); w.link(0, 1); c, (r,) = w.say(0, 1, hand=False); w.P[1].take(c=c, **(r | f(n, r))); return w.false()
    return run
other_head = changed(lambda n, r: dict(head=(1, 8, (SID, "give", 0, 1))))
def moved_hello(n):
    """A hello of one session comes under the name of another session."""
    w = World(n); w.P[1].join(sid=b"another", committee=w.com); w.link(0, 1); c, (r,) = w.say(0, 1, "hello", b"", False)
    w.P[1].take(c=c, **(r | dict(head=(1, 0, (b"another", "hello", 0, 1))))); return w.false()
def copies(splice):
    def run(n):
        w = World(n); w.link(0, 1); twin, x, y = w.P[0].copy(), b"aaaabbbb", b"ccccdddd"; c, a = w.say(0, 1, body=x, hand=False); w.P[0] = twin; _, b = w.say(0, 1, body=y, hand=False)
        if not splice: return xor(a[0]["body"], b[0]["body"]) == xor(x, y)
        w.give(w.P[1], c, [a[0], b[1]] if len(a) > 1 else [a[0] | dict(body=a[0]["body"][:4] + b[0]["body"][4:])]); return w.false()
    return run
def back(n):
    """A frame with a body is handed back to its sender. The move works if the carrier passes it on."""
    w = World(n); w.link(0, 1); c, r = w.say(1, 0, hand=False); w.give(w.P[1], c, r); return bool(w.P[1].handed)
def dropped_by(p, drop): n = Links(0, drop); return p(n) and [r for _, _, r in n.refused]
def crossed(n):
    """Two frames cross at one count."""
    w = World(n); w.link(0, 1); x, y = b"aaaabbbb", b"ccccdddd"; a, b = w.say(0, 1, body=x)[1], w.say(1, 0, body=y)[1]; return xor(a[0]["body"], b[0]["body"]) == xor(x, y)
def renamed(cls=1, body=b"false", name=(SID, "deal", 0, 1)):
    def run(n): w = World(n, bad=(3,)); w.link(1, 3); c, r = w.P[3].send(to=w.com[1], cls=cls, name=name, body=body); w.give(w.P[1], c, r); return w.false()
    return run
def aside(w, a, b): c = next(ids); m = w.P[b].side_answer(c=c, **w.P[a].side_dial(c=c, to=w.com[b])); z = w.P[a].side_take(c=c, **m); w.P[b].side_end(c=c, **z); return c, m["ek"], z["ct"]
def weak_side(send):
    def run(n):
        w = World(n, bad=(3,)); w.join(0); n.weak = 64; c, ek, ct = next(x for x in iter(lambda: aside(w, 0, 1), 0) if x[2][0] % 64 == 0)
        if send: w.deal(0); return w.value()
        w.P[0].take(c=c, **n.seal(((n.secret(ek, ct),), (ek, ct)), 1, 1, (1, 5, (SID, "deal", 1, 0)), b"false")); return w.false()
    return run
def side_coin(n):
    w = World(n, bad=(3,)); aside(w, 0, 3); c, ek, ct = aside(w, 0, 1)
    w.P[0].take(c=c, **n.seal(((n.secret(ek, ct),), (ek, ct)), 1, 1, (2, 5), b"false")); return bool(w.P[0].entries)
def memories(cut):
    def run(n):
        w = World(n, "mixed"); cs = w.join(0); w.deal(0)
        if cut: [p.closed(c=c) for c in cs for p in w.P]
        [p.erase(sid=SID) for p in w.P]; n.show([w.P[1].memory(), w.P[2].memory()]); return w.value()
    return run
def sent_late(started, held=0, waits=0):
    """The receivers have erased the session or have started again, and the dealer sends its frames again before it erases. The network holds back the end of the connections and some records, and hands over one record after each wait."""
    def run(n):
        w = World(n, "mixed"); w.join(0); w.deal(0)
        if started: w.again(1, 2, 3, join=False)
        else: [p.erase(sid=SID) for p in w.P[1:]]
        cs = w.join(0); more = [[w.say(0, j, t, hand=False) for j in (1, 2)] for t in range(held)]; w.P[0].erase(sid=SID)
        for t in range(waits):
            for j in (1, 2): w.P[j].wait(c=cs[j - 1]); t < held and w.give(w.P[j], *more[t][j - 1])
        n.show([w.P[1].memory(), w.P[2].memory()]); return w.value()
    return run
def owed(n): w = World(n, "mixed"); w.join(0); w.deal(0); [p.erase(sid=SID) for p in w.P]; w.bad = (1, 2); w.again(1, 2); w.link(0, 1); w.link(0, 2); return w.value()
def stuck(n):
    """The source of the dealer gives the same bytes at each draw. Its peers are read after the session, and it dials them again."""
    w = World(n, "mixed"); x = n.rng.bytes(64); w.P[0].draw = lambda: x
    w.join(0); w.deal(0); [p.erase(sid=SID) for p in w.P]; w.bad = (1, 2); w.again(1, 2); w.link(0, 1); w.link(0, 2); return w.value()
def stuck_high(each):
    """The dealer listens. Its source is stuck at each draw, or at the draw of rule 7 alone. Its peers are read after the session, and the network probes the fresh key under the old nonce."""
    def run(n):
        w = World(n, "mixed"); x, turn, logs = n.rng.bytes(64), itertools.count(), {}; w.P[3].draw = lambda: x if next(turn) % 2 or each else n.rng.bytes(64)
        for j in range(3): w.link(j, 3); logs[j] = dict(w.log)
        w.deal(3); [p.erase(sid=SID) for p in w.P]; w.read(1, 2)
        for j in (1, 2):
            a, b, m = logs[j][1], logs[j][2], logs[j][3]; ct, bits = b["capsule"]["ct"], 0; K = n.secret(a["card"]["ek"], ct)
            for t in range(256):
                c = next(ids); r = w.P[3].answer(c=c, frm=w.P[j].id, nonce=a["nonce"]); y = n.maul(m["ct2"], t); S = n.string(w.names(j, 3), ct, K, a["nonce"], r["nonce"], r["ek2"], y, n.bit(t, 0))
                bits |= (w.P[3].take_zero(c=c, ct2=y, rec=n.seal(S, 0, 0, (), b"")) is None) << t
            n.show(bits.to_bytes(32, "little"))
        return w.value()
    return run
def one_lost(then):
    """One record is lost, and then all bytes arrive. No record follows, or one, or one from each end in each of four waits."""
    def run(n):
        w = World(n); w.link(0, 1); w.say(0, 1, "first", hand=False)
        if then != "none": w.say(0, 1, "second")
        for t in range(4):
            if then == "both": w.say(0, 1, t); w.say(1, 0, t)
            w.wait(0, 1)
        return (SID, "first", 0, 1) not in w.P[1].taken
    return run
def on_strict(drop): n = Links(0, drop); n.strict = True; return one_lost("both")(n)
def plain_read(n): w = World(n, bad=(3,)); w.join(0); w.deal(0); return w.value()
def twins(n): w = World(n); t = w.start(0); w.link(0, t); c, r = w.P[0].send(to=w.com[0], cls=1, name=(SID, "deal", 0, 0), body=b"x"); w.give(t, c, r); return bool(t.taken)
def short(field, form="plain"):
    """A corrupt peer of party 1 sends a value of another length on its own link, and forms signature, strings and records on this value. It knows the secret of a short key or ciphertext.
    Party 1 then deals with no new dial. n.carried says whether a frame crossed this link."""
    def run(n):
        bad = 0 if field in ("nl", "card", "ct2") else 3; w, x = World(n, form, (bad,)), bytes(9); p, sk, pid, names = w.P[bad], w.D[bad]["sk"], w.P[1].id, w.names(min(1, bad), max(1, bad))
        n.sks[x] = n.show(n.rng.bytes(32)); [w.link(min(1, j), max(1, j)) for j in range(4) if j not in (1, bad)]
        def cut(at, m):
            y, k = p.conns.get(max(p.conns, default=0)), p.kept.get(pid)
            if at == 1 and field == "nl": y["nl"] = x; return m | dict(nonce=x)
            if at == 1 and field == "card": return m | dict(card=dict(ek=x, sig=n.sign(sk, *n.card(names, x))))
            if at == 2 and field == "card": ct = m.pop("capsule")["ct"]; p.keep(pid, vk=w.com[1], ct=ct, K=n.secret(x, ct)); y["card"] = False
            if at == 2 and field == "nh": y["nh"] = m["nonce"] = x
            if at == 2 and field == "capsule": ek = w.log[1]["card"]["ek"]; k.update(ct=x, K=n.show(n.rng.bytes(32))); n.kem[ek, x] = k["K"]; m["capsule"] = dict(ct=x, sig=n.sign(sk, *n.capsule(names, ek, x)))
            if at == 2 and field == "ek2": w.ek2, y["ek2"], m["ek2"] = y["ek2"], x, x
            if at == 2 and bad: y["S"] = n.string(names, k["ct"], k["K"], y["nl"], y["nh"], y["ek2"]); m["rec"] = n.seal(y["S"], 1, 0, (), b"")
            if at == 3 and field == "ek2": n.kem[w.ek2, m["ct2"]] = n.secret(x, m["ct2"])
            if at == 3 and field == "ct2":
                a = w.log[2]; K2 = n.kem[a["ek2"], x] = n.show(n.rng.bytes(32)); y["S"] = n.string(names, k["ct"], k["K"], y["nl"], a["nonce"], a["ek2"], x, K2); m.update(ct2=x, rec=n.seal(y["S"], 0, 0, (), b""))
            return m
        c = w.link(min(1, bad), max(1, bad), cut); w.deal(1); n.carried = any(e == c for e, _, _ in p.handed); return w.value() or w.false()
    return run
def full_zero(n): w = World(n); w.link(0, 1); c, (r,) = w.say(1, 0, hand=False); w.P[0].closed(c=c); return w.link(0, 1, lambda s, m: m | dict(rec=r) if s == 2 else m) is not None or w.false()
def own_zero(n):
    """The corrupt party 3 puts a frame in the name of party 0 into its record 0, on the true string."""
    w = World(n, bad=(3,)); w.link(1, 3, lambda s, m: m | dict(rec=n.seal(w.P[3].conns[max(w.P[3].conns)]["S"], 1, 0, (1, 5, (SID, "deal", 0, 1)), b"false")) if s == 2 else m); w.join(0); w.deal(1); return w.value() or w.false()


def seated(n, bad=(3,), hosts={}, cells=True):
    P = [Place(n, hosts.get(i), i in bad) for i in range(4)]; lst = tuple(p.line for p in P); [p.seat(lst, [n.rng.bytes(32) for _ in P] if cells else None) for p in P]; return P, lst
def repair(P, lst, u, j): return P[u].take(**P[j].serve(**P[u].request(lst=lst, j=j)))
def shown(n, P): return sum(h == (0, 1) and P[0].cells[1] in x for h, x in n.read())
def opened(n, P): return shown(n, P) > 0
def copying(n, P, A):
    """A list whose first line shows the KEM key of place 1 beside the link key of the cheater. The cheater asks place 0 on this line, with any bytes as its request."""
    B, num = ((P[1].ek,) + P[3].line[1:],) + tuple(Place(n).line for _ in range(3)), itertools.count(1)
    def ask(r): k = next(num); return P[0].serve(req=r, frm=(B, 0), num=k, sig=n.sign(P[3].sk, "request", (B, 0), (A, 0), k, r))
    return B, ask
def in_turn(n):
    P, A = seated(n); _, ask = copying(n, P, A); r = (bytes(32), bytes(32)); a = ask(r)["ans"]["cell"]; [p.restart(build=1, agreed=1) for p in P]; x, cell = xor(a, ask(r)["ans"]["cell"]), [1]
    for b in x[:32]: cell.append(b ^ cell[-1])
    return bytes(cell[1:]) == P[0].cells[1]
def listed_twice(n):
    P, A = seated(n); repair(P, A, 1, 0); B, _ = copying(n, P, A); leaf = P[0].round0(inv="move", lst=B)[0]
    P[0].dispute(inv="move", j=0, sig=n.sign(P[3].sk, "dispute", "move", leaf, 0)); return opened(n, P)
def two_places(n): host = {}; past, _ = seated(n, (), {0: host}); P, A = seated(n, hosts={0: host}); past[0].read(); repair(P, A, 1, 0); return opened(n, P)
def picked_source(n): P, A = seated(n); repair(P, A, 1, 0); P[0].round0(inv="run", lst=A, source=joined(0, (A, 0), (A, 1), A[1][0])); return opened(n, P)
def on_joined(drop): n = Links(0, drop); n.joined = True; return picked_source(n)
def place_restarts(n):
    P, A = seated(n); _, ask = copying(n, P, A); first, n.weak = ask((bytes(32), bytes(32)))["ans"]["ct"], 64
    for _ in range(400 * (first[0] % 64 > 0)): P[0].restart(); ask((bytes(32), n.rng.bytes(32)))
    return opened(n, P)
def coins(how):
    """Place 1 repairs, all places start again, and a run follows. With after the cheater asks for the cell once more before the run."""
    def run(n):
        P, A = seated(n); _, ask = copying(n, P, A); repair(P, A, 1, 0); [p.restart() for p in P]
        if how in ("build", "after"): P[1].restart(build=1)
        if how == "after": ask((bytes(32), bytes(32)))
        leaf = P[0].round0(inv="run", lst=A)[1]
        P[0].disclose(inv="run") if how == "ask" else P[0].dispute(inv="run", j=1, sig=bytes(32) if how == "forge" else P[1].round1(inv="run", leaf=leaf))
        return opened(n, P)
    return run
def faulty(fault):
    """The number of cells that open, one from before a run and one from after it, if the honest place 1 disputes by a fault."""
    n = Links(0); P, A = seated(n); repair(P, A, 1, 0); P[1].fault = fault
    P[0].dispute(inv="run", j=1, sig=P[1].round1(inv="run", leaf=P[0].round0(inv="run", lst=A)[1])); [p.restart() for p in P]; repair(P, A, 1, 0); return shown(n, P)
def target_disks(n):
    """Place 0 deals a value at degree 1 to a new committee under run keys, nobody stores it, and two disks of this committee are read later."""
    (P, A), (Z, B), (s, r) = seated(n, ()), seated(n, (), cells=False), map(int, n.rng.integers(PRIME, size=2)); P[0].round0(inv="move", lst=B)
    [P[0].deal(inv="move", j=j, leaf=z.round0(inv="move", lst=A)[0], point=enc((s + r * (j + 1)) % PRIME)) for j, z in enumerate(Z)]; [p.restart() for p in P + Z]; Z[0].read(); Z[1].read()
    x = {h[1]: num(b) for h, b in n.read()}; return len(x) == 2 and (2 * x[0] - x[1]) % PRIME == s
def forged(n, u, B):
    """The network answers three requests of u with claims, under the best tags that its view gives and with no link key of B."""
    for j in range(3): r = u.request(lst=B, j=j); r and u.take(req=r["req"], ans=dict(claim=True), tag=n.F(n.secret(B[j][0], r["req"][0]), "tag", r["req"], u.ek, dict(claim=True)), sig=bytes(32))
def new_build(n):
    P, _ = seated(n, ()); Z, B = seated(n, (), cells=False); [z.restart(build=1) for z in Z]; leaves = P[0].round0(inv="move", lst=B)
    [P[0].dispute(inv="move", j=j, sig=Z[j].round1(inv="move", leaf=leaves[j])) for j in range(3)]; P[0].restart(); forged(n, P[0], B); return not P[0].row
def torn(n): P, A = seated(n); P[0].hedge = n.show(bytes(64)); P[0].restart(); P[0].serve(**P[1].request(lst=A, j=0)); return opened(n, P)
def paced(n):
    host = {}; P, A = seated(n, hosts={1: host}); Z, B = seated(n, (), {1: host}, False)
    return not any([P[0].serve(**x.request(lst=A, j=0), tick=t) for x in (Z[1], P[1])][1] for t in range(3))
def two_lines(n):
    host = {}; P, A = seated(n); Z, B = seated(n, (), {0: host}, False); Y, C = seated(n, (), {0: host}, False)
    return not any([x[0].serve(**P[1].request(lst=l, j=0), tick=t) for x, l in ((Z, B), (Y, C))][1] for t in range(3))
def claims(how):
    """A machine holds a place of an earlier committee and a place of a later one. The earlier place falls, or its disk is read, or the network alone answers the later place. No place of B holds a row."""
    def run(n):
        host = {}; past, _ = seated(n, (), {0: host}); P, _ = seated(n, (), {0: host}); _, B = seated(n, (), cells=False); u = P[0] if how == "network" else past[0]
        if how != "network": u.falls() if how == "falls" else u.read()
        forged(n, u, B); P[0].look(); return not P[0].row
    return run


PROBES = [many_cts(False), many_cts(True)]
TABLE = [
    ("form from ns", "the form from ns (late read)", [late(0, plainly)]), ("seed from disk", "the link seed from the disk (machines read)", [machines]), ("memory only", "no copy on a lasting medium (machines read)", [machines]),
    ("key from record", "the peer's key from the record", [low_end("key")]), ("order of keys", "one order of keys (stall)", [orders]), ("ends", "the test on the ends (stall)", [crossing]),
    ("not own, ends", "the own digest and the ends (count)", [self_card]), ("one dial", "one dial or link for a peer (delay, stall)", [overtaken("plain"), overtaken("mixed")]),
    ("listed peer, approval at the card", "a listed peer and approval at the card (count)", [unapproved(True)]), ("listed peer, approval at the card, session names both", "the same and the session that names both (count)", [unapproved(False)]),
    ("listed peer, approval at the capsule", "a listed peer and approval at the capsule (cost)", [outsider]), ("approval at the capsule", "approval at the capsule, withdrawn between lacking and the card (cost)", [withdrawn]),
    ("key from seed", "the key from the link seed (weak KEM)", [restarts]), ("coins from seed", "coins from the link seed (weak KEM)", [restarts]),
    ("key for each peer", "a key for each peer (probed KEM)", [one_key]), ("card names receiver", "the receiver in the card (probed KEM)", [moved_card]),
    ("card signature", "the signature on a card", [low_end("sig")]), ("card covers key", "the key in the card's text", [low_end("old")]),
    ("names in coins, key in coins", "names and key in the coins", [one_coin]), ("names in coins, names in the string", "names in coins and string (both ends send in each wait, stall)", [rerouted]),
    ("twice", "computing twice (one fault, stall)", [fault(0), fault(1)]), ("keep the first", "keeping the first (cost)", [forced, cut_dials]),
    ("capsule signature", "the signature on a capsule", [high_end("sig")]), ("capsule covers ct", "the ciphertext in the capsule's text", [high_end("old")]), ("capsule names low end", "the low end in the capsule (stall)", [moved_capsule(True)]),
    ("own draw for the key", "a draw of its own for the fresh key (late read)", [late(0)]), ("own draw for the coins", "a draw of its own for the fresh coins (late read)", [late(3)]),
    ("seed in fresh part", "the link seed in the fresh part (known source, late read)", [late(0, source=True), late(3, source=True)]),
    ("handshake in fresh-coin", "the handshake in the fresh coins (stuck source, late read)", [stuck]), ("handshake in fresh-key", "the handshake in the fresh key (probed KEM, one stuck draw, late read)", [stuck_high(False)]),
    ("K in the string", "K in the string", [plain_read]), ("K in the full string", "K in the full string", [own_ct(False)]),
    ("fresh secret in the string", "the fresh secret in the string (late read)", [late(0), late(3)]), ("fresh key in the string", "the fresh key in the string (late read)", [late(0, swapped, True)]),
    ("dialer nonce", "the dialer's nonce (a link on recorded bytes)", [recorded]), ("listener nonce", "the listener's nonce (live link ended)", [ends_live("replay")]),
    ("record 0 at the dialer", "record 0 at the dialer (late read)", [late(0, swapped, True)]), ("record 0 at the listener", "record 0 at the listener (late read; live link ended)", [own_ct(True), ends_live("junk")]),
    ("one decapsulation, record 0 once, refusal ends", "one decapsulation, record 0 once and the end at a refusal (probed KEM, late read)", PROBES),
    ("record 0 once", "record 0 once (plain form, loss)", [zero_again("plain")]), ("record 0 once, one decapsulation", "record 0 once and one decapsulation (mixed form, loss)", [zero_again("mixed")]), ("replace at open", "a link replaces another only at open (live link ended)", [ends_live("junk")]),
    ("listener waits", "the listener waits for record 0 (late read)", [late(3, first=True)]),
    ("frames leave on no side link", "frames leave on no side link (weak KEM)", [weak_side(True)]), ("side link takes class 2", "a side link takes class 2 only (weak KEM)", [weak_side(False)]),
    ("inputs of side coins", "the inputs of side coins (false entry)", [side_coin]), ("whole message", "one record for a message (copies)", [copies(True)]), ("pad reads tag", "the pad reads the tag (copies)", [copies(False)]),
    ("tag", "the tag", [changed(lambda n, r: dict(body=bytes(8)))]), ("head in tag", "the head in the tag (empty body)", [moved_hello]), ("head in tag, head in pad", "the head in tag and pad", [other_head]),
    ("tag before library", "nothing before the tag (a changed body; a head above the cap)", [changed(lambda n, r: dict(body=bytes(8))), changed(lambda n, r: dict(head=(1, CAP + 1, r["head"][2])))]), ("direction in tag", "the direction in the tag (live link ended)", [ends_live("reflect")]),
    ("own count", "the own count (repeat)", [again("repeat")]), ("count in tag", "the count in the tag (empty bodies; loss, repeat)", [again("loss", True), again("repeat", True)]),
    ("count in tag, count in pad", "the count in tag and pad (loss, repeat)", [again("loss"), again("repeat")]), ("count ends", "the end of the count (repeat)", [again("wrap")]),
    ("sender from link", "the sender from the link", [renamed()]), ("R4", "R4 in the library", [renamed()]), ("library ends no link", "no verdict of the library ends a link (stall)", [resent("plain"), resent("mixed")]),
    ("refusal ends", "the end at a refusal (one lost record, both ends send in each wait, stall)", [one_lost("both")]), ("a wait ends a link", "the end at a wait (one lost record that no other follows, stall)", [one_lost("none")]),
    ("erase at the end", "erasure at the end of a link (memory read)", [memories(True)]), ("erasure ends links", "erasure ends links (memory read)", [memories(False)]),
    ("erase fresh bytes", "erasure of fresh bytes (memory read)", [memories(False)]), ("drop what is owed", "messages of an erased session (late read)", [owed]),
    ("hedge for one place", "D: a hedge for one place", [two_places]), ("coins from hedge", "D: coins from the hedge (weak KEM)", [place_restarts]), ("receiver in coins", "D: the receiver's place in the coins", [listed_twice]), ("release in coins", "D: the release in the coins (two builds in turn)", [in_turn]),
    ("no request for coins", "D: no request for coins", [coins("ask")]), ("dispute signature", "D: the signature on a dispute", [coins("forge")]),
    ("one build", "D: one build (cell)", [coins("build")]), ("one build, coins from hedge", "D: one build, with coins in memory (a cell asked after the drop)", [coins("after")]), ("check value", "D: the check value (torn hedge)", [torn]),
    ("claims for the asker", "D: claims count for the place that asked (a place falls, row erased)", [claims("falls")]), ("claims for the asker, link of an answer", "D: the same and the link of an answer (a hedge is read, row erased)", [claims("read")]),
    ("answer tag, link of an answer", "D: the tag and the link of an answer (row erased)", [claims("network")]), ("one build, link of an answer", "D: one build and the link of an answer (row erased)", [new_build]),
    ("pace by place", "D: the pace counts the places that ask (stall)", [paced]), ("pace by pair", "D: the pace counts the places that answer (stall)", [two_lines])]
SHORT = [("nonce length", "the length of a nonce", [short("nl"), short("nh")]), ("form of key", "the form of the key", [short("card")]), ("length of ct", "the length of the ciphertext", [short("capsule")]),
         ("form of fresh key", "the form of the fresh key", [short("ek2", "mixed")]), ("length of fresh ct", "the length of the fresh ciphertext", [short("ct2", "mixed")])]
IN_PAD = ["direction in pad", "count in pad", "head in pad"]
PADS = [(back, ["direction in pad", "direction in tag"]), (again("loss"), ["count in pad", "count in tag"]), (again("repeat"), ["count in pad", "count in tag"]), (other_head, ["head in pad", "head in tag"]),
        (crossed, ["direction in pad", "head in pad", "pad reads tag"])]      # each try with the rules that stop it
IDLE = [
    ("not own", "the test on the own digest alone", [twins, self_card]), ("session names both", "the session that names both", [unapproved(False), foreign]),
    ("listed peer", "a listed peer alone", [unapproved(True), outsider]), ("approval at the card", "approval at the card alone", [unapproved(True)]), ("approval at the capsule", "approval at the capsule alone, while approvals last", [outsider]),
    *SHORT,
    ("names in coins", "names in the coins alone", [one_coin, copied_key]), ("key in coins", "the key in the coins alone", [one_coin, copied_key]), ("capsule covers key", "the key in the capsule's text", [moved_capsule(False), high_end("old")]),
    ("names in the string", "names in the string alone", [rerouted, copied_key]), ("ct in the string", "the ciphertext in the string", [plain_read, rerouted]), ("fresh ct in the string", "the fresh ciphertext in the string", [late(0, other_ct, True), own_ct(True)]),
    ("empty record", "an empty record 0", [full_zero, own_zero]), ("head form", "class and cap", [renamed(7), renamed(body=bytes(CAP + 1))]),
    ("one decapsulation", "one decapsulation alone", PROBES + [zero_again("mixed")]),
    (", ".join(IN_PAD), "direction, count and head in the pad", [p for p, _ in PADS]),
    ("sender in coins", "D: the sender's place in the coins", [listed_twice, two_places]), ("receiver key in coins", "D: the key in the coins", [listed_twice]),
    ("label of its own", "D: a label of its own (a source gives the bytes of the input of coins)", [picked_source]),
    ("one build, coins from hedge", "D: one build and coins from the hedge, on a cell from before the drop", [coins("build")]),
    ("claims for the asker", "D: claims for the place that asked alone, on a read hedge", [claims("read")]), ("answer tag", "D: the tag on an answer alone", [claims("network")]), ("one build", "D: one build alone, on false claims", [new_build]),
    ("link of an answer", "D: the link of an answer alone", [claims("read"), claims("network"), new_build])]


def honest(form, N):
    def run(n):
        w = World(n, form, N=N); trips = {}
        for name, who in (("first", ()), ("again", ()), ("low end started", range(N - 1)), ("high end started", (N - 1,))):
            w.again(*who); w.link(0, N - 1); trips[name] = w.trips
        cts = {w.P[0].kept[w.P[N - 1].id]["ct"], w.P[N - 1].kept[w.P[0].id]["ct"]} | {c for e, c in n.kem if e == w.P[0].own[w.P[N - 1].id]["ek"]}
        w.deal(1); [w.link(a, b) for a, b in itertools.combinations(range(N), 2)]; w.deal(0); w.deal(N - 1); first = len(n.refused); w.link(0, 1); w.say(0, 1, "more"); aside(w, 0, 1); c, r = w.P[1].side_send(to=w.com[0], body=b"entry"); w.give(w.P[0], c, r)
        taken, seen = sum(len(p.taken) for p in w.P), len(n.read())
        print("%s form, %d parties: %d of %d frames taken, %d read by the network, %d refusals, %d repeats dropped after one more dial, %d ciphertext for a pair over four dials, messages of a dial %s" % (form, N, taken, 3 * N - 2, seen, first, len(n.refused), len(cts), trips))
        return taken == 3 * N - 2 and {r[1:] for r in n.refused} == {("frame", "name")} and not (seen or first or w.false()) and len(cts) == 1 and list(trips.values()) == [3, 3, 3, 5] and w.P[0].entries == [(w.com[1], b"entry")]
    return run
def honest_places(n):
    P, A = seated(n, ()); first = [p.round0(inv="one", lst=A) for p in P]; good = all(P[j].round1(inv="one", leaf=x) == "good" for r in first for j, x in r.items())
    [p.restart() for p in P]; same = all(p.round0(inv="two", lst=A)[j][0] == x[0] for p, r in zip(P, first) for j, x in r.items())
    [p.restart(build=1, agreed=1) for p in P]; good = good and all(P[j].round1(inv="new", leaf=x) == "good" for p in P for j, x in p.round0(inv="new", lst=A).items())
    return good and same and all(repair(P, A, u, j) for u in range(4) for j in range(4) if u != j) and all(p.row for p in P) and not (n.read() or n.refused)


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    check("in the plain form two disks open a recorded dealing, by design", late(0, form="plain")(Links(0)) and late(3, form="plain")(Links(1)))
    check("in the mixed form two memories open frames that came again after their receivers had erased or had started again, which is a limit", sent_late(False)(Links(0)) and sent_late(True)(Links(1)))
    ends = [next(t for t in range(9) if not sent_late(False, held, t)(Links(0))) for held in range(4)]
    check("these frames close when a wait ends the links, after %s waits with 0 to 3 records held back" % ", ".join(map(str, ends)), ends == [2, 3, 4, 5])
    check("with a stuck source at a listener a probed KEM shows the value under all rules, which is a limit", stuck_high(True)(Links(0)))
    check("D: two disks of a target open a recorded dealing under all rules, and not with coins in memory", target_disks(Links(0)) and not target_disks(Links(0, ["coins from hedge"])))
    check("D: a faulty dispute, outside the model, opens %d cells of 2, and %d open with no fault" % (faulty(True), faulty(False)), (faulty(True), faulty(False)) == (2, 0))
    controls(check, TABLE, IDLE, [honest("plain", 4), honest("mixed", 4), honest("plain", 7), honest("mixed", 7), honest_places], Links)
    check("the probe of a fresh key fails with any two of its three rules dropped", not any(p(Links(i, two)) for two in itertools.combinations(("one decapsulation", "record 0 once", "refusal ends"), 2) for p in PROBES for i in range(4)))
    check("control: on a PRF that joins its parts the try on the label works with the label dropped, and fails with it", on_joined(["label of its own"]) and not on_joined([]))
    check("control: four tries on the pad work once their field leaves pad and tag, and the fifth once direction, head and tag leave the pad; each fails with one of its rules kept", all(p(Links(0, r)) and not any(p(Links(0, set(r) - {x})) for x in r) for p, r in PADS))
    check("the frame that is handed back to its sender then passes the carrier, and R4 drops it", dropped_by(*PADS[0]) == ["R4"])
    check("control: if only a record whose tag passes starts a wait again, the move on the end at a refusal fails", not on_strict(["refusal ends"]))
    check("with no end at a refusal and no traffic after the second record, a wait ends the link and the lost frame comes late; with no end at a wait either it does not come", not one_lost("one")(Links(0, ["refusal ends"])) and one_lost("one")(Links(0, ["refusal ends", "a wait ends a link"])))
    tries = [(n, p(n)) for rules, _, plays in IDLE for i, p in enumerate(plays) for n in [Links(i, rules.split(", "))]]
    check("each link on a value of another length opened and carried a frame once its rule was dropped", [n.carried for n, _ in tries if hasattr(n, "carried")] == [True] * sum(len(r[2]) for r in SHORT))
    print("in %d idle plays another test of an honest party refused a message after the drop, and in the others none did" % sum(any(not who.endswith("*") for who, _, _ in n.refused) for n, _ in tries))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
