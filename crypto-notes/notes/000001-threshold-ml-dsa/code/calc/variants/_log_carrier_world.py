"""The network of log_carrier_inputs.py, and the judges of plays."""
import itertools

from _log_carrier import *

ids = itertools.count(1)
enc = lambda v: v.to_bytes(8, "little")
FORM = dict(renew="session", admit=False, confirm=False, bundle=False)


class World:
    """Parties stand in the order of their keys. bad holds the places (from 0) of cheaters."""

    def __init__(w, n, N=4, bad=(3,), chain=False, target=0, own=False, ns=b"launch 1", known=(), low=False, **form):
        w.n, w.N, w.f, w.bad, w.chain, w.ns, w.form, w.known = n, N, (N - 1) // 3, bad, chain, ns, FORM | form, known
        D = sorted((n.pair("sig") for _ in range(N + target)), key=lambda d: d[1])
        D = D[target:] + D[:target] if low else D      # low: the keys of the target are the lower ones
        w.D, w.sd, w.own, w.deals = D, n.pair("sig"), own, []      # own: the committee is its own target
        w.com, w.tgt = tuple(d[1] for d in D[:N]), tuple(d[1] for d in D[N:])
        w.seqs = () if chain else (w.sd[1],)
        w.P = [w.start(i) for i in range(len(D))]
        w.S = w.make("sequencer", w.sd)
        w.S.parties, w.all = w.com + w.tgt, []

    def make(w, role, disk, corrupt=False, ns=None, known=False): return Carrier(w.n, role, disk, ns or w.ns, w.form, w.seqs, [w.com, w.tgt], corrupt, known)
    def start(w, i): return w.make("process", w.D[i], i in w.bad, known=i in w.known)
    def fake(w, role="process"): return w.make(role, w.n.pair("sig"), True)

    def restart(w, i):
        w.P[i] = w.start(i)
        [w.P[i].on_entry(*e) for e in w.all]

    def data(w, lives=None): return bytes([0, w.N - w.f, 0 if w.own else 1 if w.tgt else 255]) + b"".join(lives or [p.lives[-1] for p in w.P[:w.N]])

    def write(w, sid, kind, data=b"", to=None, direct=True):
        """An entry of the honest log: a final block, or a message 20 that is delivered at once or waits at the sequencer."""
        w.n.written.add((sid, kind, data))
        kind == OPEN and w.S.opened.add(sid)
        kind == CLOSE and w.S.closed.add(sid)
        if to is None:
            w.all.append((sid, kind, data))
        for i in range(len(w.P)) if to is None else to:
            w.P[i].on_entry(sid, kind, data) if direct else w.S.hand(w.P[i].vk, message(2, entry(1, sid, kind, data)), sid)

    def open(w, lives=None, **k):
        d = w.data(lives)
        w.sid = sid_of(w.ns, d)
        w.write(w.sid, OPEN, d, **k)
        return w

    def get(w, x): return w.P[x] if isinstance(x, int) else x

    def link(w, a, b, kind="frame", tap=lambda s, m: m, stop=9, peer=None, sid=None):
        """A dial of a, which the network leads to b. It gives the connection, or None."""
        E, H, c, w.log = w.get(a), w.get(b), next(ids), {}
        m = E.dial(c=c, peer=peer or H.vk, kind=kind, sid=sid or getattr(w, "sid", None))
        for s, f in enumerate((H.take_dial, E.greet, H.offer, E.take_key, H.take_capsule), 1):
            if m:
                w.log[s] = w.n.show(wire(m))
                m = tap(s, m)
            if m and s == stop:
                w.next = m
                return c
            m = m and f(c=c, **m)
        if not m:
            w.cut(E, H, c)
        return c if m else None

    def cut(w, a, b, c): [w.get(x).closed_by_network(c=c) for x in (a, b) if x is not None]
    def give(w, p, c, recs): return [w.get(p).take(c=c, **r) for r in recs or ()]
    def flow(w, a, b, c, room=10 ** 6): return w.give(b, c, w.get(a).pump(c=c, room=room))
    def conn(w, a, b): return next((c for f, c in w.get(a).live.items() if f[0] == w.get(b).vk and c in w.get(b).conn), None)

    def mend(w, a, b, kind="frame"):
        """Ends that one side has made reach the other, and the dialer dials again."""
        A, B = w.get(a), w.get(b)
        for x, y in ((A, B), (B, A)):
            [x.closed_by_network(c=c) for c, C in list(x.conn.items()) if C["peer"] == y.vk and C["kind"] == kind and c not in y.conn and (x is A or kind == "frame")]
        return w.conn(A, B) or w.link(A, B, kind)

    def talk(w, a, b, kind="frame", rounds=2, confirm=True):
        for _ in range(rounds):
            c = w.mend(a, b, kind)
            if c:
                w.flow(a, b, c), w.flow(b, a, c)
                if w.get(a).form["confirm"] and confirm:
                    [w.give(y, c, w.get(x).confirm(c=c)) for x, y in ((a, b), (b, a)) if c in w.get(x).conn]

    def linger(w, ends, H, waits=30):
        """Waits pass. In each, all bytes arrive, and empty records keep each side link from one of these ends to H."""
        for _ in range(waits):
            for a in ends:
                w.talk(a, H, "side", 1)
                [w.give(y, c, w.get(x).keep(c=c)) for x, y in ((a, H), (H, a)) for c in [w.conn(a, H)] if c]
            [w.get(x).wait() for x in (*ends, H)]

    def mesh(w, rounds=2, skip=()):
        for a, b in itertools.combinations(range(len(w.P)), 2):
            (a, b) in skip or a >= w.N or w.talk(*sorted((a, b), key=lambda i: w.P[i].vk), rounds=rounds)

    def deal(w, d, ty=DEAL, st=1, size=8):
        """A value at degree f, with one point for each member, or for each place of the target."""
        co = [int(x) for x in w.n.rng.integers(1, PRIME, size=w.f + 1)]
        w.dealt = (w.sid, ty, st, d + 1, co[0])
        w.deals.append(w.dealt)
        for r in range(1, (len(w.tgt) if ty == GIVE else w.N) + 1):
            if ty == GIVE or r != d + 1:
                w.P[d].give(w.sid, ty, st, r, enc(sum(x * r ** k for k, x in enumerate(co)) % PRIME) + bytes(size - 8))

    def values(w): return any(w.value(dealt=x) for x in w.deals)
    def seen(w): return w.n.frames() + [(k, v[1]) for p in w.P if p.corrupt for k, v in p.taken.items()]

    def value(w, dealt=None):
        """The points that the adversary reads fix the dealt value."""
        sid, ty, st, d, s = dealt or w.dealt
        pts = sorted({k[19]: num(b[:8]) for k, b in w.seen() if (k[:8], k[8], k[9], k[10]) == (sid, ty, st, d) and len(b) >= 8}.items())[:w.f + 1]
        if len(pts) <= w.f:
            return False
        y = 0
        for x, v in pts:
            for z, _ in pts:
                v = v if z == x else v * z * pow(z - x, -1, PRIME) % PRIME
            y += v
        return y % PRIME == s

    def false(w): return any((v, k, b) not in w.n.made for p in w.P if not p.corrupt for k, (v, b) in p.taken.items() if w.com.index(v) not in w.bad)
    def false_entry(w): return any((*k, v) not in w.n.written for p in w.P if not p.corrupt for k, v in p.entries.items())
    def has(w, b, a, ty=DEAL, st=1): return any((k[8], k[9], k[10]) == (ty, st, a + 1) and (v, k, x) in w.n.made for k, (v, x) in w.P[b].taken.items())
    def strangers(w, H, name, mine): return any(o[0] == H.vk and o[2] == name and o[3] in mine for o in w.n.offers)

    def forge(w, H, c, ss, m, k=0):
        """A record toward the listener H from one who knows the secret of the exchange."""
        key = w.n.F(ss, "key", True)
        m = pad(w.n.F(ss, "export"), m)
        tag = flow(32, "tag", key, k, m)
        return H.take(c=c, head=None, k=k, tag=tag, text=xor(m, flow(len(m), "siv", key, tag)))

    def lie(w, a, b, ty=DEAL, st=9, body=b"a lie..."):
        S = w.P[b].ses[w.sid]
        return frame(name(w.sid, ty, st, a + 1, S["lives"][a], b + 1, S["lives"][b]), body)

    def new_deal(w, valid=b"deal one"):
        w.n.deals.add((w.sid, valid))
        return valid
