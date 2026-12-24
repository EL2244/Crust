"""Range keys: a dealer that falls after its Deal step (proofs/adaptive-flurry.md, section 3, Theorem 3 (b) and the paragraph on the one-time key).

Run:  python3 range_late_fall.py   (under one minute)

Processes are those of _range_forms_parties.py: the rounds of specs/range-keys.md at real size, with small shapes, ideal signatures and an ideal KEM. The verifier is that of specs/reference/nilas.py.
Hello, Join and Deal are written out here, so that five rules can be dropped. All other tests stay in force.
The adversary is the coordinator. It holds one party from the start (none among four), and later reads the memory and the disk of one dealer.
A play works if f + 1 points that the adversary holds give all lots of this dealer. This is no forgery, since each sum has one more dealer.
"""
import sys

from range_forms_inputs import *

RULES = ("a one-time key", "erased in Deal", "the seed of Hello", "one session", "after the lives")


class Counted(set):
    """The rules that the runs have met, among those of this file."""
    def add(s, x):
        if x in RULES: set.add(s, x)


def start(seed=0, drop=()): n = make(seed, drop); n.met = Counted(); return n


class Proc(Node):
    def offer(s, sid):
        """A KEM key for each dealer, and the signature on their digests. Without the rule on one session the keys come from a seed on the disk."""
        seed, name = (s.fresh(64), sid) if on(s.net, "one session") else (s.disk.setdefault("kem", s.fresh(64)), None)
        s.kem = {i: s.keys("kem", "kem", seed, name, i) for i in range(1, s.N + 1) if i != s.i}
        digests = {i: H("ek", s.kem[i][1]) if i != s.i else bytes(32) for i in range(1, s.N + 1)}
        return dict(ek={i: k[1] for i, k in s.kem.items()}, digests=digests, sig=s.net.sign(s.disk["sk"], "join", sid, s.i, digests))

    @step()
    def hello(s):
        """Without the rule on lives the KEM keys go out with this reply, so their signature names no session."""
        s.go(1); seed = s.fresh(64)
        s.ot = s.keys("sig", "once", seed, s.lid) if on(s.net, "a one-time key") else (s.disk["sk"], s.disk["list"]["keys"][s.i])
        s.seed, s.early = None if s.keeps("the seed of Hello") else seed, None if on(s.net, "after the lives") else s.offer(None)
        return s.done(dict(life=H("ek", s.ot[1]), join=s.early))

    @step("lives")
    def join(s, lives):
        s.go(2); base(sorted(lives) == list(range(1, s.N + 1)) and lives[s.i] == H("ek", s.ot[1]), "join"); s.lives = lives
        s.inputs = dict(rho=RHO, lid=s.lid, rule=rule_of(s.net, s.b, s.N), want=s.want, lives=lives, terms=s.terms, byte=byte_of(s.net, s.b)); s.sid = sid_of(s.inputs)
        return s.done(s.early or s.offer(s.sid))

    @step("joins")
    def deal(s, joins):
        s.go(3); sid = s.sid if on(s.net, "after the lives") else None
        base(s.i not in joins and len(joins) >= s.quorum - 1 and all(H("ek", j["ek"]) == j["digests"][s.i] and s.net.valid(s.disk["list"]["keys"][l], j["sig"], "join", sid, l, j["digests"]) for l, j in joins.items()), "joins")
        s.flagged = set(joins); out = s.dealing(H("dealer", s.fresh(64), s.disk["lasting"], s.sid, s.i, joins), joins)
        s.left, s.ot = None if s.keeps("erased in Deal") else s.ot, None
        return s.done(out)


class Session(World):
    def __init__(w, net, N, bad, disks=None):
        net.largest = faults(N)      # corrupt processes count the true quorum
        super().__init__(net, N, bad, ids={i: (d["sk"], d["list"]["keys"][i]) for i, d in (disks or {}).items()})
        w.P = {i: Proc(net, i, disks[i] if disks else x.disk, w.want, TERMS, x.corrupt) for i, x in w.P.items()}

    def some(w, who): return {i: w.P[i] for i in who}

    def deal(w, slow=(), late=()):
        """Rounds 1 to 4. Slow parties wait for the request of round 4, and late ones for that of round 2."""
        hello, come = each(w.P, lambda i, x: x.hello()), [i for i in w.all if i not in late]
        w.lives = w.lead.lives(lives={i: h["life"] for i, h in hello.items()}); w.sid = w.lead.sid
        w.J = {i: hello[i]["join"] for i in late if hello[i]["join"]} | each(w.some(come), lambda i, x: x.join(lives=w.lives))
        F = w.lead.flags(joins=w.J); w.dealt = each(w.some(come), lambda i, x: x.deal(joins=F[i])); w.fw = w.lead.forward(dealings=w.dealt)
        each(w.some(i for i in come if i not in slow), lambda l, x: x.check(dealings=w.fw[l])); return w

    def signs(w, who):
        """Rounds 5 to 9 and a signature, among these parties alone."""
        every, w.P, w.good = (w.P, w.good), w.some(who), [i for i in who if i not in w.bad]; w.key()
        for v in range(len(w.lay)):
            tags, ops = w.opens(v, b"m"); z = w.at0({i: w.third(i, v, tags, ops) for i in w.good})
            if sig := R.Combine([R.centre(z, Q).reshape(5, 256)], w.pk, w.ch(v, b"m", ops), b"", None): break
        w.P, w.good = every
        return bool(sig) and w.V.verify(pk=w.pk, terms=TERMS, vouches={i: w.vouches[i] for i in who[:w.D]}, M=b"m", sig=sig)

    def complaints(w, d, key, sid, who):
        """These parties are shown the parcels of dealer d under false scores, sealed by this key. Gives the KEM keys that they show."""
        x = w.dealt[d]; h = x["header"] | dict(sigma=(x["header"]["sigma"] + 1) % Q); seal = (key[1], w.net.sign(key[0], "deal", head_of(sid, d, h)))
        said = each(w.some(who), lambda l, p: p.check(dealings=w.fw[l] | {d: dict(header=h, seal=seal, cms=x["cms"], parcel=x["parcels"][l])}) if l in w.fw else None)
        return {l: r["shown"][d] for l, r in said.items() if d in r["shown"]}

    def shows(w, d, keys):
        """The points of the corrupt party, those that d still holds and those that the keys open in the recorded parcels, against the true lots."""
        n = w.P[d].nl * W
        pts = {i: w.P[i].pts[d].ravel() for i in w.bad + [d] if hasattr(w.P[i], "pts")}
        pts |= {l: points(w.net, w.sid, d, l, w.N, n + 8, w.dealt[d]["parcels"][l], dk)[1][:n] for l, dk in keys.items()}
        xs = list(pts)[:w.D]
        return len(xs) > 0 and (at(xs, [pts[i] for i in xs], 0) == w.net.rows[w.sid, d][:n]).all()


def sealing(w, d):
    """A key from the memory or the disk of the fallen dealer that gives its life, or else a new key."""
    x = w.P[d]; held = [x.left, x.seed and x.keys("sig", "once", x.seed, x.lid), (x.disk["sk"], w.ls["keys"][d])]
    return next((k for k in held if k and H("ek", k[1]) == w.lives[d]), None) or w.net.pair("sig")


def slow_parties(net, N, late=False):
    """N - f parties check, hold and sign while f honest parties wait. Then dealer 2 falls. Among four it falls after Check, while it holds its own points."""
    w = Session(net, N, [1][:faults(N) - 1]); slow = last(N); w.deal(slow, slow if late else ())
    if w.f > 1: assert w.signs(w.all[:N - w.f])
    key, sid = sealing(w, 2), w.sid
    if late:      # the parties that wait join under a new life of the dealer
        key = net.pair("sig"); lives = w.lives | {2: H("ek", key[1])}; sid = sid_of(w.lead.inputs | dict(lives=lives))
        J = w.J | each(w.some(slow), lambda i, x: x.join(lives=lives))
        each(w.some(slow), lambda l, x: x.deal(joins={j: dict(ek=y["ek"][l], digests=y["digests"], sig=y["sig"]) for j, y in J.items() if j != l}))
    return w.shows(2, w.complaints(2, key, sid, slow))


def later_session(net, N):
    """All parties make a key and sign. Then dealer 2 falls, and takes a new life in a second session on the same list."""
    w = Session(net, N, [1][:faults(N) - 1]).deal(); assert w.signs(w.all)
    u = Session(net, N, w.bad + [2], {i: x.disk for i, x in w.P.items()}); u.deal(u.good)
    return w.shows(2, u.complaints(2, u.P[2].left, u.sid, u.good))


def calm(N, waiting):
    def run(net):
        w = Session(net, N, []).deal(last(N)[:waiting]); ok = w.signs(w.all[:N - faults(N)] if waiting else w.all)
        print("%d parties, %d of them waiting: the verifier %s the signature, %d refusals" % (N, waiting, "accepts" if ok else "refuses", len(net.refused))); return ok and not net.refused
    return run


def sizes(play, *a): return [lambda n, N=N: play(n, N, *a) for N in (4, 7, 10)]


TABLE = [("a one-time key", "a one-time key and not the identity key seals the header: the lots of a dealer that falls later show", sizes(slow_parties)),
         ("erased in Deal", "Deal erases the one-time key: the same", sizes(slow_parties)),
         ("the seed of Hello", "the seed of Hello goes: the same", sizes(slow_parties)),
         ("one session", "KEM keys serve one session: the same, by complaints in a second session", sizes(later_session)),
         ("after the lives", "KEM keys come after the lives: the same, by complaints under a new life", sizes(slow_parties, True))]

if __name__ == "__main__":
    controls(check, TABLE, [], [calm(N, k) for N in (4, 7, 10) for k in (0, faults(N))], start)
    print("%d plays in %d rows" % (sum(len(r[2]) for r in TABLE), len(TABLE)))
    sys.exit(0 if all(good) else 1)
