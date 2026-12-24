"""The coordinator, the applications and the judge of moulin_late_inputs.py."""
from _moulin_late import *

KEYS, MSG, OTHER = [Key(1), Key(2)], b"\0\3ctxblock", b"\0\3ctxnever approved"
ONE, TWO = (K.file for K in KEYS)


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.truth, n.sig = {}, {j: n.pair("sig") for j in range(1, 18)}
        n.far = 0                                                               # how often a play that finds nothing reached its last step


class Lead(Party):
    """It holds no secret of its own, and reads the state of the cheaters only. The methods pair, true, leak and key are the judge's."""

    def __init__(s, net, N=3, bad=(2, 3), layer=False, places=None, corrupt=True, kind=Signer):
        super().__init__(net, "lead", corrupt)
        s.bad, s.rid, s.all, s.count, s.stand = bad, 0, range(1, N + 1), {}, []
        k = {(K.file, i, j): net.rng.bytes(32) for K in KEYS for i in s.all for j in s.all if i < j}
        s.p = {j: kind(net, j, {K.file: K for K in KEYS}, {(K.file, l): k[K.file, min(l, j), max(l, j)] for K in KEYS for l in s.all if l != j}, layer, j in bad) for j in s.all}
        for j in s.all:
            s.p[j].serve(place=(places or {}).get(j, 4))

    def ask(s, to, name, other={}, **msg):
        """One message to each party, honest parties first. other gives some parties other fields."""
        out = {j: getattr(s.p[j], name)(**msg | other.get(j, {})) for j in sorted(to, key=lambda j: j in s.bad)}
        return None if any(x is None for x in out.values()) else out

    def batch(s, na=8, S=None, K=0, setting=4):
        S, K = S or list(s.all), KEYS[K]
        nonces = s.ask(S, "named", setting=setting) if s.p[1].layer else s.ask(S, "nonce")
        if not nonces:
            return None
        s.ask(S, "task", file=K.file, S=S, na=na, nonces=nonces)
        E = Engine(np.random.default_rng(s.net.rng.integers(2**62)), K, S, na)
        dw = [sum(x) % P for x in zip(*[s.p[j].load(**E.part[j]) for j in S])]
        s.ask(S, "loaded", dw=dw)
        return dict(sid=H("sid", K.file, S, na, nonces), S=S, K=K, E=E, na=na)

    def approve(s, B, msg=MSG, who=None, act="approve", **how):
        for j in who or B["S"]:
            getattr(s.p[j], act)(**dict(file=B["K"].file, sid=B["sid"], msg=msg) | how)

    def sums(s, R, name, other={}, **msg):
        out = R["got"] = s.ask(R["B"]["S"], name, other, rid=R["rid"], **msg)
        return out and [sum(x) % P for x in zip(*out.values())]

    def upto(s, B, attempts, msg=MSG, shift=0, bend=(), other={}, split=False, **extra):
        """Rounds 1 to 3 of a request. shift is added to each returned scalar, and bend names the positions at which the returned W is false."""
        s.rid += 1
        R = dict(B=B, rid=s.rid, msg=msg, mu=extra.get("mu", B["K"].mu(msg)))
        R["W"] = s.sums(R, "one", other, sid=B["sid"], attempts=attempts, msg=msg, **extra)
        if not R["W"]:
            return None
        R["W"] = [(w + 1024 * (t in bend)) % P for t, w in enumerate(R["W"])]
        R["on"] = [(a, x) for a, w in zip(attempts, R["W"]) for x in [B["K"].chosen(R["mu"], w.tobytes())] if x]
        R["v"] = s.sums(R, "two", {2: dict(W=[(w + 1024) % P for w in R["W"]])} if split else {}, W=R["W"])
        if not R["v"]:
            return None
        d = s.sums(R, "three", v=[(x + shift) % P for x in R["v"]])
        R["d"], R["ahead"] = [x[:3] for x in d], [x[3:] for x in d]
        return R

    def four(s, R, d=None, other={}, **extra):
        """Gives (attempt, pick, response) for each attempt, whether the cover cancels or not."""
        z = s.sums(R, "four", other, d=d or R["d"], **extra)
        R["zero"] = z and [x[1280:] for x in z]
        return [(a, x, y[:1280] % Q) for (a, x), y in zip(R["on"], z)] if z else []

    def notices(s, B, msg=MSG):
        """An honest coordinator takes the notices that stand."""
        for j in B["S"]:
            while (x := s.p[j].notice(sid=B["sid"], msg=msg)) and x[2] > s.count.get((B["sid"], j), 0) and x[:2] + x[3:] == (B["sid"], j, msg):
                s.count[B["sid"], j] = x[2]
                s.stand.append((B["sid"], j, msg))

    def full(s, B, msg, spend=True):
        """Whether a full set of notices stands. It is then spent."""
        want = [(B["sid"], j, msg) for j in B["S"]]
        if s.keeps("full set of notices") and not all(x in s.stand for x in want):
            return False
        for x in want if spend and s.keeps("notices are spent") else ():
            x in s.stand and s.stand.remove(x)
        return True

    def absent(s, act):
        before = len(s.net.refused)
        return act(), [j for j, _, _ in s.net.refused[before:]]

    def first(s, B, attempts, msg, setting):
        """An honest coordinator opens a request, at setting 1 on a full set of notices. Gives the request and the parties that are absent."""
        early = setting == 1 and s.keeps("setting of the coordinator")
        file = msg == B["K"].file
        if s.keeps("coordinator tests the message") and not (framed(msg) or file) or file and not early and s.keeps("key file on notices") and not s.full(B, msg, False):
            return None, []
        R, gone = s.absent(lambda: s.upto(B, attempts, msg)) if not early or s.full(B, msg) else (None, [])
        return R and R | dict(early=early), gone

    def last(s, R):
        """At setting 4 it sends the reply to round 3 on a full set of notices. Gives the responses and the parties that are absent."""
        return s.absent(lambda: s.four(R)) if R["early"] or s.full(R["B"], R["msg"]) else ([], [])

    def signature(s, B, msg, x, z):
        sig = B["K"].assemble(z, x, Offsets.vector(x["k"]))
        return sig if sig and B["K"].valid(msg, sig) else None

    def signed(s, B, msg, out): return [g for _, x, z in out for g in [s.signature(B, msg, x, z)] if g]

    def call(s, R, units, lie=None, swap=None):
        """Steps 1 and 2 of a call. lie maps an attempt to the share that the first cheater commits to in place of its own, and swap edits each list on its way."""
        B, picks = R[0]["B"], dict(x for r in R for x in r["on"])
        s.coin = s.net.rng.bytes(64)
        S, sid, hashes = B["S"], B["sid"], [H("coin", s.coin), H("coin", s.net.rng.bytes(64))]
        for a, x in (lie or {}).items():
            s.p[s.bad[0]].batches[sid]["kept"][a]["delta"] = x
        got = s.ask(S, "agree", sid=sid, units=units, hashes=hashes)
        got = got and (swap(0, got) if swap else got)
        com = got and {l: x[1] for l, (x, _) in got.items()}
        got = got and s.ask(S, "agreed", sid=sid, unit=units[0], got=got)
        got = got and (swap(1, got) if swap else got)
        if not got:
            return []
        s.opened = {a: {l: of_bytes(opened(sid, l, (units[0], a), com[l][t], got[l][0][t]) or bytes(17)) for l in S} for t, a in enumerate(units)}
        s.sum = {a: sum(x.values()) % P for a, x in s.opened.items()}
        out = s.ask(S, "show", sid=sid, unit=units[0], got=got) or {}
        own = lambda j, a: s.p[j].batches[sid]["kept"][a]["z"] if j in s.bad else out[j][a]
        return [(a, picks[a], sum(own(j, a) for j in S) % Q) for a in units if out and all(a in out[j] for j in S if j not in s.bad)]

    def entries(s, B, unit, other={}): return s.ask(B["S"], "claim", other, sid=B["sid"], unit=unit, coin=s.coin)

    def disputes(s, sid, unit, en, **extra):
        """The keys that parties open when each is handed the signed entries of each peer."""
        return {(j, i): s.p[j].dispute(sid=sid, unit=unit, peer=i, entries=x, sig=g, **extra) for i, (x, g) in (en or {}).items() for j in en if j != i}

    def pair(s, out): return s.p[1].pairs[ONE, 2] in out.values()

    def true(s, B, a, x): return (sum(s.net.truth[B["sid"], j, a] for j in B["S"]) + B["K"].times(x["c"], B["K"].s1)) % Q
    def leak(s, B, out): return any((z == s.true(B, a, x)).all() and not B["E"].bit(a, x) for a, x, z in out)

    def key(s, B, out):
        """Two responses on one nonce give the key."""
        return any(k is not None and (k == B["K"].s1 % Q).all() for a, x, z in out for b, y, w in out if a == b and x["ct"] < y["ct"] for k in [B["K"].quotient((z - w) % Q, x["c"] - y["c"])])
