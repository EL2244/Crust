"""Runs of proofs/yedoma.md (sections 2 and 4) on the engine of _seed_engine.py, with residues modulo p = 1021 and their check field F_(p^26)."""
from numba import njit

import _seed_engine as SE
import _seed_fields as SF
from _fips204 import BETA, G1, G2, centre, challenge, mat, message_rep, sample_in_ball
from _ntt_layers import intt, ntt
from _seed_engine import *

p, DEG, G, BITS = 1021, 26, 2 * G2, 10
TAIL = (1, 9)      # x^26 = x + 9, tested by field()


@njit
def pmul(a, b):
    n = max(len(a), len(b))
    o, w = np.empty((n, DEG), np.int64), np.empty(2 * DEG - 1, np.int64)
    for i in range(n):
        w[:] = 0
        for s in range(DEG):
            for t in range(DEG):
                w[s + t] += a[i % len(a), s] * b[i % len(b), t]
        for s in range(2 * DEG - 2, DEG - 1, -1):
            w[s - DEG + 1] += TAIL[0] * (w[s] % p)
            w[s - DEG] += TAIL[1] * (w[s] % p)
        for s in range(DEG):
            o[i, s] = w[s] % p
    return o


class Small(Ring):
    def add(s, a, b): return (a + b) % p
    def sub(s, a, b): return (a - b) % p
    def size(s, n): return 2 * (n * (DEG if s.whole else 1) * 65 // 64 + 60)
    def sc(s, x, a): return x[:, None] * a % p if s.whole else s.mul(x, a)
    def inv(s, a): return s.power(a, p**(DEG if s.whole else 1) - 2)
    def node(s, z): return not z[0, 1:].any() and z[0, 0] < 15

    def values(s, raw, n, mod=None):
        v = np.frombuffer(raw, np.uint16).astype(np.int64) & 1023
        return v[v < p][:n * (DEG if s.whole else 1)].reshape((n,) + s.vtail)


N_, W_ = Small("p", 3, p, (), np.int64, lambda a, b: a * b % p), Small("P", 3, p, (DEG,), np.int64, pmul, True)
SE.POINT = SF.POINT = SF.POINT + (N_,)
SE.CHECK = SF.CHECK = SF.CHECK + (W_,)


def field():
    """Rabin's test: x^(p^26) = x, and x^(p^13) - x and x^(p^2) - x are units."""
    x = W_.zero(1); x[0, 1] = 1
    unit = lambda a: a.any() and (W_.mul(a, W_.inv(a)) == W_.up(N_.at(1))).all()
    return (W_.power(x, p**26) == x).all() and unit(W_.sub(W_.power(x, p**13), x)) and unit(W_.sub(W_.power(x, p**2), x))


word = lambda rows: sum(x.astype(np.int64) << i for i, x in enumerate(rows))
def times(c, s, m):
    """c times polynomials modulo X^256 + 1 and m."""
    ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., 256 - i:512 - i] for i in np.nonzero(c)[0]) % m
def hints(u, e, w1): return np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w1 == 0)))


def members(s):
    """The refusals of section 4 on O and S: distinct holders, in the numbers asked, with S and the party itself inside O."""
    O, S = s.prep, s.req["S"]
    twice = (len(set(O)) < len(O) or len(set(S)) < len(S)) and "distinct members" not in s.drop
    few = len(O) <= (3 if s.req.get("fix", {}).get("no fold") else 2) * s.f or len(S) <= s.f and "f + 1 approvers" not in s.drop
    outside = not set(O) <= set(range(1, s.keys.N + 1)) or s.j not in (0,) + O or not set(S) <= set(O) and "S inside O" not in s.drop
    if twice or few or outside: raise Stop("request")


def spend(s, K, attempt):
    """(I3): a party reads K only while it is bound to this attempt, and marks it spent in the same act."""
    if (K.state, K.att) != ("bound", attempt) and "K bound" not in s.drop: raise Stop("K")
    K.state = "bound" if "K spent" in s.drop else "spent"


class Runner(Party):
    def panel(s, name, size):
        whole = name[0] in ("level", "open") and "Open from all" not in s.drop
        return s.prep if whole else s.fixed.get(name) or super().panel(name, size)

    def send(s, kind, ring, name, prods, lin, size=None, row=True, form=None):
        def whole():
            out = lin
            for x, y in prods: out = ring.add(out, ring.mul(x, y))
            return out
        return s.show(kind, ring, name, len(lin), form or whole, size or len(s.prep), row=(prods, lin) if row and ("row", name[0]) not in s.drop else None)

    def go(s, prog):
        req, mem, O = s.req, s.mem, s.prep
        att, gate = mem.get(req["attempt"]), mem.get(req["gate"])
        members(s); fixed = len(O) == s.keys.N
        if att is None or gate is None or att.state != "ready" or gate.state != "free" or s.j in req["S"] and req["M"] not in mem["approved"]:
            raise Stop("request")
        if not fixed and 2 * len(O) - s.keys.N <= s.f and "2T - M > f" not in s.drop:
            raise Stop("online set")
        att.state, gate.state = "running", "locked"
        label = req["attempt"][:1] if "attempt in labels" in s.drop else req["attempt"]
        s.rid, s.fixed, n = label, {("top",): req["S"] if fixed or "Top from all" in s.drop else O}, 0
        s.g = s.other = H("run", sorted(req.items(), key=str))
        try:
            run = prog(s, att, mem[att.K], gate, mem["key"])
            while True:
                try: step = next(run)
                except StopIteration as end: return end.value
                if step is None: yield from s.round(); continue
                n += 1
                if step in s.drop: s.rows = []; continue
                s.rid = (label, "check", n)
                ok = yield from s.check()
                s.rid, s.rows = label, []
                if not ok: raise Stop(step)
        finally:      # to close: states change, and no wire is erased
            att.state = "closed"
            gate.state = "free" if gate.state == "locked" else gate.state
            if (mem[att.K].state, mem[att.K].att) == ("bound", req["attempt"]): mem[att.K].state = "free"


def signer(pub, omega=55):
    """Table 2, or the schedule among 3f + 1 for a fixed O only: it marks the gate spent at Low, and a free O with 2T - M > f is not refused. Checks run after the rounds that they cover, and not beside them."""
    def prog(s, att, K, gate, key):
        flat, f, R = s.req["fix"].get("no fold"), s.f, (s.f + 1) * (2**BITS - 1)
        top = s.send("open", B, ("top",), [], att.w1)
        yield
        w1 = word(top.e.reshape(4, -1)); ct = challenge(message_rep(pub.pk, s.req["M"]), w1); c = sample_in_ball(ct)
        e1, e2 = times(c, key.p1, p), times(c, key.p2, p)
        parts = {"w": (att.w, e2.reshape(24, 64)), "K": (K.slots, e1[:3].reshape(24, 32)), "F": (att.F, e1[3:].reshape(16, 32))}

        def fetch(x):
            S, e = parts[x]; J, h = len(S.b), len(e)
            return s.send("kept", N_, ("fetch", x), [(np.repeat(S.b[:, i], h), np.tile(e[:, i], J)) for i in range(e.shape[1])], N_.zero(J * h), form=lambda: (S.b @ e.T % p).ravel())
        def pairs(x, Y): S = parts[x][0]; Y = Y.reshape(len(S.a), -1); return [(S.a[:, h], Y[:, h]) for h in range(Y.shape[1])]
        def shift(x, Y=None):
            S, e = parts[x]
            return s.send("open", N_, ("shift", x), pairs(x, Y.v if Y else S.b @ e.T % p), S.zeta, row=bool(Y))
        def late(x, v, Y):
            if ("row", "shift") not in s.drop: s.row("open", N_, ("shift", x), pairs(x, Y.v), N_.sub(parts[x][0].zeta, v.v))
        def mark(x, v):
            S = parts[x][0]; J = len(S.a)
            T = (np.arange(34 * 32).reshape(1, 34, 32) + v.e[:, None, None] + 196) % p < 393
            full, some = T.all(2), T.any(2) & ~T.all(2)
            at = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, at, 1); r = np.arange(J)
            assert some.sum(1).max() <= 3
            prods = [(S.A[r, at[:, i]] * use[:, i], np.bitwise_xor.reduce(S.B * T[r, at[:, i]], 1)) for i in range(3)]
            return s.send("open", B, ("mark", x), prods, S.lam ^ np.bitwise_xor.reduce(S.A * full, 1))
        def cut(name, x, ring=P):
            k = len(s.prep); ends = [len(x) * i // k for i in range(k + 1)]
            return [s.send("open", ring, (name, i), [], x[ends[i]:ends[i + 1]], f + 1) for i in range(k) if ends[i + 1] > ends[i]]
        y = np.concatenate([K.y, att.y]); x = ((Q - 1) // 2 - 16 * intt(mat(pub.A, ntt(y)))).ravel() % Q
        low = lambda: cut("low", ((x - w1) * pow(16, -1, Q) + times(c, key.q2, Q).ravel() + gate.m) % Q)
        if not flat:
            for stage in ("w", "KF"):
                if stage == "KF": spend(s, K, s.req["attempt"])
                Y = {t: fetch(t) for t in stage}; yield
                v = {t: shift(t, Y[t]) for t in stage}; yield
                m = {t: mark(t, v[t]) for t in stage}; yield
                if any(t.e.any() for t in m.values()): raise Stop("mark " + stage)
            if "gate spent" not in s.drop: gate.state = "spent"
            yield "check 1"
            V = low(); yield
        else:
            v = {"w": shift("w")}; yield
            m = mark("w", v["w"]); yield
            if m.e.any(): raise Stop("mark w")
            spend(s, K, s.req["attempt"]); v |= {t: shift(t) for t in "KF"}; Y = fetch("w"); yield
            late("w", v["w"], Y); first, s.rows = s.rows, []
            m = {t: mark(t, v[t]) for t in "KF"}; yield
            if any(t.e.any() for t in m.values()): raise Stop("mark KF")
            later, s.rows = s.rows, first
            yield "check 1"
            gate.state = "spent"; s.rows = later
            V, Y = low(), {t: fetch(t) for t in "KF"}; yield
            for t in "KF": late(t, v[t], Y[t])
        V = np.concatenate([t.e for t in V]); e0 = centre(times(c, pub.t0, Q).ravel())
        if V.min() < 197 or V.max() > G - 197 + R: raise Stop("range")
        lo, hi = hints(np.maximum(V - R, 197), e0, w1), hints(np.minimum(V, G - 197), e0, w1)
        if (lo & hi).sum() > omega: raise Stop("count")
        yield "check 2"
        s.log["band"] = doubt = np.nonzero(lo ^ hi)[0] if (lo | hi).sum() > omega else []
        if len(doubt):
            m = cut("band", gate.m[doubt]); yield
            m = np.concatenate([t.e for t in m])
            if m.max() > R or (lo & hi).sum() + hints(V[doubt] - m, e0[doubt], w1[doubt]).sum() > omega: raise Stop("count")
            yield "check 3"
        z = cut("z", (y + times(c, key.q1, Q)).ravel() % Q); yield
        return Box(z=centre(np.concatenate([t.e for t in z]).reshape(5, 256)), ct=ct, c=c, w1=w1.reshape(6, 256))
    return prog


def session(keys, req, prog, drop=(), move=None, rounds=999, mem=None):
    """The coordinator of a run. 'move' may change replies, and the log holds the true sums. 'mem' gives the memory that a party uses."""
    party = {j: Runner(keys, j, req, drop) for j in req["prep"]}
    for j in mem or {}: party[j].mem = mem[j]
    live, out, reply, log = {j: x.go(prog) for j, x in party.items()}, {}, dict.fromkeys(party), {}
    while live and rounds:
        sent, rounds = {}, rounds - 1
        for j in list(live):
            try: sent[j] = live[j].send(reply[j])
            except (Stop, StopIteration) as end:
                out[j] = end.value if isinstance(end, StopIteration) else str(end); del live[j]
        if not sent: break
        first = next(iter(sent.values()))
        if isinstance(first, list):
            true = {x.name: add_up(x, [m.msg for t in sent.values() for m in t if m.name == x.name and m.msg is not None]) for x in first}
            log |= true
            told = {k: e.copy() for k, e in true.items()}
            if move: move(told, log)
            reply = {v: told for v in sent}
        else:
            reply = {v: {W: W.total(np.concatenate([m[v][W] for m in sent.values() if v in m] + [W.zero(1)])) for W in party[v].log["own"]} for v in sent}
    for g in live.values(): g.close()
    log["party"] = party
    return out, log, max(x.r for x in party.values())
