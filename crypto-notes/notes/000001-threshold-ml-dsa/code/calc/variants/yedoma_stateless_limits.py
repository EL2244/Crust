"""Yedoma with no state: plays for the limits in section 5 of proofs/exact-stateless.md.

Run: python3 yedoma_stateless_limits.py        (about three minutes)
The parties are those of yedoma_stateless_inputs.py: four holders take messages on real seeds and points, with one leader and one slot. The dealer, its links and the signatures on reports are ideal.
Holder 1 is corrupt and, but for limit 4, coordinates. It reads its own stores and the answers, and in the last play a second dealer is corrupt too. Only the judges, and the search for messages that suit a play, read other values.
A key counts as won if it equals the true one and signs a message that nobody approved. Plays at full size sign for OpenSSL's ML-DSA-65 verifier, and plays at the small size for the verifier of the toy.
Events outside the model are acts of the script: it writes into stores, starts a holder from an older store, or changes one computation of one request.
"""
import sys
from contextlib import contextmanager

from cryptography.hazmat.primitives.asymmetric import mldsa

import _yedoma_stateless_holder as HOLDER
from _yedoma_stateless_more import *

done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
def clear(): Node.all.clear(); WIRES.clear(); RECORDS.clear()

# ---- judges
def valid(w, sig, M):
    if w.pub.z is SMALL or not sig: return bool(sig) and w.pub.verify(sig, M)
    try: mldsa.MLDSA65PublicKey.from_public_bytes(w.pub.pk).verify(sig, M[2:]); return True
    except Exception: return False
def sign_alone(u, s1, M, seed=0):
    """The standard's signer on s1 and the public t, or None if t - A s1 is not short."""
    s2, rng = centre(u.t - u.mv(s1)), np.random.default_rng(seed)
    while abs(s1).max() <= 4 and abs(s2).max() <= 4:
        y = rng.integers(-G1 + 1, G1 + 1, s1.shape); v = u.mv(y); ct = challenge(u.mu(M), high_bits(v)); c = u.ball(ct); z, r = y + centre(turn(c, s1, Q)), (v - turn(c, s2, Q)) % Q; h = high_bits(r + turn(c, u.t0, Q)) != high_bits(r)
        if abs(z).max() < G1 - BETA and abs(centre(r - G * high_bits(r))).max() < G2 - BETA and h.sum() <= u.z.room: return u.encode(ct, z, h)
def won(w, s1): M = formatted(b"nobody approved this"); return s1 is not None and bool((s1 == w.s1).all()) and valid(w, sign_alone(w.pub, s1, M), M)
def seen_from(w, deals, kid=None):
    """The standard's passes on the values of another deal, for the search for messages and for a thief of stores."""
    x = copy(w); x.deals, x.kid, x.s1, x.s2 = deals, kid or w.kid, centre(deals[0]["key"]["q1"]), centre(deals[0]["key"]["q2"]); return x
def suits(w, M):
    t, g = w.attempt(M, 0), gate_of(w, M)[:w.pub.nw]
    return t.end == "sign" and len(g) == w.pub.nw and (lambda s, d, e: (s | d).sum() <= w.pub.z.room)(*w.pub.count(t.u + g, t.c, t.w1))
def messages(*worlds, count=2):
    """Messages on which attempt 0 signs with no Band, on one page of the gate."""
    out = (M for M in (formatted(b"x%d" % i) for i in range(10**5)) if all(suits(w, M) for w in worlds)); return [next(out) for _ in range(count)]

# ---- tools of the adversary
inverse = lambda a: np.array([pow(int(v), -1, Q) for v in a])
def over(d, c): return intt(ntt(d % Q) * inverse(ntt(c % Q)) % Q)      # d / c, at full size
def under(u, v):
    """The x with A x = v, at full size."""
    A, b = u.A[:5].transpose(2, 0, 1), ntt(v.reshape(6, 256)[:5] % Q).T
    return intt(np.array([(np.array(XG.solve(a.tolist(), Q), object) @ x.astype(object)) % Q for a, x in zip(A, b)], np.int64).T)
def point_from(d, j, own, tries):
    """d is a multiple of the point of j, by one of 'tries'. Gives this point and the value at 0, if one is short."""
    for e in tries:
        if e.any() and abs(centre(through(P, {1: turn(e, own, Q), j: d}, 0))).max() <= 400: x = over(d, e); return x, centre(through(P, {1: own, j: x}, 0))
    return None, None
def from_lines(u, pairs):
    """s1 from two responses on each message. Each of them is (h, c, z, known part of the residues), and their hidden parts are taken as equal. Gives s1 and the counts of equations."""
    rows, right, count, n = [], [], [], u.z.n
    for (h, c, z, x), (h2, c2, z2, x2) in pairs:
        a, b = (np.nonzero(v)[0][:u.ny] for v in (h, h2)); l, i, k = np.intersect1d(a, b, return_indices=True); M, M2 = (centre(np.array([turn(v, e, Q) for e in np.eye(n, dtype=np.int64)]).T) for v in (c, c2))
        R = np.zeros((len(l), u.z.l, n)); R[np.arange(len(l)), i // n] += M[i % n]; R[np.arange(len(l)), k // n] -= M2[k % n]
        rows.append(R.reshape(len(l), -1)); right.append(centre(z.ravel()[i] - z2.ravel()[k] - (x - x2)[l] + ((h - h2)[l] << 20))); count.append(len(l))
    return np.rint(np.linalg.lstsq(np.concatenate(rows), np.concatenate(right), rcond=None)[0]).astype(np.int64).reshape(u.z.l, n), count
def own_run(o): h = o.own(); return Run(h.k, h.ver, h.drop, b"", "foe")
def whole_(w, M, kid=None):
    """A session on attempt 0 and the first page of the gate, on true replies, under a new number if it is void."""
    return next((o, S) for i in range(9) for o, S in [record(w, M, kid=kid, number=H(i, size=8))] if S.nodes[-1].step == "end")
def response(w, M, kid=None):
    """A whole run on M. Gives the signature, and what the coordinator then has."""
    o, S = whole_(w, M, kid); sig = o.last(M, 0); mu, r = w.pub.mu(M), own_run(o); ct, z, _ = w.pub.decode(sig)
    return sig, (o.told["passed", mu, (0,)][0], w.pub.ball(ct), z, r.know(P, fixed(r, mu, "nonce", 0), r.ver["lines"], 1))
def one(o, j, step_, M, **args): o.mu = o.w.pub.mu(M); a = o.ask(j, None, step_, args=dict(M=M, a=0) | args, know=[(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g is None]); return a and a["out"]
def again(o, S, n, kid=None):
    """The first n entries of a view, read again on the store that the coordinator holds now."""
    root = o.own().session(S.head); T = Box(**vars(S) | dict(view=[], nodes=[root], g0=root.head[1], at={}, used={}))
    for e in S.view[:n]: o.push(T, e)
    T.done = set(T.nodes[-1].marks); return T

# ---- events outside the model
def write(w, j, **new):
    """New values in the store of j under the same kid. The key for cookies stays. Gives the older store."""
    k = w.h[j].stores[w.kid]; w.h[j].stores[w.kid] = Store(j, w.kid, k.profile, k.pub, new.get("seed", k.seed), k.pairs, Box(**new.get("key", vars(k.point))), k.own); w.h[j].forget(); return k
@contextmanager
def fault(w, j, where, name, wrong):
    """Holder j computes one answer from its store alone, with one function changed."""
    right, nodes = getattr(where, name), Node.all; setattr(where, name, wrong(right)); Node.all = {}; WIRES.clear(); w.h[j].forget()
    try: yield
    finally: setattr(where, name, right); Node.all = nodes; WIRES.clear(); w.h[j].forget()
def flip(b, i): return bytes(x ^ (1 << i % 8) * (k == i // 8) for k, x in enumerate(b))
def other_seed(w, new_kid): return {j: d | dict(seed={V: H("new seed", size=32) if V == (2,) else x for V, x in d["seed"].items()}) | (dict(salt=H("new salt")) if new_kid else {}) for j, d in w.deals.items()}

# ---- limit 1
def stores(w, who, M, sig):
    """The key, the signature on M and another valid one, from these stores. What they lack is guessed."""
    ks = {j: w.h[j].stores[w.kid] for j in who}; key = {a: through(P, {j: getattr(k.point, a) for j, k in ks.items()}, 0) for a in ("q1", "q2")}; seed = {V: H("guess", size=32) for V in ks[1].sets}
    for k in ks.values(): seed |= k.seed
    x = seen_from(w, {0: dict(profile=w.p, seed=seed, key=key)}); t = x.attempt(M, 0); more = sign_alone(w.pub, x.s1, M)
    return won(w, x.s1), t.end == "sign" and t.sig == sig, valid(w, more, M) and more != sig

# ---- limit 2
def wrong_challenge(w, M, bit):      # Low is asked twice
    o, S = whole_(w, M); V = one(o, 2, "low", M); own = o.own().k.point.q2; ct = challenge(o.mu, o.told["passed", o.mu, (0,)][1])
    with fault(w, 2, HOLDER, "challenge", lambda right: lambda mu, w1: right(mu, w1) if bit is None else flip(right(mu, w1), bit)): V2 = one(o, 2, "low", M)
    x, s2 = point_from(((V - V2) % Q).reshape(6, 256), 2, own, (w.pub.ball(ct) - w.pub.ball(flip(ct, i)) for i in range(384)))
    return x is not None and (x == w.h[2].stores[w.kid].point.q2).all() and won(w, centre(under(w.pub, w.pub.t - s2)))
def wrong_point(w, M, term):      # Release is asked twice
    o, S = whole_(w, M); o.last(M, 0); V, own, mine = o.seen["low"], o.own().k.point.q1, w.h[2].stores[w.kid].point.q1; z = one(o, 2, "release", M, V=V); c = w.pub.ball(challenge(o.mu, o.told["passed", o.mu, (0,)][1]))
    only = lambda i: c * (np.arange(256) == i)
    with fault(w, 2, HOLDER, "turn", lambda right: lambda e, s, m: right(e - only(np.nonzero(c)[0][term]) if s is mine and term is not None else e, s, m)): z2 = one(o, 2, "release", M, V=V)
    x, s1 = point_from(((z - z2) % Q).reshape(5, 256), 2, own, map(only, np.nonzero(c)[0])) if (z != z2).any() else (None, None)
    return x is not None and (x == mine).all() and won(w, s1)
def wrong_label(w, ms, had, stale):      # the round of D' on the second message is asked with a wrong g0 in the label of the lines for the rounding
    (o, S), (o2, S2) = (whole_(w, M) for M in ms); name = lambda g: ("line", (g, 4), ("x",)); D = o.ask(2, S, "round", at(S, "D"))["out"]["D"]; g = S.g0 if stale else flip(S2.g0, 0)
    with fault(w, 2, Run, "piece", lambda right: lambda s, V, ring, lab, n: right(s, V, ring, name(g) if lab == name(S2.g0) else lab, n)): D2 = o2.ask(2, S2, "round", at(S2, "D"))["out"]["D"]
    own = [(x.point(T, "D") + own_run(x).draw(P, name(T.g0), 1536)) % Q for x, T in ((o, S), (o2, S2))]; dy = under(w.pub, through(P, {1: (own[0] - own[1]) % Q, 2: (D - D2) % Q}, 0) * pow(-16, -1, Q) % Q)
    (_, c, z, _), (_, c2, z2, _) = had; return won(w, centre(over(z - z2 - dy, c - c2)))
def two_builds(w, M, differ):      # holder 3 takes no part in the session, gets the facts by tags, and is asked for Low
    number = whole_(w, M)[1].head["number"]; k = w.h[3].stores[w.kid]; pub = k.pub; other_ = lambda ct: -pub.ball(ct); k.pub = copy(pub); WIRES.clear(); w.h[3].forget()
    if differ: k.pub.ball = other_
    o = Foe(w); w.silent = lambda j, b: j == 3; o.run(o.start([(M, (0,), (0, 0))], 4, number=number)); w.silent = lambda j, b: False
    V = {j: one(o, j, "low", M) for j in (1, 2, 3)}; k.pub = pub; WIRES.clear(); ct = challenge(o.mu, o.told["passed", o.mu, (0,)][1]); d = (V[3] - through(P, {1: V[1], 2: V[2]}, 3)) % Q
    x, s2 = point_from(d.reshape(6, 256), 3, o.own().k.point.q2, [other_(ct) - pub.ball(ct)]) if d.any() else (None, None)
    return x is not None and (x == k.point.q2).all() and won(w, centre(under(w.pub, w.pub.t - s2)))

# ---- limit 3
def reseeded(w, ms, had, new_kid):
    """The seed that holder 2 lacks is replaced at holders 1, 3 and 4, and the same messages are signed again."""
    deals = other_seed(w, new_kid); old = {} if new_kid else {j: write(w, j, seed=deals[j]["seed"]) for j in (1, 3, 4)}; kid = w.hand(deals) if new_kid else w.kid; [w.approve(M, kid=kid) for M in ms]; clear()
    got = [response(w, M, kid) for M in ms]; s1, count = from_lines(w.pub, [(a, b[1]) for a, b in zip(had, got)]); alone = from_lines(w.pub, [(had[0], got[0][1])])[0]
    for j, k in old.items(): w.h[j].stores[w.kid] = k; w.h[j].forget()
    clear(); return won(w, s1), count, won(w, alone), [x[0] for x in got]
def repointed(w, M, new_kid):
    """All holders get new points of the same key, and the older store of holder 2 can still be started. Beside an old point at 2 and a new point at 3, the cheater takes the point that fits them.
    The three then share the key plus a value that it knows. Fetch and Shift run once more on the same view.
    Gives the numbers of near places, of those whose index iota is read from Fetch and of those that are read whole with Shift, of empty slots that are read as such, and of honest passes."""
    o, S = whole_(w, M); rng, u, old = np.random.default_rng(5), w.pub, {j: h.stores[w.kid] for j, h in w.h.items()}; mod = dict(q1=Q, q2=Q, p1=p, p2=p)
    step_ = {a: rng.integers(0, m, w.deals[0]["key"][a].shape) for a, m in mod.items()}; deals = {j: d | dict(key={a: (d["key"][a] + j * step_[a]) % m for a, m in mod.items()}, salt=H("salt", M)) for j, d in w.deals.items()}
    if new_kid: kid = w.hand(deals); w.approve(M, kid=kid); new = w.h[1].stores[kid].point
    else: [write(w, j, key=deals[j]["key"]) for j in (1, 3, 4)]; new = w.h[1].stores[w.kid].point
    d = {a: (getattr(new, a) - getattr(old[1].point, a)) % m for a, m in mod.items()}; write(w, 1, key={a: (getattr(old[1].point, a) - 3 * d[a]) % m for a, m in mod.items()})
    n = at(S, FETCH); T = again(o, S, n); w.silent = lambda j, b: j == 4; o.seen = {}; o.run(T, seen(o, SHIFT)); w.silent = lambda j, b: False
    c, t, index, place = u.ball(challenge(u.mu(M), word(o.true["w1"].reshape(4, -1)))), w.attempt(M, 0), [], []
    for x, a, near in (("w", "p2", t.near[0]), ("y", "p1", t.near[1])):
        E = turn(c, -6 * d[a], p).reshape(-1, 64); F_ = ((o.seen["fetch", x] - o.true["fetch", x]) % p).reshape(-1, len(E)); v = (o.seen["shift", x] - o.true["shift", x]) % p if ("shift", x) in o.seen else [-1] * len(F_)
        for f_, v_, true_ in zip(F_, v, list(near) + [0] * len(F_)):      # an empty slot reads the place 0
            i = np.nonzero((E == f_[:, None]).all(0))[0]; index.append((true_ > 0, i.tolist() == [true_ % 64])); place.append((true_ > 0, len(i) == 1 and (64 * np.nonzero(E[:, i[0]] == v_)[0] + i[0]).tolist() == [true_]))
    if new_kid:      # the new store of holder 3 is asked on the same view, with the cookies of the older one
        o2 = Foe(w, kid=kid); a = o2.ask(3, again(o2, S, n), "round", know=[(x, dict(cookie=y)) for (j, x, g), y in o.cook.items() if j == 3]); index.append((True, a["out"] is not None))
    passed = len(o.good(T, "check C"))
    for j, k in old.items(): w.h[j].stores[w.kid] = k; w.h[j].forget()
    return np.array([sum(map(len, t.near)), index.count((True, True)), place.count((True, True)), index.count((False, True)), passed])
class Patient(Foe):
    """It keeps each answer in a session, and uses it if the holder later refuses the same request."""
    def ask(o, j, S, step_, n=None, **more):
        a, key = super().ask(j, S, step_, n, **more), (j, step_, S and S.nodes[-1].g, n, flat(more))
        if S and a and a["out"] is not None: o.__dict__.setdefault("kept", {})[key] = a
        return o.__dict__.get("kept", {}).get(key, a)
def in_turns(who):
    """At each request only the holder that is asked can have an approval. who(count of requests) names those whose application gives one. Gives whether it signs, and the rounds that complete."""
    w = World(net_of(0, ())); o = Patient(w)
    def hook(j, b): [w.h[x].approved.clear() for x in w.good]; w.approve(TWO, [j] * (j in who(w.count)))
    w.silent = hook; S = o.start([(TWO, (0,), (0, 0))]); [o.run(S) for _ in range(9)]; return o.has("passed", S.mus[0], 0) and o.last(TWO, 0) == w.stock(TWO), S.nodes[-1].r
def one_release(late):      # holders 2 and 3 approve steps 1 to 7, and their approvals lapse
    w = World(net_of(0, ())).approve(TWO, (2, 3), release=False); o, S = record(w, TWO, lead=2); V = value(asks(o, "low", TWO, a=0)); sent = asks(o, "end", TWO, a=0, name="low", e=V); [h.approved.clear() for h in w.h.values()]; w.approve(TWO, late)
    z = value({v: a["out"] for v in w.all if (a := o.ask(v, None, "release", args=dict(M=TWO, a=0, V=V), tests=[dict(kind="last", got=true(sent, v, sent), M=TWO, a=0, name="low", e=V)])) and a["out"] is not None})
    w1 = o.told["passed", o.mu, (0,)][1]; return z is not None and w.pub.combine(challenge(o.mu, w1), w1, z) == w.stock(TWO)

# ---- limits 4 and 6
def calm(cheat=None, silent=None):      # holder 2 coordinates, and the two forms differ in their checks only, since there is one slot
    w = World(net_of(0, ()), cheat=cheat).approve(TWO); w.silent = silent or w.silent; o = Chief(w, me=2, calm=True, order=(2, 3, 4, 1)); sig = o.sign([TWO]).get(TWO)
    return [x[1] for x in o.log if x[0] == "session"], o.named | o.owes, sig == w.stock(TWO)
def refused_deal(stored):      # these holders have stored the first deal, and a second one follows; the refusal itself is a word to the dealer and is not played
    w = World(net_of(0, ()), take=False); first_ = w.hand(w.deals, to=stored); d = w.deal(7); second = w.hand(d); t = Taker(w)
    return bool(t.take(pk=w.pub.pk, reports=rep(w, first_, t.question))), bool(t.take(pk=Public("small", d[1]["rho"], d[1]["t"]).pk, reports=rep(w, second, t.question)))
def copied(drop):
    """A second dealer of the adversary copies kid and the public key. Sessions and Low run on its stores, and their cookies go to the true stores with a request for Release."""
    w = World(net_of(0, drop), take=False); d = w.deals[1]; w.kid = w.hand(w.deals, kid=name_of(w.dealer, w.p, d["rho"], d["t"], d["salt"])); true_ = {j: h.stores[w.kid] for j, h in w.h.items()}
    kid = hostile(w, kid=w.kid); false = {j: h.stores[kid] for j, h in w.h.items()}; ms = messages(w, seen_from(w, w.deals2, kid)); pairs = []
    def use(ks): [(h.stores.update({ks[j].kid: ks[j]}), h.forget()) for j, h in w.h.items()]; RECORDS.clear()
    for M in ms:
        w.approve(M).approve(M, kid=kid); use(true_); had = response(w, M)[1]; use(false); o, S = whole_(w, M, kid); o.mu = w.pub.mu(M); V = o.opened("low", dict(M=M, a=0)); use(true_); o.kid = w.kid
        if (z := value(asks(o, "release", M, a=0, V=V))) is None: return False
        h, w1 = o.told["passed", o.mu, (0,)]; pairs.append((had, (h, w.pub.ball(challenge(o.mu, w1)), z, had[3])))
    return won(w, from_lines(w.pub, pairs)[0])
def three(w): d = other_seed(w, True); return messages(w, seen_from(w, other_seed(w, False)), seen_from(w, d, name_of(w.dealer, w.p, d[1]["rho"], d[1]["t"], d[1]["salt"])))

if __name__ == "__main__":
    print("Full size")
    w = World(net_of(0, ()), size="full"); ms = three(w); [w.approve(M) for M in ms]; got = [response(w, M) for M in ms]; had, M = [x[1] for x in got], ms[0]
    check("two messages get the standard's signatures", all(x[0] == w.stock(m) and valid(w, x[0], m) for x, m in zip(got, ms)))
    check("limit 1: the stores of holders 1 and 2 give the key, the signature that the four gave, and a second valid one; control: one store and guesses give none of them", stores(w, (1, 2), M, got[0][0]) == (True,) * 3 and not any(stores(w, (1,), M, got[0][0])))
    check("limit 2: one flipped bit in a challenge, when Low is asked again, shows the point of s2 of holder 2, and the key; control: no flip", wrong_challenge(w, M, 77) and not wrong_challenge(w, M, None))
    check("limit 2: one term left out of c s1, when Release is asked again, shows the point of s1 of holder 2, and the key; control: none left out", wrong_point(w, M, 16) and not wrong_point(w, M, None))
    check("limit 2: the g0 of an earlier session in one label, in one answer, gives the difference of two nonces, and with their signatures the key; control: a flipped bit in this label does not", wrong_label(w, ms, had, True) and not wrong_label(w, ms, had, False))
    check("limit 2: a build that reads the signs of a challenge the other way shows its point of s2 in one answer to Low, and the key; control: equal builds", two_builds(w, M, True) and not two_builds(w, M, False))
    many = (m for m in (formatted(b"y%d" % i) for i in range(10**5)) for t in [w.attempt(m, 0)] if t.end != "lines" and len(t.near[0]) > 3 and len(t.near[1]) > 1 and min(map(min, t.near)) > 0); many = [next(many) for _ in range(3)]
    a = b = 0
    for m in many: clear(); w.approve(m); a, b = a + repointed(w, m, False), b + repointed(w, m, True)
    check("limit 3: new points under the same kid, on three attempts with %d near places: Fetch shows the index iota of %d, Shift then %d whole places, and %d empty slots show as empty; check C passes at both honest holders" % tuple(a[:4]), a[1] == a[0] and a[2] >= a[0] - 2 and a[0] + a[3] == 138 and a[4] == 6)
    check("   control: under a new kid %d, %d and %d; nobody passes, and the new store gives no answer on the view" % tuple(b[1:4]), not b[1:].any())
    a, b = reseeded(w, ms, had, False), reseeded(w, ms, had, True); x = seen_from(w, other_seed(w, False)); same = sum(len(w.ends(m)) == len(x.ends(m)) for m in (formatted(b"z%d" % i) for i in range(200)))
    check("limit 3: one seed of the cheater replaced under the same kid: two messages, each signed before and after, give %d and %d equations on 1,280 values, and the key by linear algebra, for which the first message alone is too little" % tuple(a[1]), a[0] and not a[2])
    print("     the move needs messages whose released attempt keeps its number, which %d of 200 do (on values)" % same)
    check("   control: under a new kid the same move fails", not b[0])
    check("limit 3: under this second kid both messages get a second valid signature", all(valid(w, s, m) and s != x[0] for s, m, x in zip(b[3], ms, got)))
    print("Small size"); clear(); res = []
    for drop in ((), ("kid in labels",)): w = World(net_of(0, drop)); ms = three(w); [w.approve(m) for m in ms]; res.append(reseeded(w, ms, [response(w, m)[1] for m in ms], True)[0])
    check("   the control on the seed rests on kid in the labels: it holds with it, and falls without it", res == [False, True])
    a, b, c = in_turns(lambda n: (2, 3)), in_turns(lambda n: (2,)), in_turns(lambda n: (2,) if n < 12 else (3,))
    check("limit 3: a signature comes though no two honest approvals stand at one time, if those of holders 2 and 3 stand whenever these are asked; controls: of %d rounds, %d complete if holder 2 alone approves, and %d if its approval ends for good before that of holder 3 begins" % (a[1], b[1], c[1]), a[0] and b == (False, 0) and c == (False, 1))
    check("limit 3: after step 7 and a lapse of all approvals, one approval of holder 4, which has approved nothing before, releases the signature; control: none", one_release((4,)) and not one_release(()))
    check("limit 4: one silent or lying holder ends the session with checks by all and forces checks by folds, with no name; control: all answer truly", calm(silent=lambda j, b: j == 1) == calm(lie("all", how=each)) == (["left", "end"], set(), True) and calm() == (["end"], set(), True))
    check("limit 6: one silent holder stops row 10; control: four reports", not taken(lambda w, t: (w.pub.pk, rep(w, w.kid, t.question, (2, 3, 4))))(net_of(0, ())) and taken(lambda w, t: (w.pub.pk, rep(w, w.kid, t.question)))(net_of(0, ())))
    check("limit 6: a deal that all have stored passes row 10 beside the deal that follows it; control: one holder has not stored it", refused_deal((1, 2, 3, 4)) == (True, True) and refused_deal((1, 2, 3)) == (False, True))
    KID, ONE, OWN = "kid formed", "one store for a kid", "a key for cookies for each store"
    check("limit 6: a second store under a copied kid, with a key for cookies that both share, gives the key from two messages; controls: keys for cookies apart, a shared key under another kid, all rules", copied((KID, ONE, OWN)) and not (copied((KID, ONE)) or copied((OWN,)) or copied(())))
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
