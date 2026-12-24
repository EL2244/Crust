"""A corrupt coordinator with holder 1, recorded sessions, messages found on values, and tools for the plays."""
from _yedoma_stateless_chief import *

class Foe(Chief):
    """It goes on whatever checks and tests give. 'skip' names those that it does not ask."""
    skip = ()
    def keeps(o, rule): return True
    def stands(o): return o.f
    def formed(o, j, good): return True
    def least(o, node): return o.f + 1 if all(b.kind == "bare" for b in node.places) else 2 * o.f + 1
    def check(o, S, name):
        if name not in o.skip: move = o.move; o.move = move or (lambda r: None); super().check(S, name); o.move = move
        return True
    def tested(o, sent, test): o.passed = super().tested(sent, test); return o.w.all
    def good(o, S, name, n=-1): return [j for j in o.w.good if (j, name, S.nodes[n].marks[name].g) in o.cook]
    def made(o, S, stop):
        """Extends the view by replies of zeros, which nobody has sent."""
        while not stop(S.nodes[-1]): o.push(S, {b.name: np.zeros((b.n,) + b.ring.vtail, b.ring.dtype) for b in S.nodes[-1].places})
    def mac(o, v, kind, *c): return o.own().tag(o.me, v, kind, *c)
    def point(o, S, name): n = S.nodes[at(S, name)]; return o.own().mine(n)[name]

def at(S, name): return next(i for i, n in enumerate(S.nodes) if name in n.marks or any(b.name == name for b in n.places))
def seen(o, name): return lambda S: name in o.seen
RECORDS, SHAPING = {}, set()
_forms = Holder.forms
def forms(s, rule): SHAPING.add(rule); return _forms(s, rule)
Holder.forms = forms
def record(w, M, atts=(0,), gate=(0, 0), version="one", lead=4, more=(), kid=None, **head):
    """A whole session on true replies, as the coordinator has it. Gives a fresh coordinator and the session."""
    key = (kid or w.kid, M, atts, gate, version, lead, more, frozenset(w.net.drop & (SHAPING | FORMING)), flat(head)); o = Foe(w, version=version, kid=kid, seed=flat([M, atts, gate, lead]))
    if key not in RECORDS or not all(w.h[j].approved.get((o.kid, version, m)) is not None for j in w.good for m in (M, *[x[0] for x in more])):
        S = o.start([(M, atts, gate), *more], lead, **head); end = o.run(S); got = (S, o.cook, o.facts, o.told, o.open, o.seen)
        if end == "end": RECORDS[key] = got
    else: got = RECORDS[key]
    S, cook, facts, told, op, o.true = got; o.cook, o.facts, o.told, o.open, o.seen = dict(cook), {x: dict(c) for x, c in facts.items()}, dict(told), dict(op), {}
    return o, Box(**vars(S) | dict(view=S.view[:], nodes=S.nodes[:], at={}, used={}, done=set(S.done)))
def branch(o, S, name, lie, until, skip=()):
    """Goes back to the round of a place, changes its reply and runs on. Gives the true reply at a later place, or None."""
    if not any(b.name == name for n in S.nodes for b in n.places): return None
    o.back(S, at(S, name)); S.done = {x for x in S.done if any((j, x, S.nodes[-1].marks[x].g) in o.cook for j in o.w.good)}; o.skip, o.seen = skip, {}
    o.move = lambda r: r.update({name: lie(r[name].copy())}) if name in r else None; o.run(S, until if callable(until) else seen(o, until)); o.move = None
    return True if callable(until) else o.seen.get(until)
def solve(A, b, m):
    """A solution of A x = b modulo a prime, with free unknowns at 0."""
    A, piv, r = np.concatenate([A % m, np.reshape(b, (len(A), -1)) % m], 1), [], 0
    for c in range(A.shape[1] - 1):
        if r < len(A) and len(nz := np.nonzero(A[r:, c])[0]):
            A[[r, r + nz[0]]] = A[[r + nz[0], r]]; A[r] = A[r] * pow(int(A[r, c]), -1, m) % m; rows = np.arange(len(A)) != r; A[rows] = (A[rows] - A[rows, c:c + 1] * A[r]) % m; piv.append(c); r += 1
    x = np.zeros(A.shape[1] - 1, np.int64); x[piv] = A[:r, -1]; return x
def apart(w, dx): return solve(w.pub.A.T, dx * pow(-16, -1, Q) % Q, Q)      # the difference of two nonces from that of their x
def gate_of(w, M, n=0, page=0, version="one"): r = w.truth(version); x = r.draw(P, fixed(r, w.pub.mu(M), "gate", n, page), r.ver["page"]) + 8191; return x[x >> 20 > 0] % 1024
def counts(w, M, a=0, V=None): t = w.attempt(M, a); g = gate_of(w, M)[:64]; return None if len(g) < 64 else w.pub.count(t.u + g if V is None else V, t.c, t.w1)

W0 = World(net_of(0, ()))
def find(test, skip=0, w=W0, start=0):
    for i in range(start, 10**6):
        M = formatted(b"m%d" % i)
        if len(gate_of(w, M)) >= 64 and len(gate_of(w, M, 1)) >= 64 and test(M):
            if not skip: return M
            skip -= 1
ends = lambda *e, version="one": lambda M: [W0.attempt(M, a, version).end for a in range(len(e))] == list(e)
decided = lambda M, a=0: (lambda s, d, e: not s.sum() <= 3 < (s | d).sum())(*counts(W0, M))
TWO = find(lambda M: ends("sign", "sign")(M) and decided(M) and counts(W0, M)[0].sum() > 0); OTHER = find(lambda M: ends("sign")(M) and decided(M) and M != TWO)
NEAR = find(lambda M: ends("sign")(M) and all(len(x) and x[0] > 15 for x in W0.attempt(M, 0).near)); LOW = find(lambda M: ends("low", "sign", "sign")(M)); ZED = find(ends("z", "sign")); SHORT = find(ends("lines", "sign"))
OUT = find(lambda M: ends("count", "sign")(M) and decided(M) and W0.attempt(M, 0).hints <= 8); BAND = find(lambda M: ends("sign")(M) and not decided(M)); DOUBT = find(lambda M: ends("sign")(M) and decided(M) and counts(W0, M)[1].any())
CROSS = find(lambda M: ends("sign", "sign")(M) and decided(M) and W0.attempt(M, 0, "two").end in ("low", "z", "lines"))
def world(net, *msgs, **more):
    w = World(net, **more)
    for M in msgs if w.kid else (): w.approve(M)
    return w
def tops(V, e, k=8):
    """A vector near V on which more than the bound of places hint for sure."""
    V = V.copy(); V[np.nonzero(e > 300)[0][:k]] = 200; return V
def second(w, sig, M, version="one"):
    """The judge of a second signature: sig is valid and is not the standard's, and holders that restart give the standard's too."""
    def first(i): [h.forget() for h in w.h.values()]; return Foe(w, version=version, seed=("first", i)).sign([M]).get(M)
    return w.second(sig, M, version) and any(first(i) == w.stock(M, version) for i in range(5))
def after(o, M, a, **more):
    """Signs on attempt a, with a session for a further gate if one is due."""
    mu = o.w.pub.mu(M); n = sum(("count", mu, (b,)) in o.facts for b in range(a)); o.move, o.skip = None, ()
    if ("gate", mu, (n, 0)) not in o.facts: o.run(o.start([(M, (a,), (n, 0))], 4))
    return second(o.w, o.last(M, a, **more), M)
