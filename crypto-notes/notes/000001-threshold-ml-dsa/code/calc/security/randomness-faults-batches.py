"""The linear model of security/randomness-faults.md: stores, loaders and workers on a sharing of an ML-DSA-65 key, with faults batch by batch.

Run:  python3 randomness-faults-batches.py   (under one minute)

Real: s1 of an ML-DSA-65 key, Shamir shares modulo q, keys and streams (SHAKE256), dealing under pads with extraction by a Vandermonde matrix, the loader's tests and the three forms of the sharing of zero.
Ideal: the design around them. The workers of a batch share a uniform nonce and open nonce + c * share for a public scalar c, with no rejection.
On Shamir shares each point leaves in the clear. On additive shares (the pair-key form) each term leaves under pads that cancel in the sum. Responses leave once all signers have loaded.
Corrupt parties follow the steps. A fault shows the memory of one worker, changes what it hands to its loader, or drops one pad. A loader knows which worker calls it, and a worker cannot start another. Part 6 is a smaller model of its own.
Each value carries its linear form in the key, drawn coins and outputs of streams. The adversary is the coordinator. It holds all messages, the stores and workers of corrupt parties and what faults show,
forms each key and stream that follows from a key in hand, and solves all linear equations. "The key" means that the solution signs a message that nobody approved, for the verifier of the package cryptography.
A control must leave no equation on the key, so for uniform streams the view is independent of it.
"""
import hashlib
import itertools
import math
import sys

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa65 import GAMMA1, Q, Key, apply, centre, challenge, finish, high, lagrange, message_hash, zmul

KEY, LIFE = Key(np.random.default_rng(1)), 5
S1 = KEY.s1.ravel()
hashed = lambda n, *a: hashlib.shake_256(repr(a).encode()).digest(n)
expand = lambda n, *a: (np.frombuffer(hashed(8 * n, *a), np.uint64) % np.uint64(Q)).astype(np.int64)


def signs(s1):
    """The judge: a signature from the public key and this guess passes the stock verifier."""
    s1, rng, text = centre(s1).reshape(5, 256), np.random.default_rng(2), b"nobody approved this"
    for _ in range(300 * (np.abs(s1).max() <= 4)):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (5, 256)) // 2
        w1 = high(apply(KEY.A, y))
        ct, c = challenge(message_hash(KEY.pk, text), w1)
        sig = finish(KEY.A, KEY.t1, w1, ct, c, y + zmul(c, s1))
        if sig:
            try:
                return mldsa.MLDSA65PublicKey.from_public_bytes(KEY.pk).verify(sig, text) is None
            except InvalidSignature:
                return False
    return False


class V:
    """A vector of values with one linear form, a map from unknowns to factors."""

    def __init__(v, x, form): v.x, v.form = x % Q, {k: a % Q for k, a in form.items() if a % Q}
    def __add__(v, u): return V(v.x + u.x, {k: v.form.get(k, 0) + u.form.get(k, 0) for k in v.form.keys() | u.form.keys()}) if u else v
    def __mul__(v, a): return V(v.x * (a % Q), {k: b * a for k, b in v.form.items()})
    def __sub__(v, u): return v + u * -1
    __radd__ = __add__


class Adversary:
    def __init__(a, w): a.w, a.rows, a.keys, a.done = w, {}, set(), set()

    def see(a, x):
        if isinstance(x, bytes):
            a.keys.add(x)
        elif isinstance(x, V):
            val, form = x.x, dict(x.form)
            while form and (lead := max(form)) in a.rows:
                t, (y, row) = form[lead], a.rows[lead]
                val = (val - t * y) % Q
                for k, b in row.items():
                    form[k] = (form.get(k, 0) - t * b) % Q
                    form[k] or form.pop(k)
            if form:
                t = pow(form[lead], -1, Q)
                a.rows[lead] = val * t % Q, {k: b * t % Q for k, b in form.items()}
            else:
                assert not val.any(), "a form does not fit its values"
        elif x is not None:
            [a.see(y) for y in (x.values() if isinstance(x, dict) else x)]

    def solve(a):
        """The count of equations on each group of coefficients, and whether they give the key. Up to three missing equations are made up by the range of s1."""
        w = a.w
        while new := [(key, label) for key, label in w.made if key in a.keys and (key, label) not in a.done]:
            for key, label in new:
                a.done.add((key, label))
                made = w.made[key, label]
                a.see(hashed(32, key, label) if isinstance(made, bytes) else V(expand(w.n, key, label), made.form))
        free = [h for h in range(w.wide) if h not in a.rows]
        if len(free) > min(3, w.wide - 1):
            return w.wide - len(free), False
        found, count = np.zeros((w.wide, w.n), np.int64), np.zeros(w.n, np.int64)
        for pick in itertools.product(range(-4, 5), repeat=len(free)):
            x = {h: np.full(w.n, p) for h, p in zip(free, pick)}
            for h in range(w.wide):
                if h not in x:
                    x[h] = centre(a.rows[h][0] - sum(b * x[k] % Q for k, b in a.rows[h][1].items() if k != h))
            fits = np.all([np.abs(x[h]) <= 4 for h in x], 0)
            found, count = np.where(fits, [x[h] for h in range(w.wide)], found), count + fits
        return w.wide - len(free), bool((count == 1).all()) and signs(found.T.ravel()[:1280])


class World:
    """N parties hold a sharing of degree d, and a batch has degree d + spare. form is none, dealt, seeded or pairs, and additive names the design.
    drop names the rules that are left out, least is the smallest signer set that loaders take, and sets is the size of the sets that lack a key in the seeded form."""

    def __init__(w, N, d, C, form, drop=(), spare=0, least=None, sets=None, additive=None):
        w.N, w.d, w.C, w.form, w.drop, w.spare, w.top = N, d, C, form, set(drop), spare, d + spare
        w.additive = form == "pairs" if additive is None else additive
        w.least, w.sets = least or (d + 1 if w.additive else 2 * w.top + 1), (d if spare else d - 1) if sets is None else sets
        w.wide = 1 if w.additive else w.top + 1 + (spare if "m - f - e values" in w.drop else 0)
        w.n, w.rng, w.made, w.count, w.now, w.workers = -(-1280 // w.wide), np.random.default_rng(3), {}, w.wide, 0, 0
        s = np.append(S1, np.zeros(w.wide * w.n - 1280, np.int64)).reshape(w.n, w.wide).T
        polys = [[V(s[h], {h: 1})] + [w.coin() for _ in range(d)] for h in range(w.wide)]
        who = range(1, N + 1)
        pair, common = {x: w.rng.bytes(32) for x in itertools.combinations(who, 2)}, {U: w.rng.bytes(32) for U in itertools.combinations(who, w.sets) if form == "seeded"}
        w.loader = {i: Loader(w, i, dict(share=[at(p, i) for p in polys], pair={j: pair[min(i, j), max(i, j)] for j in who if j != i}, common={U: k for U, k in common.items() if i not in U})) for i in who}
        w.adv = Adversary(w)
        w.adv.see([w.loader[c].store for c in C])

    def unknown(w, x):
        w.count += 1
        return V(x, {w.count - 1: 1})

    def coin(w): return w.unknown(w.rng.integers(0, Q, w.n))
    def stream(w, key, *label): return w.made.get((key, label)) or w.made.setdefault((key, label), w.unknown(expand(w.n, key, label)))
    def derive(w, key, *label): return w.made.setdefault((key, label), hashed(32, key, label))
    def keeps(w, rule): return rule not in w.drop

    def open(w, S, before=(), bare=None):
        """Nonces, keys and the deal. Workers in before show their memory here. bare = (i, j): dealer i drops the pad on its message to j."""
        B = {i: Worker(w, i, S) for i in S}
        nonces = {i: x.nonce for i, x in B.items()}
        if not all([x.start(nonces) for x in B.values()]):
            return None
        sent = {i: x.deal(bare[1] if bare and bare[0] == i else None) for i, x in B.items()}
        w.adv.see(sent)
        for j, x in B.items():
            x.take({i: m[j] for i, m in sent.items() if j in m})
        w.adv.see([x.memory() for i, x in B.items() if i in w.C or i in before])
        return B

    def close(w, B, after=(), zero=(), only=None):
        """The load at the parties in only, or at all, and the responses once all have loaded. Workers in after show their memory. In zero a fault clears r before the load."""
        for i in only or B:
            B[i].load(i in zero)
            w.adv.see(B[i].memory() if i in w.C or i in after else None)
        if all(x.share for x in B.values()):
            c = int(w.rng.integers(1, Q))
            w.adv.see([x.respond(c) for x in B.values()])

    def run(w, S, plan, batches):
        """plan(b) gives the faults of batch b. The result is True once the key is out, False if no equation shows, and else None, which no row accepts."""
        for b in range(batches):
            how = plan(b)
            B = w.open(how.get("S", S), how.get("any", ()), how.get("bare"))
            if B:
                w.close(B, (*how.get("after", ()), *how.get("any", ())), how.get("zero", ()))
            w.now += 1
            rank, got = w.adv.solve()
            if got:
                return True, "after batch %d" % (b + 1)
        return None if rank else False, "%d equations in %d batches%s" % (rank, batches, "" if B else ", loaders refuse")


def at(poly, x): return sum(c * x**k for k, c in enumerate(poly))


def vanishing(U, x):
    """The polynomial of degree |U| that is 1 at 0 and 0 on U, at x."""
    return math.prod((u - x) * pow(u, -1, Q) for u in U) % Q


class Loader:
    """It alone reads the store."""

    def __init__(s, w, i, store): s.w, s.i, s.store, s.open, s.served, s.first = w, i, store, {}, set(), {}

    def hello(s, worker):
        nonce = s.w.rng.bytes(16).hex()
        s.open[nonce] = worker, s.w.now
        return nonce

    def admit(s, worker, S, nonces):
        """The identifier, if all tests pass."""
        w, b = s.w, hashed(32, S, nonces).hex()
        drawn_for, born = s.open.get(nonces.get(s.i), (None, None))
        if s.i not in S or len(S) < w.least or w.keeps("distinct") and len(set(S)) < len(S) or w.keeps("once") and b in s.served:
            return None
        if w.keeps("own nonce") and (born is None or w.keeps("for this worker") and drawn_for != worker or w.keeps("expiry") and w.now - born > LIFE):
            return None
        return b if s.first.setdefault(worker, b) == b or not w.keeps("one identifier") else None

    def keys(s, worker, S, nonces):
        """Keys for the deal and for the rest of the batch."""
        w, b = s.w, s.admit(worker, S, nonces)
        if b:
            name = b if w.keeps("keys for one batch") else w.now // 2
            pair = {j: s.store["pair"][j] for j in S if j != s.i}
            return b, {j: w.derive(k, "run", name) for j, k in pair.items()}, {j: w.derive(k, "batch", name) for j, k in pair.items()} if w.keeps("no lasting key") else pair

    def load(s, worker, S, nonces, r, handed):
        w, i, b = s.w, s.i, s.admit(worker, S, nonces)
        if not b:
            return None
        s.served.add(b)
        if w.keeps("once"):
            s.open.pop(nonces[i], None)
        zero = lambda h: 0
        if w.form == "dealt":
            zero = lambda h: r[h] * i
        elif w.form == "seeded":
            keys = {U: w.derive(k, "set", b) for U, k in s.store["common"].items()}
            handed.update({} if w.keeps("keys of sets stay") else keys)
            zero = lambda h: sum(w.stream(k, h, e) * (i**e * vanishing(U, i)) for U, k in keys.items() for e in range(1, max(w.spare, 1) + 1))
        elif w.form == "pairs":
            zero = lambda h: sum(w.stream(s.store["pair"][j], "zero", b) * (1 if j > i else -1) for j in S if j != i) * pow(lagrange(S, 0)[S.index(i)], -1, Q)
        return [x + zero(h) for h, x in enumerate(s.store["share"])]


class Worker:
    def __init__(s, w, i, S):
        w.workers += 1
        s.w, s.i, s.S, s.name, s.held, s.share = w, i, S, w.workers, {}, None
        s.nonce, s.born = w.loader[i].hello(s.name), w.now

    def live(s):
        if s.w.keeps("expiry") and s.w.now - s.born > LIFE:
            s.held = s.share = None
        return s.held is not None

    def memory(s): return [s.held, s.share] if s.live() else None

    def start(s, nonces):
        s.nonces, given = nonces, s.w.loader[s.i].keys(s.name, s.S, nonces)
        if given:
            s.b, s.held["run"], s.held["keys"] = given
        return given

    def deal(s, bare):
        """Each of the first 2 top + 1 parties deals one polynomial for nonces, and one of a degree less for r."""
        w, i = s.w, s.i
        if w.additive:
            s.held["y"] = [w.coin()]
            return {}
        s.kinds = dict(y=w.top) | (dict(r=w.top - 1) if w.form == "dealt" else {})
        if i not in s.S[:2 * w.top + 1]:
            return {}
        s.held["coins"] = polys = {k: [w.coin() for _ in range(d + 1)] for k, d in s.kinds.items()}
        return {j: {k: at(p, j) + (0 if j == bare else w.stream(s.held["run"][j], k, s.b, i, j)) for k, p in polys.items()} for j in s.S if j != i}

    def take(s, got):
        for k in () if s.w.additive else s.kinds:
            pts = {i: m[k] - s.w.stream(s.held["run"][i], k, s.b, i, s.i) for i, m in got.items()}
            pts |= {s.i: at(s.held["coins"][k], s.i)} if "coins" in s.held else {}
            s.held[k] = [sum(p * i**h for i, p in pts.items()) for h in range(s.w.wide)]

    def load(s, zero=False, ask=None):
        """Coins, keys of the deal and r go with the load. ask is another signer set with other nonces, which a faulty worker hands on."""
        if not s.live():
            return
        r = [x * 0 for x in s.held["r"]] if zero else s.held.get("r")
        s.share = s.w.loader[s.i].load(s.name, *(ask or (s.S, s.nonces)), r, s.held)
        for k in ("coins", "run") + (("r",) if s.w.keeps("r is erased") else ()):
            s.held.pop(k, None)

    def respond(s, c):
        w, i = s.w, s.i
        if not s.live():
            return None
        if not w.additive:
            return [y + x * c for y, x in zip(s.held["y"], s.share)]
        pad = sum(w.stream(k, "pad", s.b) * (1 if j > i else -1) for j, k in s.held["keys"].items())
        return s.held["y"][0] + s.share[0] * (c * lagrange(s.S, 0)[s.S.index(i)]) + pad


# ---- Plays

def turns(who, kind="after", size=1):
    """In each batch the next parties of this list are faulty."""
    return lambda b: {kind: [who[(size * b + k) % len(who)] for k in range(size)]}


def late(form, drop, how):
    """Party x is faulty in a batch, and then party y is faulty. In the pair-key form T - 1 = 2 parties are corrupt, and in the other forms f - 1 = 1."""
    w, S, x, y = (World(5, 2, [1, 2], form, drop, least=4), [1, 2, 3, 4], 3, 4) if form == "pairs" else (World(5, 2, [1], form, drop), [1, 2, 3, 4, 5], 2, 3)
    rest = [i for i in S if i != y]
    if how == "listed":                     # y starts in a batch of its own, the batch of x lists its nonce too, and x skips the deal
        other, B = w.open(S)[y], {i: Worker(w, i, S) for i in rest}
        nonces = {i: B[i].nonce if i != y else other.nonce for i in S}
        for i in (*w.C, x):
            B[i].start(nonces), B[i].load()
            w.adv.see(B[i].memory())
    else:
        B = w.open(S)
        nonces = B[x].nonces
        w.close(B, after=[x], only=None if how == "loaded" else rest)
    assert w.adv.solve() == (0, False)
    w.now += 1 if how in ("beside", "listed") else 2 * LIFE
    if how in ("later", "beside"):          # a new worker of y, faulty from its first call
        other = Worker(w, y, S)
        other.start(nonces)
    elif how != "listed":
        other = B[y]
    other.live() and other.share or other.load(ask=(S, nonces))
    served = bool(other.share)
    if not served:                          # the fault then shows what y holds in batches of its own
        other.load()
        w.close(w.open(S, before=[y]), after=[y])
    w.adv.see(other.memory())
    rank, got = w.adv.solve()
    return got or (None if rank else False), "the batch is dropped" if other.memory() is None else "the loader of y %s the identifier under which x was faulty" % ("has served" if served else "refuses")


def again(drop, new):
    """After its load a faulty worker loads again, with r = 0, on a new nonce or on the same list."""
    w = World(7, 2, [1], "dealt", drop)
    for b in range(12):
        x = w.open(SEVEN)[2 + b % 6]
        x.load()
        w.adv.see([x.memory(), w.loader[x.i].load(x.name, SEVEN, x.nonces | ({x.i: w.loader[x.i].hello(x.name)} if new else {}), [x.share[0] * 0] * w.wide, {})])
        rank, got = w.adv.solve()
        if got:
            return True, "after batch %d" % (b + 1)
    return None if rank else False, "%d equations in 12 batches" % rank


def shown_store(shown):
    w = World(5, 2, [1], "pairs")
    w.adv.see(w.loader[2].store if shown else None)
    return w.run([1, 2, 3], lambda b: dict(after=[3]), 30)


def rank(M):
    M, r = M % Q, 0
    for c in range(M.shape[1]):
        rows = np.flatnonzero(M[r:, c])
        if len(rows):
            M[[r, r + rows[0]]] = M[[r + rows[0], r]]
            M[r + 1:] = (M[r + 1:] - np.outer(M[r + 1:, c] * pow(int(M[r, c]), -1, Q) % Q, M[r])) % Q
            r += 1
            if r == len(M):
                break
    return r


def premise(N, f, e, sets, more=0):
    """The seeded form, over all C of at most f parties and all E with f + e + more parties in all: is zeta at E uniform beside the keys of C? It gives True if some pair fails."""
    terms = [(set(U), k) for U in itertools.combinations(range(1, N + 1), sets) for k in range(1, max(e, 1) + 1)]
    table = np.array([[i**k * vanishing(U, i) % Q for U, k in terms] for i in range(N + 1)])
    bad = total = 0
    for both in itertools.combinations(range(1, N + 1), f + e + more):
        for c in range(min(f, f + e + more - 1) + 1):
            for C in itertools.combinations(both, c):
                E = [i for i in both if i not in C]
                total, bad = total + 1, bad + (rank(table[np.ix_(E, [n for n, (U, k) in enumerate(terms) if U >= set(C)])]) < len(E))
    return bad > 0, "uniform in %d of %d cases" % (total - bad, total)


def short(B):
    """Three short additive shares, party 1 corrupt. A sharing of zero with entries uniform in [-B, B] moves the shares of 2 and 3, which show in turn. The middle of the range seen is the share, after some 30 B batches.
    The remark gives the chance that a piece passes a test on a box of the whole range gamma1 that hides each shift by c times entries up to 4 + B. It is a rough stand-in for Rime's test."""
    rng = np.random.default_rng(4)
    two = rng.integers(-4, 5, 1280)
    share, n = {1: rng.integers(-4, 5, 1280), 2: two}, 0
    share[3] = S1 - share[1] - two
    low, top = {2: Q, 3: Q}, {2: -Q, 3: -Q}
    chance = "a piece passes with chance %.1e" % max(0, 1 - 49 * (4 + B) / GAMMA1)**1280
    while n < 2**15:
        for i, sign in itertools.islice(itertools.cycle(((2, 1), (3, -1))), max(n, 2)):
            x = centre(share[i] + sign * rng.integers(-B, B + 1, 1280))
            low[i], top[i] = np.minimum(low[i], x), np.maximum(top[i], x)
        n += max(n, 2)
        if signs(share[1] + sum((low[i] + top[i]) // 2 for i in low)):
            return True, "after %d batches; %s" % (n, chance)
    return False, "after %d batches; %s" % (n, chance)


bad = False


def show(kind, text, result, words=("the key", "no key")):
    global bad
    fits = result[0] is not None and result[0] == (kind == "event")
    bad |= not fits
    print("%-7s | %s | %s; %s%s" % (kind, text, words[not result[0]], result[1], "" if fits else " | UNEXPECTED"), flush=True)


FIVE, SEVEN = [1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7]
print("1. Shamir shares of degree 2, seven parties, worker faults after the load")
show("event", "no refresh, one corrupt party, one faulty party a batch", World(7, 2, [1], "none").run(SEVEN, turns(SEVEN[1:]), 60))
show("event", "no refresh, nobody corrupt, one faulty party a batch", World(7, 2, [], "none").run(SEVEN, turns(SEVEN), 60))
show("control", "dealt form, one corrupt party, one faulty party a batch", World(7, 2, [1], "dealt").run(SEVEN, turns(SEVEN[1:]), 60))
show("control", "dealt form, nobody corrupt, two faulty parties a batch", World(7, 2, [], "dealt").run(SEVEN, turns(SEVEN, size=2), 60))
show("event", "dealt form, one corrupt party, two faulty parties in one batch", World(7, 2, [1], "dealt").run(SEVEN, turns(SEVEN[1:], size=2), 60))
show("event", "dealt form, one faulty party beside two corrupt ones", World(7, 2, [1, 2], "dealt").run(SEVEN, turns(SEVEN[2:]), 60))
show("event", "dealt form, the worker keeps its share of r", World(7, 2, [1], "dealt", ["r is erased"]).run(SEVEN, turns(SEVEN[1:]), 60))
show("event", "dealt form, the worker holds the lasting pair keys, which give the keys of the deal", World(7, 2, [1], "dealt", ["no lasting key"]).run(SEVEN, turns(SEVEN[1:]), 60))
show("event", "dealt form, a fault also clears r before the load", World(7, 2, [1], "dealt").run(SEVEN, lambda b: dict(after=[2 + b % 6], zero=[2 + b % 6]), 60))
show("event", "dealt form, worker faults before the load too", World(7, 2, [1], "dealt").run(SEVEN, turns(SEVEN[1:], "any"), 60))
for rule, new, text in (("one identifier", True, "under a new identifier"), ("once", False, "under the same identifier")):
    show("event", "dealt form, the worker can call its loader again " + text, again([rule], new))
    show("control", "the same under all tests", again([], new))
print("2. Pair-key form, T = 3 of 5, worker faults anywhere in the batch")
show("event", "no refresh, two corrupt parties, one faulty party in a set of four", World(5, 2, [1, 2], "none", additive=True).run(FIVE[:4], turns([3, 4], "any"), 60))
show("control", "two corrupt parties, one faulty party a batch in a set of four", World(5, 2, [1, 2], "pairs").run(FIVE[:4], turns([3, 4], "any"), 60))
show("event", "two faulty parties in a set of four", World(5, 2, [1, 2], "pairs").run(FIVE[:4], turns([3, 4], "any", 2), 60))
show("event", "the coordinator names a set of T", World(5, 2, [1, 2], "pairs").run(FIVE[:3], turns([3], "any"), 60))
show("control", "the same, where loaders refuse fewer than T + 1", World(5, 2, [1, 2], "pairs", least=4).run(FIVE[:3], turns([3], "any"), 60))
show("event", "a list of T + 1 that names the faulty party twice, where loaders count entries", World(5, 2, [1, 2], "pairs", ["distinct"], least=4).run([1, 2, 3, 3], turns([3], "any"), 60))
show("control", "the same under all tests", World(5, 2, [1, 2], "pairs", least=4).run([1, 2, 3, 3], turns([3], "any"), 60))
show("control", "two faulty parties a batch in a set of five, loaders refuse fewer than T + 2", World(5, 2, [1, 2], "pairs", least=5).run(FIVE, turns([3, 4, 5], "any", 2), 60))
show("event", "one corrupt party, the store of party 2 has shown once, party 3 is faulty in a set of three", shown_store(True))
show("control", "the same with that store hidden", shown_store(False))
print("3. The identifier. Each of two parties is faulty once")
for form in ("pairs", "seeded"):
    for rule, how, text in (("own nonce", "later", "a later worker hands on the old identifier, and the loader serves each one once"),
                            ("for this worker", "beside", "a second live worker hands it on, and the loader takes any open nonce of its own"),
                            ("one identifier", "listed", "two lists hold the nonce of one worker, and the loader serves either"),
                            ("expiry", "held", "the coordinator holds the batch open before the load of y, with no expiry"),
                            ("expiry", "loaded", "it holds the batch open after all loads, with no expiry")):
        show("event", form + ": " + text, late(form, [rule], how))
        show("control", form + ": the same under all tests", late(form, [], how))
show("event", "dealt: it holds the batch open after all loads, with no expiry", late("dealt", ["expiry"], "loaded"))
show("control", "dealt: the same under all tests", late("dealt", [], "loaded"))
print("4. Seeded form, worker faults anywhere in the batch")
for N, f, n in ((3, 1, 60), (5, 2, 60), (7, 2, 60), (7, 3, 30), (10, 4, 8)):
    who = list(range(1, N + 1))
    text = "N = %d, f = %d, f - 1 corrupt parties, one faulty party a batch" % (N, f)
    show("control", text, World(N, f, who[:f - 1], "seeded").run(who, turns(who[f - 1:], "any"), n))
    show("event", text + ", keys of the batch serve two batches", World(N, f, who[:f - 1], "seeded", ["keys for one batch"]).run(who, turns(who[f - 1:], "any"), n))
    if f > 1:
        show("event", text + ", keys for sets of f - 2", World(N, f, who[:f - 1], "seeded", sets=f - 2).run(who, turns(who[f - 1:], "any"), n))
show("event", "N = 5, f = 2, the loader hands the worker its keys of sets for the batch", World(5, 2, [1], "seeded", ["keys of sets stay"]).run(FIVE, turns(FIVE[1:], "any"), 60))
show("event", "N = 7, f = 2, a corrupt party outside the five signers, two faulty parties a batch", World(7, 2, [7], "seeded").run(FIVE, turns(FIVE, "any", 2), 30))
show("control", "the same with one faulty party a batch", World(7, 2, [7], "seeded").run(FIVE, turns(FIVE, "any"), 30))
show("control", "two faulty parties a batch in the dealt form, after the load", World(7, 2, [7], "dealt").run(FIVE, turns(FIVE, size=2), 30))
WORDS = ("not uniform", "uniform")
for N, f in ((3, 1), (5, 2), (7, 2), (7, 3), (10, 3), (10, 4)):
    show("control", "the premise on zeta at N = %d, f = %d, all C and E of f parties in all" % (N, f), premise(N, f, 0, f - 1), WORDS)
show("event", "the same at N = 7, f = 3 with keys for sets of f - 2", premise(7, 3, 0, 1), WORDS)
show("event", "the same at N = 7, f = 3 with one party more", premise(7, 3, 0, 2, 1), WORDS)
print("5. Spare degree, beside f corrupt parties")
for f, e in ((2, 1), (1, 2)):
    text = "f = %d, e = %d, seven dealers, " % (f, e)
    show("control", text + "dealt form, e faulty parties a batch after the load", World(7, f, SEVEN[:f], "dealt", spare=e).run(SEVEN, turns(SEVEN[f:], size=e), 40))
    show("event", text + "dealt form, e + 1 faulty parties", World(7, f, SEVEN[:f], "dealt", spare=e).run(SEVEN, turns(SEVEN[f:], size=e + 1), 40))
    show("control", text + "seeded form, e faulty parties a batch, anywhere", World(7, f, SEVEN[:f], "seeded", spare=e).run(SEVEN, turns(SEVEN[f:], "any", e), 40))
    show("event", text + "seeded form, e + 1 faulty parties", World(7, f, SEVEN[:f], "seeded", spare=e).run(SEVEN, turns(SEVEN[f:], "any", e + 1), 40))
    show("event", text + "seeded form, e faulty parties, m - f values from a dealing", World(7, f, SEVEN[:f], "seeded", ["m - f - e values"], e).run(SEVEN, turns(SEVEN[f:], "any", e), 40))
bare = lambda b: dict(after=[2], bare=(3 + b % 5, 2))
show("event", "f = 1, e = 2, dealt form, a dealer drops one pad and the receiver is faulty after the load, m - f values", World(7, 1, [1], "dealt", ["m - f - e values"], 2).run(SEVEN, bare, 40))
show("control", "the same with m - f - e values", World(7, 1, [1], "dealt", spare=2).run(SEVEN, bare, 40))
for f, e in ((1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (4, 1)):
    show("control", "the premise on zeta at f = %d, e = %d, N = %d, all C of at most f and E with f + e parties in all" % (f, e, 2 * (f + e) + 1), premise(2 * (f + e) + 1, f, e, f), WORDS)
show("event", "the same at f = 2, e = 1 with one party more", premise(7, 2, 1, 2, 1), WORDS)
print("6. Short shares")
for B in (4, 16, 64, 256):
    show("event", "a sharing of zero with entries up to %d" % B, short(B))
show("control", "a uniform sharing of zero, for as many batches as entries up to 1,000 would take", short(Q // 2))
print("7. Counts")
print("keys at a party in the seeded form:", ", ".join("%d at %d of %d" % (math.comb(N - 1, (T - 1) // 2 - 1), T, N) for T, N in ((3, 5), (7, 10), (17, 25))))
print("dealers at 17 of 25: %d, and %d at e = 1" % (2 * 8 + 1, 2 * (8 + 1) + 1))
stream = sum(15360 * 4 * 2**28 / p for p in (232798721, 234572801, 232207361, 231024641, 236346881, 236938241))
print("Graupel, bytes of stream for the pair-key form on the opening key: %.0f for a co-signer, %.2f MB at 17 signers" % (stream, 16 * stream / 1e6))
print("majority Moulin, dealt form: %d values; modulo q %.1f%% more at K = 4 and %.1f%% at K = 32; modulo P %.2f%% more output values at K = 4" % (1280 + 128, 128000 / (5632 * 4), 128000 / (5632 * 32), 12800 / (6130 * 4 + 2816)))
print("Gyre, dealt form: 1280 values, %.2f%% of the 137077 of one attempt" % (128000 / 137077))
sys.exit(bad)
