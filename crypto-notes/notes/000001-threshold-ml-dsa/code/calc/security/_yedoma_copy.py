"""Parties on messages for randomness-yedoma-copy.py, by specs/seed-engine.md (sections 3, 4, 6, 7, 11 and 12), specs/yedoma.md (sections 5, 6, 8 and 10)
and, for the weights and levels of a check, proofs/seed-engine.md (section 4). There are no slots.

Real, at ML-DSA-65's sizes: the set-up of seeds with its echo, salts, names, Join, seeds of all sets, points, masks, pads on the digest, the chain,
inputs, notes, panels, tags and seals. A stream is a generator that is seeded by SHAKE256 of key and label.
Ideal: ML-KEM, and the places of kind "ideal". These stand for circuits on bits, the opening of rho, the levels of a check and the test of ties.
In a run of all holders a trusted function forms their reply from the points of the holders. On any other view the coordinator names it.
Programs are cut to the places that the plays read, with their order kept, and a coin of the link is eleven residues. Verdicts are left out but for
the test of ties in ties(): honest runs of all holders pass, and no copy is led as far as a verdict.
"""
import itertools
from functools import lru_cache
from types import SimpleNamespace as Box

from _mldsa65 import *

P = 1021


def enc(x):
    if isinstance(x, bytes): return b"b" + len(x).to_bytes(4, "little") + x
    if isinstance(x, np.ndarray): return enc(np.ascontiguousarray(x, np.int64).tobytes())
    if isinstance(x, dict): return enc(sorted(x.items(), key=lambda t: enc(t[0])))
    if isinstance(x, frozenset): return enc(sorted(x))
    if isinstance(x, (list, tuple)): return b"l" + len(x).to_bytes(4, "little") + b"".join(map(enc, x))
    return enc(repr(x).encode())
def H(*x, n=32): return shake256(enc(x), n)
@lru_cache(2048)
def stream(key, label, shape, m):
    x = np.random.default_rng(list(H(key, label))).integers(0, m, shape); x.flags.writeable = False
    return x
def xor(*xs): return np.bitwise_xor.reduce([np.frombuffer(x, np.uint8) for x in xs]).tobytes() if xs else bytes(32)
def sets(n, f): return [frozenset(U) for U in itertools.combinations(range(n), f)]
def panel(k, n, f): return tuple((k + i) % n for i in range(f + 1))
def value(points, m): return interpolate([j + 1 for j in points], list(points.values()), 0, m)      # holder j has the point j + 1
def phi(U, j, m):
    out = 1
    for u in U: out = out * (u - j) * pow(u + 1, -1, m) % m
    return out


class Stop(Exception):
    """A process refuses. The argument names the test."""


class Form:
    """The plain form, or the sealed form less the rules in drop. fresh and wide are its options for inputs and for D'."""
    def __init__(s, sealed=False, drop=(), fresh=False, wide=False): s.sealed, s.drop, s.fresh, s.wide = sealed, drop, fresh, wide
    def has(s, rule): return s.sealed and rule not in s.drop

    def sealers(s, plan, r, n):
        """The senders of sealed places. All n holders are guards."""
        gate = {"input": s.has("gate on inputs") and not s.fresh, "note": s.has("gate on notes")}
        return {j for x in plan if r > 1 and gate.get(x.kind, s.has("gate on panels") and len(x.senders) < n) for j in x.senders}


# The set-up.
class Kem:
    def __init__(s): s.table = {}
    def encaps(s, to, coins):
        ct, secret = H("ciphertext", to, coins), H("secret", to, coins); s.table[to, ct] = secret
        return ct, secret
    def decaps(s, to, ct): return s.table[to, ct]


def ends(U, n):
    out = [x for x in range(n) if x not in U]
    return out[sum(U) % len(out)], out[(sum(U) + 1) % len(out)]


def set_up(j, n, f, lasting, fresh, form, kem, cheat=None):
    """Algorithm 6. cheat, for a corrupt holder only: other coins toward some holders, other values of some seeds, and no test."""
    others, cheat = [l for l in range(n) if l != j], cheat or Box(coins={}, seeds={}, tests=True)
    s = H(lasting.kappa, "sealed-setup", j, n, f, fresh, n=64) if form.sealed else fresh
    salts = yield H("setup-salt", s)
    if salts[j] != H("setup-salt", s): raise Stop("salt of the set-up")
    name = H("setup-name", form.sealed, n, f, salts)
    out = {l: kem.encaps(l, cheat.coins.get(l) or H("setup-coins", lasting.d, s, name, j, l)) for l in others}
    got, pair = (yield {l: out[l][0] for l in others}), {}
    for l in others:
        both = sorted([(j, *out[l]), (l, got[l], kem.decaps(j, got[l]))])
        pair[l] = H("setup-pair", name, both if form.sealed else [(x[0], x[2]) for x in both])
    seed = {U: cheat.seeds.get(U) or H(pair[sum(ends(U, n)) - j], "setup-key", U) for U in sets(n, f) if j in ends(U, n)}
    sends = lambda a, v: [U for U in sets(n, f) if ends(U, n)[0] == a and v not in U and v not in ends(U, n)]
    got = yield {v: [xor(seed[U], H(pair[v], "setup-send", j, v, U)) for U in sends(j, v)] for v in others}
    seed |= {U: xor(x, H(pair[l], "setup-send", l, j, U)) for l in others for U, x in zip(sends(l, j), got[l])}
    mark = {l: H("setup-both", name, {U: k for U, k in seed.items() if l not in U}) for l in others}
    got = yield {l: H(pair[l], "setup-echo", j, l, mark[l]) for l in others}
    if cheat.tests and any(got[l] != H(pair[l], "setup-echo", l, j, mark[l]) for l in others): raise Stop("echo of the set-up")
    return Box(j=j, n=n, f=f, name=name, pair=pair, seed=seed, mark=mark, kappa=H(lasting.kappa, "kept", j, name), share=None)


def relay_set_up(live, rec=None):
    """Runs the live holders. The others speak from the record. Gives the stores and the record."""
    log, sent = [], {j: next(x) for j, x in live.items()}
    for r in range(4):
        sent = (rec[r] if rec else {}) | sent; log.append(sent); new, stores = {}, {}
        for j, x in live.items():
            try: new[j] = x.send(sent if r == 0 else {l: m[j] for l, m in sent.items() if l != j})
            except StopIteration as end: stores[j] = end.value
        sent = new
    return stores, log


# A process.
PRINTS = {}
def printed(d):
    if id(d) not in PRINTS: PRINTS[id(d)] = d, H("print", d.name, d.pair, d.seed, d.mark, d.share and vars(d.share))      # a store never changes in place
    return PRINTS[id(d)][1]
def place(name, kind, senders=(), m=0, shape=0, form=None): return Box(name=name, kind=kind, senders=tuple(senders), m=m, shape=shape, form=form)


class Process:
    """One start of a holder's program on a store. Others see it through salt, join, joined, start and step, and may swap its disk."""

    def __init__(s, disk, form, corrupt=False):
        s.disk, s.form, s.corrupt, s.j, s.n, s.f = disk, form, corrupt, disk.j, disk.n, disk.f
        s.count, s.own_salt, s.held, s.approved, s.run, s.box, s.shift = 0, None, {}, set(), None, None, 0      # shift: what a corrupt dealer adds to its numbers

    def read(s):
        """The rule "kept print" joins the engine's test of the print and the test on admitted keys in specs/yedoma.md, section 2, which both forms have."""
        if "kept print" not in s.form.drop and not s.corrupt and s.kept != printed(s.disk): raise Stop("the kept print")
        return s.disk

    def salt(s, kid, fresh):
        d = s.disk; s.kept, s.count = printed(d), s.count + 1
        if s.form.sealed: s.own_salt = H(d.kappa, "sealed-salt", s.j, d.name, kid, s.kept if s.form.has("print") else 0, s.count, fresh, n=64)
        else: s.own_salt = H("salt", fresh, kid, d.name, s.j, n=64)
        return s.own_salt

    def key(s, l): d = s.read(); return (d.pair[l], d.mark[l] if s.form.sealed else 0)
    def mac(s, a, v): return H(s.key(a + v - s.j), "join", s.rid, a, v)
    def tag(s, l, j, r, g): return H(s.key(l + j - s.j), "seal-tag", r, g if s.form.has("tags read the view") else s.rid, l, j)
    def pad(s, l, r, g, x): return (1 if s.j < l else -1) * stream(s.read().pair[l], ("pad", r, g, x.name), x.shape, x.m)

    def join(s, request, program):
        if not s.corrupt and (request["salts"][s.j] != s.own_salt or request["setup"] != s.read().name): raise Stop("its salt")
        s.own_salt, s.r, s.rid = None, 0, H("name", request, n=64); s.g, s.run = s.rid, program(s, request["body"])
        return {v: s.mac(s.j, v) for v in range(s.n) if v != s.j}

    def joined(s, total):
        if not s.corrupt and total != xor(*[s.mac(l, s.j) for l in range(s.n) if l != s.j]): raise Stop("Join")
        return next(s.run)

    def start(s, request):
        """A run after the message, among all holders."""
        if request["mu"] not in s.approved: raise Stop("approval")
        if request["attempt"] not in s.held.get("ready", ()): raise Stop("one run for an attempt")
        s.held["ready"].remove(request["attempt"]); s.r, s.g = 0, H("run", request, n=64); s.run = fetch(s, request)
        return next(s.run)

    def step(s, reply):
        try: return s.run.send(reply)
        except StopIteration: s.run = None

    def pieces(s, label, shape, m, family=None): return {U: stream(k, label, shape, m) for U, k in s.read().seed.items() if family is None or U in family}
    def drawn(s, label, shape, m, family=None): return sum((x * phi(U, s.j, m) % m for U, x in s.pieces(label, shape, m, family).items()), np.zeros(shape, np.int64)) % m
    def known(s, label, shape, m, family=None): return sum(s.pieces(label, shape, m, family).values()) % m      # no set of the family holds s.j
    def mask(s, name): return ("mask", s.rid, s.r + 1, name, s.g if s.form.sealed and s.form.fresh and s.r else 0)
    def bytes(s, name): return place(name, "ideal", form=lambda: {U: H(k, "src", s.rid, name) for U, k in s.read().seed.items()})
    def narrow(s): return range(s.n) if s.form.has("gate on panels") else panel(0, s.n, s.f)      # in the sealed form the guards send short places

    def send(s, plan):
        """One round: the message, one reply, the test of the sum of tags, and the chain."""
        body, lists, r = {}, {}, s.r + 1
        for x in plan:
            if x.kind == "ideal": s.box = x.form()
            elif s.j not in x.senders: continue
            elif x.kind == "note": body[x.name] = lists[x.name] = x.form()
            elif x.kind == "input": body[x.name] = lists[x.name] = x.form() ^ np.bitwise_xor.reduce(list(s.pieces(s.mask(x.name), x.shape, x.m).values()))
            else:
                w = lagrange([l + 1 for l in x.senders], 0, x.m)[x.senders.index(s.j)]
                body[x.name] = (w * x.form() + sum(s.pad(l, r, s.g, x) for l in x.senders if l != s.j)) % x.m
        Z = s.form.sealers(plan, r, s.n); sealed = s.j in Z and not s.corrupt; toward = [s.tag(l, s.j, r, s.g) for l in range(s.n) if l != s.j] if sealed else []
        if sealed: body = seal(np.concatenate([v.ravel() for v in body.values()]).astype("<u8").tobytes(), r, s.j, s.g, toward)
        reply = yield Box(body=body, tags={j: s.tag(s.j, j, r, s.g) for j in Z if j != s.j}, plan=[place(x.name, x.kind, x.senders, x.m, x.shape) for x in plan])
        if sealed and lists and s.form.has("test of the sum of tags") and reply["K"] != xor(*toward): raise Stop("the sum of tags")
        e = reply["e"] if s.corrupt else reply["e"] | lists; s.r, s.g = r, chain(r, s.g, e)
        return e


def chain(r, g, e): return H("chain", r, g, e, n=64)
def seal(data, r, j, g, tags): return xor(data, H("seal", r, j, g, tags, n=len(data)))


# Programs.
TRIT, ROOT, CANDIDATES = pow(1898495, -1, Q), 1862315, 3080
def trits(a, square, cube): root = inverse(power(cube, ROOT)); return (a * root - square * (root * root % Q)) % Q * TRIT % Q
def kept(fold): return np.flatnonzero(fold >> 6)[:2816]
def cuts(size, n): return [(size * k // n, size * (k + 1) // n) for k in range(n)]


def keygen(s, _):
    every, n = range(s.n), CANDIDATES
    a, mu, xi = s.drawn(("src", s.rid, "a"), 2 * n, Q), s.drawn(s.mask("square"), 2 * n, Q), s.drawn(("src", s.rid, "digit"), n, P)
    square = (mu + (yield from s.send([place("square", "kept", every, Q, 2 * n, lambda: (a * a - mu) % Q)]))["square"]) % Q
    cube = (yield from s.send([place("cube", "open", every, Q, 2 * n, lambda: a * square % Q)]))["cube"]
    if (power(power(cube, ROOT), 3) != cube).any() or not cube.all(): raise Stop("cubes")
    x = trits(a, square, cube); x = (x[:n] + 3 * x[n:]) % Q
    fold = (yield from s.send([place("fold", "ideal", form=lambda: (x, xi))]))["fold"]; at = kept(fold)
    rho = (yield from s.send([s.bytes("rho")]))["rho"]
    s1, s2 = x[at][:1280].reshape(L, N), x[at][1280:].reshape(K, N); t = ((apply(expand_a(rho), s1) + s2) % Q).ravel()
    e = yield from s.send([place(("t", k), "open", panel(k, s.n, s.f), Q, hi - lo, lambda lo=lo, hi=hi: t[lo:hi]) for k, (lo, hi) in enumerate(cuts(1536, s.n))])
    s.held["share"] = Box(kid=H("keyname", s.g), rho=rho, t=np.concatenate([e["t", k] for k in every]).reshape(K, N), s1=s1, s2=s2, p2=((fold - 7 - xi) % P)[at][1280:].reshape(K, N))


def lines_q(n): return -(-(n + int(n ** 0.5)) * Q // (7 << 20))
def lines_p(n): return -(-1021 * (n + int(n ** 0.5) + 2) // 960)
def filled(v, h, c):
    """The lines with a top other than 0 fill c parts K and then c parts F. Zeros stand where no line is left."""
    at = np.flatnonzero(h)[:1280 * c]; v = np.r_[v[at], np.zeros(1280 * c - len(at), np.int64)]
    return np.concatenate([v[:768 * c].reshape(c, 3, N), v[768 * c:].reshape(c, 2, N)], 1) % Q
def groups(turn, n, f):
    """The families of the leaders of a turn, and last their set."""
    lead = panel(turn, n, f)[:f]
    return [[U for U in sets(n, f) if d not in U and U >= set(lead[:i])] for i, d in enumerate(lead)] + [[frozenset(lead)]]


def leaders(s, body):
    c, turn = body; n, A, lead, k0 = lines_q(1280 * c), expand_a(s.read().share.rho), panel(turn, s.n, s.f)[:s.f], 8192 + s.f
    xi = s.drawn(("src", s.rid, "nonce"), n, Q); own = s.known(("src", s.rid, "nonce"), n, Q, groups(turn, s.n, s.f)[lead.index(s.j)]) if s.j in lead else None
    yield from s.send([place(("early", d), "input", [d], 1 << 23, n, lambda: own) for d in lead])
    h = (yield from s.send([place("tops", "ideal", form=lambda: (xi, k0))]))["tops"]
    yield from s.send([place(("late", d), "input", [d], 1 << 23, 1536 * c, lambda: (-16 * apply(A, filled(own, h, c)) % Q).ravel()) for d in lead])
    s.held |= dict(rid=s.rid, y=filled(xi + k0 - (h << 20) - GAMMA1 + 1, h, c), ready=set(range(c)))


def pool(s, label, count, m):
    """Lines of the code x1 + X^8 (1 + X^6)(1 + X^2) x2 on nine dealers: the points of all lines, and the own two words."""
    g = -(-count // 9); pts, own = np.zeros((2, 9, g), np.int64), np.zeros((2, g), np.int64)
    for U, x in s.pieces(("src", s.rid, label), (2, 9, g), m).items():
        x = x.copy(); x[:, sorted(U)] = 0; pts, own = (pts + x * phi(U, s.j, m)) % m, (own + x[:, s.j]) % m
    return ((pts[0] + sum(np.roll(pts[1], k, 0) for k in (8, 14, 10, 16))) % m).ravel(), own


def weights(rid, coin, d, count, m): return stream(H("coin", rid, 1, coin), (d, m), (9 if m == Q else 20, count), m)
def link(s, dealers, numbers):
    """The first coin, and the notes with the inputs of their quotients. numbers: those of this dealer, by modulus."""
    coin = (yield from s.send([place("coin", "open", s.narrow(), Q, 11, lambda: s.drawn(("src", s.rid, "coin"), 11, Q))]))["coin"]
    gap = {m: weights(s.rid, coin, s.j, len(V), m) @ V - s.known(("src", s.rid, "nu", s.j, m), 9 if m == Q else 20, m) for m, V in numbers.items()}      # Z less nu
    both = lambda d, m: [place(("note", d, m), "note", [d], m, len(gap[m]), lambda: gap[m] % m), place(("quotient", d, m), "input", [d], 1 << (43 if m == Q else 31), len(gap[m]), lambda: gap[m] // m + 1)]
    return coin, (yield from s.send([x for d in dealers for m in numbers for x in both(d, m)]))


def circulant(s, c):
    A, every = expand_a(s.read().share.rho), range(9)
    (xi, a), (line, b), (_, u), (_, v) = pool(s, "nonce", lines_q(1280 * c), Q), pool(s, "rounding", 1536 * c, Q), pool(s, "digit", lines_p(116 * c), P), pool(s, "slot", 58 * c, P)
    early = {Q: np.r_[a.ravel(), b[1]], P: np.r_[u.ravel(), v.ravel()]}
    yield from s.send([place(("early", d, m), "input", [d], 1 << m.bit_length(), len(early[m]), lambda m=m: early[m]) for d in every for m in early])
    h = (yield from s.send([place("tops", "ideal", form=lambda: (xi, 8191))]))["tops"]
    y = filled(xi + 8191 - (h << 20) - GAMMA1 + 1, h, c); D = (((Q - 1) // 2 - 16 * apply(A, y)).ravel() - line[:1536 * c]) % Q
    e = yield from s.send([place(("D", k), "open", every if s.form.wide else panel(k, 9, 4), Q, hi - lo, lambda lo=lo, hi=hi: D[lo:hi]) for k, (lo, hi) in enumerate(cuts(1536 * c, 9))])
    told = np.concatenate([e["D", k] for k in every] + [np.zeros(len(line) - 1536 * c, np.int64)]); late = (b[0] + told.reshape(9, -1)[s.j]) % Q
    yield from s.send([place(("late", d), "input", [d], 1 << 23, len(late), lambda: late) for d in every])
    numbers = {Q: np.r_[early[Q], late], P: early[P]}
    yield from link(s, every, numbers)
    s.held |= dict(y=y, numbers=numbers, late=late)


def ties(s, body):
    """A program of the engine alone: dealer d enters numbers that it knows, each in a tie of its own. Its notes are true on the numbers that it entered."""
    d, count = body; label, family = ("src", s.rid, "number"), [U for U in sets(s.n, s.f) if d not in U]
    side = s.known(label, count, Q) if s.j == d else np.zeros(count, np.int64); own = (side + s.shift) % Q
    yield from s.send([place("early", "input", [d], 1 << 23, count, lambda: own)])
    coin, e = yield from link(s, [d], {Q: own})
    gap = (s.drawn(("src", s.rid, "nu", d, Q), 9, Q, family) + e["note", d, Q] - weights(s.rid, coin, d, count, Q) @ s.drawn(label, count, Q, family)) % Q
    passed = (yield from s.send([place("ties", "ideal", form=lambda: (gap, s.g))]))["ties"]
    s.held |= dict(numbers={Q: own}, false=int((own != side).sum()), passed=passed)


def fmul(a, b):
    """The product in F_q[X]/(X^11 - 2), on the last axis."""
    out = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (22,), np.int64)
    for i in range(11): out[..., i:i + 11] = (out[..., i:i + 11] + a[..., i:i + 1] * b) % Q
    return (out[..., :11] + 2 * out[..., 11:]) % Q
def factors(digests, count, blocks=(8, 8, 4)):
    """The public factor of each left factor and of x0 in the wire that Open shows: weights from the first digest, and one coin from each later one."""
    one, at, size = np.eye(1, 11, dtype=np.int64)[0], np.arange(count + 1), int(np.prod(blocks))
    out = np.r_[fmul(stream(digests[0], "alpha", (16, 11), Q)[at[:-1] // 16], stream(digests[0], "beta", (16, 11), Q)[at[:-1] % 16]), one[None]]
    for g, b in zip(digests[1:], blocks):
        z, basis = stream(g, "zeta", 11, Q), np.tile(one, (b, 1))
        for i, k in itertools.permutations(range(b), 2): basis[i] = fmul(basis[i], (z - k * one) % Q) * pow(i - k, -1, Q) % Q
        size //= b; out, at = fmul(out, basis[at // size]), at % size
    return out
def products(s, count):
    """A program of the engine alone: kept products of drawn residues, and their check up to Open."""
    a, b, mu = s.drawn(("src", s.rid, "a"), count, Q), s.drawn(("src", s.rid, "b"), count, Q), s.drawn(s.mask("product"), count, Q)
    yield from s.send([place("product", "kept", range(s.n), Q, count, lambda: (a * b - mu) % Q)]); digests = [s.g]
    for i in range(3): yield from s.send([s.bytes(("level", i))]); digests.append(s.g)
    k = factors(digests, count); X = ((k[:-1] * a[:, None] % Q).sum(0) + fmul(k[-1], s.drawn(("last", s.rid), 11, Q))) % Q
    yield from s.send([place("open", "open", s.narrow(), Q, 11, lambda: X)])
    s.held |= dict(left=a)


def fetch(s, request):
    """Rounds 1 and 2 of a run: Top, and Fetch on the low part. The points of b come from the ideal part of the batch."""
    a = request["attempt"]
    w1 = (yield from s.send([place("top", "ideal", form=lambda: (s.held["y"][a], s.read().share.rho))]))["top"]
    e = zmul(challenge(request["mu"], w1)[1], s.read().share.p2).reshape(24, 64) % P; mask = s.drawn(("runmask", s.held["rid"], a), (26, 24), P)
    yield from s.send([place("fetch", "kept", range(s.n), P, (26, 24), lambda: (s.held["b"][a] @ e.T - mask) % P)])


def circuit(name, box):
    """The true reply of an ideal place, from the points of all holders."""
    part = lambda i, m: value({j: x[i] for j, x in box.items()}, m)
    if name == "tops": return (part(0, Q) + box[0][1] >> 20) % 8
    if name == "top": return high(apply(expand_a(box[0][1]), part(0, Q)))
    if name == "ties": return int(not part(0, Q).any() and len({x[1] for x in box.values()}) == 1)
    if name == "fold":
        h = (part(1, P) + centre(part(0, Q)) + 4) % P + 3; out = h >> 6 << 6; out[kept(h)] = h[kept(h)]
        return out
    return xor(*{U: x for pieces in box.values() for U, x in pieces.items()}.values())


# The coordinator.
class Talk:
    """One view. live holds the processes on it. With a record, the other holders speak from it, and replies are the recorded ones unless lie changes them."""

    def __init__(t, live, request, program=None, rec=None):
        t.live, t.request, t.program, t.rec, t.r, t.log = live, request, program, rec, 0, []
        one = next(iter(live.values())); t.form, t.n = one.form, one.n
        if program:
            t.g = H("name", request, n=64); t.macs = (rec.macs if rec else {}) | {j: p.join(request, program) for j, p in live.items()}
            t.sent = {j: p.joined(xor(*[m[j] for l, m in t.macs.items() if l != j])) for j, p in live.items()}
        else: t.g, t.sent = H("run", request, n=64), {j: p.start(request) for j, p in live.items()}

    def old(t): return t.rec.log[t.r] if t.rec and t.r < len(t.rec.log) else Box(sent={}, bodies={}, e=None)
    def toward(t, j): return [m.tags[j] for l, m in sorted((t.old().sent | t.sent).items()) if j in m.tags]

    def bodies(t):
        """Each message with its seal taken off, as far as the tags at hand serve. A recorded message was opened on its own view."""
        out = dict(t.old().bodies)
        for j, m in t.sent.items():
            out[j] = m.body
            if isinstance(m.body, bytes):
                flat, out[j] = np.frombuffer(seal(m.body, t.r + 1, j, t.g, t.toward(j)), "<i8"), {}
                for x in m.plan:
                    if j in x.senders: size = int(np.prod(x.shape)); out[j][x.name], flat = flat[:size].reshape(x.shape) % x.m, flat[size:]
        return out

    def sums(t):
        body, plan = t.bodies(), next(iter(t.sent.values())).plan
        return {x.name: sum((body[j][x.name] for j in x.senders if j in body), np.zeros(x.shape, np.int64)) % x.m for x in plan if x.kind != "ideal"}

    def step(t, lie=None):
        plan = next(iter(t.sent.values())).plan
        if t.old().e: e = dict(t.old().e)
        else: e = t.sums() | {x.name: circuit(x.name, {j: p.box for j, p in t.live.items()}) for x in plan if x.kind == "ideal" and not t.rec}
        if lie: e |= lie(e)
        t.log.append(Box(sent=t.sent, bodies=t.bodies(), e=e, g=t.g)); K = {j: xor(*t.toward(j)) for j in t.live}
        t.r, t.g = t.r + 1, chain(t.r + 1, t.g, e)
        t.sent = {j: m for j, p in t.live.items() for m in [p.step(dict(e=e, K=K[j]))] if m}
        return t

    def until(t, name=None, lie=None):
        """Steps until the messages for this place are out, or to the end."""
        while t.sent and not any(x.name == name for x in next(iter(t.sent.values())).plan): t.step(lie)
        return t
