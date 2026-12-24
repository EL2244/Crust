"""The parties of the toy in majority-outside.py, on outside helpers, in part by sections 4 and 6 of
specs/moulin-helped.md. A step takes messages, makes its tests and gives a message, or None if it refuses.

As specified: both moduli, polynomials of 256 coefficients, challenges of 49 signs, the widths of key and nonce, noise,
window and cells, the exchange of cross keys, the deal of the mask M from run keys, commit point and End, order,
loading, tag test, hand-off, ready tags and the four rounds with their pads.
Smaller: each part of key and nonce has one polynomial, tags lie in the field of degree 4, a phase takes one attempt,
and the challenge is a hash of message and high bits, with no offset or filter. Nothing forms hints or a signature.
An order holds no form, kind or hash of the key, so a rule on rho stands for that hash too.
Ideal: KEM, pairwise keys, key generation, the masks of a dealing, and all values of a batch but M, where a nonce is
rounded with no dither. A dealing has only the sum of its step 4. The hash th0 follows from the run identifier, so it stands
before the commit point. There is no sealed layer, expiry, resharing or identification, and a signer erases nothing.
"""
import functools
import random

from _majority_shamir import P, add, at_vec, digest, ext_inner, ext_mul, ext_times, fits, mask, q, scale, stream, sub, total, weight

N, TAU, G = 256, 49, (5, 20)
VARIANCE, OMEGA = 472433829120, 3 * 2**42
WINDOW, CELL, CELLS = (1341888974713, 10705314658420), 2**37, 120
xor = lambda *keys: functools.reduce(lambda a, b: bytes(x ^ y for x, y in zip(a, b)), keys)
conj = lambda a, m: [a[0]] + [-x % m for x in a[:0:-1]]
centre = lambda v, m: [(x + m // 2) % m - m // 2 for x in v]
rising = lambda v: len(v) > 0 and all(a < b for a, b in zip(v, v[1:]))


def mul(a, b, m):
    """The product modulo X^256 + 1, through one product of long integers."""
    pack = lambda v: int.from_bytes(b"".join((x % m).to_bytes(13, "little") for x in v), "little")
    c = (pack(a) * pack(b)).to_bytes(26 * N, "little")
    c = [int.from_bytes(c[13 * k:13 * k + 13], "little") for k in range(2 * N)]
    return [(c[k] - c[k + N]) % m for k in range(N)]


def weighted(x, s):
    """The sum of g x_i s_i* over both parts."""
    return total((scale(g, mul(x[N * i:N * i + N], conj(s[N * i:N * i + N], P), P), P) for i, g in enumerate(G)), P)


def challenge(rho, t, message, W):
    r, c = random.Random(digest(rho, t, message, [(x + q // 32) // (q // 16) % 16 for x in W])), [0] * N
    for k in r.sample(range(N), TAU):
        c[k] = r.choice((-1, 1))
    return c


def factors(c):
    """The public factors of v on u and on the autocorrelation."""
    cc = mul(c, conj(c, P), P)
    return [-12 * x for x in c], [-12 * cc[0]] + [-24 * x for x in cc[1:N // 2]]


def admitted(v):
    return [j for j in range(CELLS) if WINDOW[0] <= (v - min(CELL * (j + 1), P) + 1) % P <= (v - CELL * j) % P < WINDOW[1]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % P


class Refused(Exception):
    pass


def step(f):
    def run(s, *a, **k):
        try:
            return f(s, *a, **k)
        except Refused as e:
            s.w.refused.add(e.args[0])
    return run


class World:
    """The rules that are dropped, the ideal parts, and the true values, which judges alone read."""

    def __init__(w, seed, drop=()):
        w.rng, w.drop, w.refused, w.kem, w.truth = random.Random(seed), set(drop), set(), {}, {}
        w.at = 4 * w.keeps("the block x_0")  # where s starts in the stored vector
        w.blocks = w.at + 2 * N + N // 2
        w.size = 2 * w.blocks + 4

    def keeps(w, rule): return rule not in w.drop
    def rand(w, n, m): return [w.rng.randrange(m) for _ in range(n)]
    def pairs(w, n): return {(i, j): w.rng.randbytes(32) for i in range(1, n + 1) for j in range(i + 1, n + 1)}

    def share(w, x, degree, points, m):
        c = [x] + [w.rand(len(x), m) for _ in range(degree)]
        return {i: total((scale(i**e, a, m) for e, a in enumerate(c)), m) for i in points}

    def encaps(w, ek):
        ct, secret = w.rng.randbytes(32), w.rng.randbytes(32)
        w.kem[ek, ct] = secret
        return ct, secret

    def decaps(w, dk, ct): return w.kem.get((digest("ek", dk), ct)) or digest("reject", dk, ct)
    def number(w, j): return 128 + j if w.keeps("numbers") else j
    def matrix(w, rho): return stream(rho, "A", N, q)

    def context(w, order, nonce):
        return digest(sorted((k, v) for k, v in order.items() if k != "rho" or w.keeps("rho in the context")), nonce)

    def stream_key(w, key, th0):
        return key if w.keeps("cross keys never open") else digest(key, "run", th0)

    def sigma(w, ends, use, n, m):
        """The sum of cross streams. An end is the key of the stream, the context, the helper and the holder."""
        return total([[0] * n] + [stream(key, ("cross", ctx, a, w.number(j), use, m), n, m) for key, ctx, a, j in ends], m)

    def ready(w, end): return digest(end[0], "cross", end[1], end[2], w.number(end[3]), "ready")


def lengths(K, T):
    return 4 + 5 * N // 2 + K * (7 * N + 489), N + K * (2 * N + 16 + 16 * T)


def cut(p, r, K, T):
    """The entries of a point of the hand-off, or of an additive share of it."""
    p, r = iter(p), iter(r)
    take = lambda it, names: {k: [next(it) for _ in range(n)] for k, n in names}
    out = take(p, (("Delta", 4), ("Gamma", N // 2), ("DGamma", 2 * N))) | take(r, (("Dw", N),))
    each = lambda: (take(p, (("u", N), ("er", 1), ("phi", 4), ("a", N), ("Du", 4 * N), ("Der", 4), ("Dcell", 4 * CELLS), ("aphi", N)))
                    | take(r, (("W", N), ("y", N), ("phiw", 8), ("aj", 8 * T), ("DwW", 8), ("ajphi", 8 * T))))
    return [out | each() for _ in range(K)]


def round_2(x, c, W):
    on_u, on_gamma = factors(c)
    return [(dot(on_u, x["u"]) + dot(on_gamma, x["Gamma"]) + x["er"][0]) % P], sub(sub(x["DwW"], ext_inner(x["Dw"], W, q), q), x["phiw"], q)


def round_3(w, x, c, v, ow):
    on_u, on_gamma = factors(c)
    on_v = [(dot(on_u, x["Du"][k::4]) + dot(on_gamma, x["DGamma"][k::4]) + x["Der"][k] - v * x["Delta"][k]) % P for k in range(4)]
    on_b = sub(total([[0] * 4] + [x["Dcell"][4 * j:4 * j + 4] for j in admitted(v)], P), x["Delta"], P)
    delta = add(on_v, ext_mul([0, 1, 0, 0], on_b, P) if w.keeps("the factor Z") else on_b, P)
    return sub(delta, x["phi"], P), add(x["ajphi"], ext_times(x["aj"], ow, q), q)


def cover(x, o): return add(x["aphi"], ext_times(x["a"], o, P), P)


def dealt(i, S, h, keys, count):
    """Points that fix the polynomials of dealer i, from its run keys with the h + 1 parties that follow it in D."""
    D = S[:2 * h + 1]
    return {j: stream(keys[j], ("point", i, j), count, P) for j in [D[(S.index(i) + 1 + k) % len(D)] for k in range(h + 1)]}


def mask_point(me, S, h, keys, sent, size):
    """The point of M at helper me, from its run keys and the padded values that were sent to it."""
    width, D = len(S) - h, S[:2 * h + 1]
    count, got = -(-size // width), {}
    for i in S:
        fixed = [D[(S.index(i) + 1 + k) % len(D)] for k in range(h + 1)]
        got[i] = (at_vec(dealt(i, S, h, keys, count), i, P) if i == me else stream(keys[i], ("point", i, me), count, P) if me in fixed
                  else sub(sent[i, me], stream(keys[i], ("deal", i, me), count, P), P))
    return [sum(i**(k % width) * got[i][k // width] for i in S) % P for k in range(size)]


class Party:
    def __init__(s, w, corrupt):
        s.w, s.corrupt, s.cross, s.live = w, corrupt, {}, None

    def need(s, holds, rule):
        """A test, which goes when its rule is dropped. A corrupt party makes none."""
        if not holds and not s.corrupt and s.w.keeps(rule):
            raise Refused(rule)

    def start(s, dk, ends, other, about, place):
        s.need(not set(about[0][2]) & set(about[1][2]), "keys apart")
        ct, secret = s.w.encaps(other)
        s.live = dict(dk=dk, ends=ends, about=about, place=place, sent=ct, secret=secret)
        return ct

    @step
    def cross_tag(s, got):
        x = s.live
        (i, j), sent = x["ends"], x["sent"]
        x["key"] = xor(digest(x["secret"], i, j, x["about"][:2], sent, got), digest(s.w.decaps(x["dk"], got), j, i, x["about"][:2], got, sent))
        x["name"] = digest(sorted((sent, got)))
        return digest(x["key"], "tag", i, j, x["about"])

    @step
    def cross_store(s, tag):
        x, s.live = s.live, None
        s.need(tag == digest(x["key"], "tag", *x["ends"][::-1], x["about"]), "the tag of an exchange")
        s.cross[x["place"]] = x["key"], x["name"], x["about"][3:]
        return True


class Holder(Party):
    def __init__(s, w, j, corrupt):
        super().__init__(w, corrupt)
        s.j, s.dk, s.helpers, s.messages, s.records, s.stuck = j, w.rng.randbytes(32), [], set(), {}, w.rng.randbytes(64)

    def store(s, on, share, share_q, pads): s.on, s.share, s.share_q, s.pads = on, share, share_q, pads

    @step
    def cross_start(s, helpers, a):
        s.need(helpers in s.helpers, "approved helpers")
        return s.start(s.dk, (s.w.number(s.j), a), helpers[2][a - 1], (s.on[0], helpers) + s.on[1:], (helpers, a))

    @step
    def load(s, order):
        """Step 1 of loading and hand-off."""
        w, W, D, helpers = s.w, order["W"], order["D"], order["helpers"]
        s.need(tuple(order[k] for k in ("holders", "name", "rho", "t")) == s.on and rising(W) and len(W) == s.on[0][1] and s.j in W, "the own sharing")
        s.need(1 <= order["K"] <= 32 and helpers in s.helpers and all((helpers, a) in s.cross for a in D), "approved helpers")
        s.need(rising(D) and len(D) == 2 * helpers[1] + 1, "2h + 1 helpers")
        nonce = w.rng.randbytes(64) if s.corrupt or w.keeps("a new nonce") else s.stuck
        ends = [(w.stream_key(s.cross[helpers, a][0], order["th0"]), w.context(order, nonce), a, s.j) for a in D]
        s.records[nonce] = dict(order=order, ends=ends, unspent=set(range(order["K"])), parts=None)
        return dict(nonce=nonce, names=[s.cross[helpers, a][1] for a in D], load=sub(scale(weight(W, s.j, 0, P), s.share, P), w.sigma(ends, "load", w.size, P), P))

    def padded(s, label, x, m):
        return add(x, mask(s.j, s.phase["W"], s.pads, (s.phase["ctx"], label, m), len(x), m), m)

    @step
    def round_1(s, nonces, i, message, ready):
        r = next((s.records[n] for n in nonces if n in s.records), None)
        s.need(r and nonces[r["order"]["W"].index(s.j)] in s.records and i in r["unspent"] and message in s.messages, "Fresh")
        s.need(ready == xor(*map(s.w.ready, r["ends"])), "ready tags")
        r["unspent"].discard(i)
        order, (p, n) = r["order"], lengths(r["order"]["K"], len(r["order"]["W"]))
        r["parts"] = r["parts"] or cut(s.w.sigma(r["ends"], "hand", p, P), s.w.sigma(r["ends"], "hand", n, q), order["K"], len(order["W"]))
        s.phase = dict(x=r["parts"][i], W=order["W"], message=message, ctx=digest(sorted(order.items()), nonces, i, message), turn=2)
        return s.padded("W", s.phase["x"]["W"], q)

    def turn(s, k):
        s.need(s.phase["turn"] == k, "each round once")
        s.phase["turn"] = k + 1
        return s.phase

    @step
    def round_2(s, W):
        f = s.turn(2)
        f["c"] = challenge(*s.on[2:], f["message"], W)
        f["ctx"] = digest(f["ctx"], f["c"], W)
        v, ow = round_2(f["x"], f["c"], W)
        return s.padded("v", v, P), s.padded("ow", ow, q)

    @step
    def round_3(s, v, ow):
        f = s.turn(3)
        f["ctx"], at = digest(f["ctx"], v, ow), 8 * f["W"].index(s.j)
        o, verdicts = round_3(s.w, f["x"], f["c"], v, ow)
        verdicts = s.padded("verdicts", verdicts, q)
        f["kept"], verdicts[at:at + 8] = verdicts[at:at + 8], [0] * 8
        return s.padded("o", o, P), verdicts

    @step
    def round_4(s, o, verdicts):
        f, at = s.turn(4), 8 * s.phase["W"].index(s.j)
        f["ctx"] = digest(f["ctx"], o, verdicts)
        if any(add(verdicts[at:at + 8], f["kept"], q)) and not s.corrupt and s.w.keeps("Verdict"):
            s.w.refused.add("Verdict")
            return [0] * N
        z = add(f["x"]["y"], mul(f["c"], scale(weight(f["W"], s.j, 0, q), s.share_q, q), q), q)
        return s.padded("z", add(z, cover(f["x"], o), P), P)


class Helper(Party):
    """One machine, with a key, an index and pairwise keys for each committee of helpers that lists it."""

    def __init__(s, w, corrupt):
        super().__init__(w, corrupt)
        s.roles, s.batches = {}, {}

    @step
    def cross_start(s, helpers, on, j):
        a, dk, _ = s.roles[helpers]
        return s.start(dk, (a, s.w.number(j)), on[0][2][j - 1], (on[0], helpers) + on[1:], (on[0], helpers, j))

    def deal(s, helpers, S, rid):
        a, _, pairs = s.roles[helpers]
        keys, h = run_keys(pairs, a, S, rid), helpers[1]
        count = -(-s.w.size // (len(S) - h))
        s.batches[rid] = dict(helpers=helpers, a=a, S=S, D=S[:2 * h + 1], keys=keys, passed=False, runs={})
        fixed = dealt(a, S, h, keys, count)
        return {(a, j): add(at_vec(fixed, j, P), stream(keys[j], ("deal", a, j), count, P), P) for j in S[:2 * h + 1] if j != a and j not in fixed}

    def take(s, rid, th0, sent):
        b = s.batches[th0] = s.batches.pop(rid)
        b["M"] = mask_point(b["a"], b["S"], b["helpers"][1], b["keys"], sent, s.w.size) if b["a"] in b["D"] else None

    def tag(s, b, i, j, *what):
        return digest(s.roles[b["helpers"]][2][min(i, j), max(i, j)], i, j, what)

    def pad(s, b, label, x, m):
        return add(x, mask(b["a"], b["D"], s.roles[b["helpers"]][2], (label, m), len(x), m), m)

    @step
    def commit(s, th0):
        b = s.batches.get(th0)
        s.need(b and b["keys"], "early secrets")
        b["keys"] = None
        return {j: s.tag(b, b["a"], j, "committed", th0) for j in b["S"] if j != b["a"]}

    @step
    def passes(s, th0, tags):
        b = s.batches.get(th0)
        s.need(b and not b["keys"] and all(tags.get(i) == s.tag(b, i, b["a"], "committed", th0) for i in b["S"] if i != b["a"]), "Auth")
        b["passed"] = True

    @step
    def end(s, th0):
        """The message End: a helper that holds early secrets sends them and drops the batch."""
        b = s.batches.get(th0)
        s.need(b and b["keys"], "early secrets")
        del s.batches[th0]
        streams = {} if s.w.keeps("cross keys never open") else {k[2]: s.w.stream_key(v[0], th0) for k, v in s.cross.items() if k[1] == b["helpers"]}
        return dict(keys=b["keys"], streams=streams)

    @step
    def bind(s, order, nonces, names, wpub, A=None):
        """Step 2 of loading and hand-off."""
        w, b, W, helpers = s.w, s.batches.get(order["th0"]), order["W"], order["helpers"]
        s.need(b, "a live batch")
        s.need(not b["keys"], "the own echo committed")
        s.need(b["passed"], "the pass")
        s.need(helpers == b["helpers"], "the committee of the order")
        live = [x for x in b["attempts"] if not x["void"] or not w.keeps("no void attempt")]
        s.need(order["D"] == b["D"] and 1 <= order["K"] == len(live) == len(wpub) and rising(W) and len(W) == order["holders"][1] <= b["most"], "lists and counts of the batch")
        held = [s.cross.get((order["holders"], helpers, j)) for j in W]
        a = s.roles[helpers][0]
        s.need(all(x and x[1] == names.get((a, j)) and x[2][1] == order["t"] for x, j in zip(held, W)), "named cross keys")
        s.need(all(x[2][0] == order["rho"] for x in held), "rho beside the cross keys")
        s.need(not b["runs"], "one request")
        th, v = digest(order["th0"], sorted(order.items()), nonces, sorted(names.items()), wpub), b["values"]
        ends = [(w.stream_key(x[0], order["th0"]), w.context(order, n), a, j) for x, n, j in zip(held, nonces, W)]
        A = w.matrix(order["rho"]) if A is None or w.keeps("A comes from rho") else A
        b["runs"][th] = dict(th=th, ends=ends, live=live, wpub=wpub, A=A, key=(order["rho"], order["t"]), turn=0)
        L = weight(b["D"], b["a"], 0, P)
        first = [x for k in "12" for x in sub(ext_mul(v["a" + k], v["b" + k], P), v["m" + k], P)]
        return dict(run=th, load=sub(w.sigma(ends, "load", w.size, P), scale(L, b["M"], P), P), first=s.pad(b, th, scale(L, first, P), P))

    @step
    def test(s, th0, *reply):
        """A refusal drops the batch."""
        try:
            return s.listed(th0, *reply)
        except Refused:
            s.batches.pop(th0, None)
            raise

    def listed(s, th0, run, reply, tags):
        """Steps 2 to 5 of the tag test, and the hand-off on the last list."""
        w, b = s.w, s.batches.get(th0)
        s.need(b, "one hand-off")
        r, v, n = b["runs"][run], b["values"], w.blocks
        if r["turn"]:
            s.need(reply[b["a"]] == r["own"] and all(tags[i] == s.tag(b, i, b["a"], r["turn"], r["th"], reply[i]) for i in b["D"] if i != b["a"]), "Auth")
            s.need(all(fits({i: x[k] for i, x in reply.items()}, b["helpers"][1], P) for k in range(len(r["own"]))), "Fit")
            got = at_vec(reply, 0, P)
        if r["turn"] == 4:
            s.need(not any(got), "Tags")
            return s.hand(th0, b, r)
        r["th"] = digest(r["th"], reply)
        if r["turn"] == 0:
            r["D"], r["K"] = reply[0], add(b["M"], reply[0], P)
            r["c1"], r["c2"], own = add(v["m1"], reply[1][:4], P), add(v["m2"], reply[1][4:], P), v["coin"]
        elif r["turn"] == 1:
            r["powers"] = list(got)
            while len(r["powers"]) < n:
                r["powers"] += ext_mul(r["powers"][-4:], got, P)
            own = sub(r["K"][n:n + 4], v["a1"], P) + sub(ext_inner(r["powers"], r["K"][:n], P), v["b1"], P)
        elif r["turn"] == 2:
            delta = total([ext_mul(got[:4], add(got[4:], v["b1"], P), P), ext_mul(got[4:], v["a1"], P), r["c1"]], P)
            own = sub(sub(delta, ext_inner(r["powers"], r["K"][n + 4:], P), P), v["b2"], P)
        else:
            own = add(ext_mul(got, v["a2"], P), r["c2"], P)
        r["turn"], r["own"] = r["turn"] + 1, own
        return dict(entry=own, tags={j: s.tag(b, b["a"], j, r["turn"], r["th"], own) for j in b["D"] if j != b["a"]})

    def hand(s, th0, b, r):
        """Step 4 of loading and hand-off."""
        w, v, T = s.w, b["values"], len(r["ends"])
        times = lambda x: [c for k in x for c in scale(k, v["Delta"], P)]
        s_open, gamma = r["D"][w.at:w.at + 2 * N], r["K"][w.at + 2 * N:w.blocks]
        p, n = v["Delta"] + gamma + times(gamma), list(v["Dw"])
        for x, wpub in zip(r["live"], r["wpub"]):
            u, W = add(x["u"], weighted(x["x"], s_open), P), total([mul(r["A"], x["yhat"][:N], q), x["yhat"][N:], wpub], q)
            p += u + x["er"] + x["phi"] + x["a"] + times(u) + times(x["er"]) + times(x["cells"]) + ext_times(x["a"], x["phi"], P)
            n += W + x["yhat"][:N] + x["phiw"] + x["aj"][:8 * T] + ext_inner(v["Dw"], W, q) + ext_times(x["aj"][:8 * T], x["phiw"], q)
        label = digest(r["th"], s_open, r["wpub"], r["key"])
        sent = [s.pad(b, label, sub(scale(weight(b["D"], b["a"], 0, m), x, m), w.sigma(r["ends"], "hand", len(x), m), m), m) for x, m in ((p, P), (n, q))]
        if not s.corrupt and w.keeps("one hand-off"):
            del s.batches[th0]
        return dict(p=sent[0], q=sent[1], ready=[w.ready(end) for end in r["ends"]])


def run_keys(pairs, a, S, rid):
    return {i: digest(pairs[min(a, i), max(a, i)], "run", rid) for i in S if i != a}


class Scene(World):
    """Three helpers at h = 1 and a key at 3 of 4 holders, with the honest steps of a coordinator. A play changes their inputs."""

    def __init__(w, seed, drop=(), holders=(2, 3), helpers=(3,), fault=(), one_machine=False):
        super().__init__(seed, drop)
        w.machines, first = {}, [Holder(w, j, j in holders) for j in (1, 2, 3, 4)]
        shared = first[0].dk if one_machine and not w.keeps("keys apart") else None
        w.H = w.committee([Helper(w, a in helpers) for a in (1, 2, 3)], shared)
        w.on, w.holders = w.key(first, fault), first
        w.cross(first, w.H, [(1, 1)] if one_machine else [])

    def committee(w, machines, first=None):
        dks = [first or w.rng.randbytes(32)] + [w.rng.randbytes(32) for _ in machines[1:]]
        helpers, pairs = ("helpers", 1, tuple(digest("ek", dk) for dk in dks)), w.pairs(len(machines))
        for a, x in enumerate(machines, 1):
            x.roles[helpers] = a, dks[a - 1], {k: v for k, v in pairs.items() if a in k}
        w.machines[helpers] = machines
        return helpers

    def dealing(w, x, m, n, fault):
        """The sum of step 4 of a dealing from helpers 1 to 3. Under a fault helpers 1 and 2 take the weights for the points
        1, 2 and 4, and helper 3 takes the weight that removes its own point from their sum."""
        D = [1, 2, 3]
        old, parts = w.share(x, 1, D, m), {a: w.rand(len(x), m) for a in D}
        L = {a: weight([1, 2, 4] if m in fault else D, a, 0, m) for a in (1, 2)}
        L[3] = -sum(L[a] * weight([0, 3], 3, a, m) for a in L)
        d = total((sub(scale(L[a], old[a], m), parts[a], m) for a in D), m)
        return {j: add(g, d, m) for j, g in w.share(total(parts.values(), m), 2, range(1, n + 1), m).items()}

    def key(w, holders, fault=()):
        s, rho, chi = [w.rng.randint(-4, 4) for _ in range(2 * N)], w.rng.randbytes(32), w.rand(4, P)
        gamma = weighted([g * x for i, g in enumerate(G) for x in s[N * i:N * i + N]], s)[:N // 2]
        blocks = w.rand(w.at, P) + [x % P for x in s] + gamma
        K, t = blocks + chi + ext_times(blocks, chi, P), add(mul(w.matrix(rho), s[:N], q), s[N:], q)
        on = (("holders", 3, tuple(digest("ek", x.dk) for x in holders)), w.rng.randbytes(32), rho, t)
        shares, pads = [w.dealing(x, m, len(holders), fault) for x, m in ((K, P), (s[:N], q))], w.pairs(len(holders))
        for x in holders:
            x.store(on, shares[0][x.j], shares[1][x.j], {k: v for k, v in pads.items() if x.j in k})
        w.truth[on[1]] = dict(K=K, s=s, gamma=gamma)
        return on

    def cross(w, holders, helpers, skip=(), approve=True):
        for x in holders:
            x.helpers += [helpers] * approve
            for a, y in enumerate(w.machines[helpers], 1):
                if (a, x.j) not in skip and (ct := x.cross_start(helpers, a)):
                    tags = x.cross_tag(y.cross_start(helpers, x.on, x.j)), y.cross_tag(ct)
                    x.cross_store(tags[1]), y.cross_store(tags[0])

    def batch(w, attempts, helpers=None, size=3, void=(), commit=True):
        """A batch up to the commit point. The result is what the coordinator holds."""
        helpers, S, sent = helpers or w.H, list(range(1, size + 1)), {}
        rid, D, on = digest(helpers, S, w.rng.randbytes(32)), S[:3], w.machines[helpers]
        for i in S:
            sent |= on[i - 1].deal(helpers, S, rid)
        th0 = digest(rid, "committed")
        for i in S:
            on[i - 1].take(rid, th0, sent)
        M = at_vec({a: on[a - 1].batches[th0]["M"] for a in D[:2]}, 0, P)[w.at:w.at + 2 * N]
        spread = lambda values: [{k: v[a] for k, v in values.items()} for a in D]
        common = {k: w.share(w.rand(4, P), 1, D, P) for k in ("Delta", "a1", "b1", "m1", "a2", "b2", "m2", "coin")} | {"Dw": w.share(w.rand(N, q), 1, D, q)}
        kept, ypub, w.truth[th0] = [], [], []
        for i in range(attempts):
            x, r, E = [round(w.rng.gauss(0, VARIANCE**.5)) for _ in range(2 * N)], w.rng.randrange(P), OMEGA
            while E >= OMEGA:
                E = int(w.rng.expovariate(1) * 6 * VARIANCE)
            y, yhat = [round(v / (2 * G[k // N])) for k, v in enumerate(x)], w.rand(2 * N, q)
            own = dict(x=(x, P), u=(weighted(x, M), P), er=([E + r], P), cells=([int(r // CELL == j) for j in range(CELLS)], P), yhat=(yhat, q))
            own = {k: {a: [0] * len(v) for a in D} if i in void else w.share(v, 1, D, m) for k, (v, m) in own.items()}
            mac = {k: w.share(w.rand(n, m), 1, D, m) for k, n, m in (("phi", 4, P), ("a", N, P), ("phiw", 8, q), ("aj", 24, q))}
            kept.append([z | {"void": i in void} for z in spread(own | mac)])
            ypub.append([0] * 2 * N if i in void else sub(y, yhat, q))
            w.truth[th0].append(dict(x=x, y=y, er=E + r, cell=r // CELL))
        for a, v in zip(D, spread(common)):
            on[a - 1].batches[th0] |= dict(values=v, attempts=[z[a - 1] for z in kept], most=3)
        b = dict(helpers=helpers, S=S, D=D, rid=rid, th0=th0, sent=sent, ypub=ypub)
        return w.commit(b) if commit else b

    def commit(w, b):
        tags = {i: w.machines[b["helpers"]][i - 1].commit(b["th0"]) or {} for i in b["S"]}
        for j in b["S"]:
            w.machines[b["helpers"]][j - 1].passes(b["th0"], {i: x.get(j) for i, x in tags.items()})
        return b

    def order(w, b, on=None, **other):
        on = on or w.on
        return dict(holders=on[0], name=on[1], rho=on[2], t=on[3], helpers=b["helpers"], W=[1, 2, 3], D=b["D"], K=len(b["ypub"]), th0=b["th0"]) | other

    def loads(w, order, holders=None):
        out = [(holders or w.holders)[j - 1].load(order) for j in order["W"]]
        return None if None in out else out

    def bind(w, b, order, loads, told=None, A=None, shift=None, names=None):
        """Step 2 of loading at all helpers of D, which get the order told."""
        if not loads:
            return None
        told, nonces, ypub = told or order, [x["nonce"] for x in loads], b["ypub"][:order["K"]]
        wpub = [add(mul(A or w.matrix(told["rho"]), y[:N], q), y[N:], q) for y in ypub]
        names = {(a, j): name for j, x in zip(order["W"], loads) for a, name in zip(order["D"], x["names"])} | (names or {})
        sent = {a: w.machines[b["helpers"]][a - 1].bind(told, nonces, names, wpub, A) for a in b["D"]}
        if None in sent.values():
            return None
        D = total([x["load"] for x in [*loads, *sent.values()]] + [shift or [0] * w.size], P)
        return dict(b=b, order=order, told=told, nonces=nonces, ypub=ypub, sent=sent, D=D)

    def hand(w, run, turns=range(5)):
        """Steps 3 to 5."""
        if not run:
            return None
        b = run["b"]
        on = {a: w.machines[b["helpers"]][a - 1] for a in b["D"]}
        for turn in turns:
            got = run.get("got")
            reply = {i: x["entry"] for i, x in got.items()} if turn else (run["D"], total((x["first"] for x in run["sent"].values()), P))
            new = {a: on[a].test(b["th0"], run["sent"][a]["run"], reply, turn and {i: x["tags"].get(a) for i, x in got.items()}) for a in on}
            if None in new.values():
                return None
            run["got" if turn < 4 else "handed"] = new
        if "handed" in run:
            new, W = run["handed"].values(), run["order"]["W"]
            run["share"] = cut(total((x["p"] for x in new), P), total((x["q"] for x in new), q), run["order"]["K"], len(W))
            run["ready"] = {j: xor(*(x["ready"][k] for x in new)) for k, j in enumerate(W)}
        return run

    def loaded(w, b, **how):
        order = w.order(b)
        return w.hand(w.bind(b, order, w.loads(order), **how))

    def sign(w, run, i, message, lie_W=0, lie_v=0, holders=None, nonces=None, ask_twice=False):
        """The four rounds on attempt i, for a message that the holders have approved. With ask_twice set, round 3 runs on v + 1
        and on v. The difference of the sums is the MAC key, and the reply then cancels the term of a rejected attempt."""
        signers = [(holders or w.holders)[j - 1] for j in run["order"]["W"]]
        for x in signers:
            x.messages.add(message)
        first = []
        for x in sorted(signers, key=lambda x: x.corrupt):
            first.append(x.round_1(nonces or run["nonces"], i, message, run["ready"][x.j]))
            if first[-1] is None:
                return None
        own = run["share"][i]
        W = total(first + [own["W"], [lie_W] + [0] * (N - 1)], q)
        c = challenge(*w.on[2:], message, W)
        v, ow = zip(round_2(own, c, W), *(x.round_2(W) for x in signers))
        v, ow = (total(v, P)[0] + lie_v) % P, total(ow, q)
        third = [[round_3(w, own, c, x, ow)] + [y.round_3(x, ow) for y in signers] for x in [(v + 1) % P] * ask_twice + [v]]
        if None in third[-1]:
            return None
        o, verdicts = (total(x, m) for x, m in zip(zip(*third[-1]), (P, q)))
        if ask_twice:
            o = add(o, ext_mul([0, 1, 0, 0], sub(o, total((x[0] for x in third[0]), P), P), P), P)
        last = total([cover(own, o)] + [x.round_4(o, verdicts) for x in signers], P)
        return dict(th0=run["b"]["th0"], i=i, W=W, c=c, v=v, z=total([[x % q for x in last], own["y"], run["ypub"][i][:N]], q))
