"""Parties of dispersed_inputs.py: each step takes one message and makes the tests of Tables A, B and D of proofs/generic-dispersed.md, or of a sketch of resharing.

The encryption is ideal. A ciphertext is a handle, anyone may evaluate any circuit on handles, and an evaluation gives vectors of four
residues that decrypt under the key of the handles, with errors in [-B', B']. Key generation and resharing by a protocol are ideal too.
"""
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, factorial, prod

from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from sympy import isprime, nextprime, prevprime

from _dispersed import at, keygen, sign, stream, window
from _inputs_kit import H, Net, Party, Refused, flow, rising, step, wire, xor

DIM, SIG = 4, 3309
keys, prime, below = lru_cache(None)(keygen), lru_cache(None)(isprime), lru_cache(None)(prevprime)
CIRCUIT = dict(wrap="wrap", checked="checked", first="first", open="open", tags="open")      # the build that a variant asks for


@lru_cache(None)
def signed(seed, K, mu, rnd):
    A, _, *rest = keys(seed)[1]
    return sign((A, K, *rest), mu, rnd)


def formatted(M): return len(M) >= 2 and M[0] == 0 and len(M) >= 2 + M[1]
def node(v, i): return i - 1 - v["N"] // 2
def low(v): return v["f"] + v["a"] - 1
def dot(u, w, P): return sum(x * y for x, y in zip(u, w, strict=True)) % P
def draw(n, P, *a): return [int.from_bytes(flow(P.bit_length() // 8 + 17, a, c), "little") % P for c in range(n)]
def rep(tr, M): return __import__("hashlib").shake_256(tr + M).digest(64)
def digest(pub): return H({x: y for x, y in pub.items() if x != "values"})
def pack(x, P): return b"".join(y.to_bytes((P.bit_length() + 7) // 8, "little") for y in x)


def verify(pk, M, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, M[2 + M[1]:], M[2:2 + M[1]])
        return formatted(M)
    except Exception:
        return False


def gap(j, C, x):
    """X^(|C| + j) less its interpolant on the nodes C, at x (Lemma 1)."""
    h = [1] + [0] * j
    for y in [*C, x]:
        for t in range(1, j + 1):
            h[t] += y * h[t - 1]
    return prod(x - c for c in C) * h[j]


def interp(points, x, P, n=DIM):
    w = {a: prod(x - b for b in points if b != a) * pow(prod(a - b for b in points if b != a), -1, P) for a in points}
    return [sum(w[a] * y[c] for a, y in points.items()) % P for c in range(n)]


def length(v): return 8 * SIG + (0 if CIRCUIT[v["variant"]] in ("open", "first") else 256 if v["form"] == "named" else 256 * (v["Na"] - v["T"]) + 128 * v["Na"] * (v["variant"] == "checked"))


def gamma(v, g):
    N, f, a = v["N"], v["f"], v["a"]
    return 1 if v["masked"] else factorial(N - 1) // factorial(N - 1 - f) * sum(comb(f + u, u) * (N // 2) ** (u + j % a) for j in range(g) for u in [a - 1 + j - j % a])


@lru_cache(None)
def widest(N, m, g): return max(sum(map(abs, window(A)[1])) for A in combinations(range(N), m + 1) if A[0] == 0 and A[-1] - m <= N - m - g)
def weight(v, g): return v["f"] + 1 if v["masked"] else v["W"].get(g) or widest(v["N"], low(v), g)


def third(v, g, x, B): return 2 ** 10 * (1 if v["masked"] else g * (v["N"] // 2) ** (low(v) + g)) * x["k"] * (B + 1)
def both(v): return v["list"] + (v["approvers"] or ())      # the parties of a key generation


def values(ids, f, T, gs=(1,), form="any", variant="wrap", a=1, long=False, approvers=None, err=4, W=None, bad=None, P=None, word=256, **flags):
    """What a caller names. bad makes a careless caller. With long, values are not rounded, which Lemma 2 admits."""
    v = dict(list=tuple(ids), approvers=approvers, N=len(ids), Na=len(approvers or ids), f=f, T=T, form=form, variant=variant, a=a, gmax=max(gs), err=err, W=W or {},
             masked=False, vouched=False, runs=False, seeded=False, majority=False, moves=False, origin=None) | flags
    fm = {}
    for g in gs:
        n = ceil(length(v) / (g * word))
        k = ceil(length(v) / (g * n))
        p0 = 2 ** (k + 1) if bad == "p0" else nextprime(2 ** k)
        fm[g] = x = dict(k=k, p0=p0, n=n, b=((17 * p0 * weight(v, g) + 15) // 16 - 1).bit_length(), flood=2 ** 192 * n * gamma(v, g) * k * max(err, 1))
        x |= dict(flood=third(v, g, x, err)) if bad in ("flood", "bound") else {}      # the least flooding that Lemma 2 admits
    v["P"] = P or below(2 ** (8 * ceil(max(36 * x["p0"] * weight(v, g) * x["flood"] for g, x in fm.items()).bit_length() / 8)))
    for x in fm.values():
        x |= dict(b=v["P"].bit_length() + 1) if long else {}
        x |= dict(none=dict(flood=0), b=dict(b=x["k"] - 1), n=dict(n=x["n"] - 1)).get(bad, {})
    return v | dict(formats=fm) | (dict(B=0) if bad == "bound" else {})


def tests(s, v):
    """The refusals of Table A, which dealers, holders at each load and old parties make."""
    B, P, fm = v["err"] if s.keeps("bound") else v.get("B", v["err"]), v["P"], v["formats"].items()
    s.need(listed_once=len(set(v["list"])) == v["N"] and len(set(v["approvers"] or v["list"])) == v["Na"])
    s.need(at_most_255=v["Na"] <= 255 and v["N"] <= 255, f_under_T=1 <= v["T"] <= v["Na"] and (v["approvers"] or v["f"] < v["T"]),
           open_at_the_edge=v["variant"] != "open" or v["f"] == v["T"] - 1, apart_on_tokens=not v["approvers"] or v["variant"] in ("wrap", "checked"),
           apart_stays=not (v["approvers"] and v["moves"]), majority_fits=not v["majority"] or 2 * (v["f"] + bool(v["approvers"]) * (v["T"] - 1)) < len(both(v)),
           named_on_the_wrap=v["form"] == "any" or v["variant"] == "wrap",
           one_power=(v["a"] == 1 or not (v["runs"] or v["masked"])) and (v["gmax"] == 1 or not v["masked"]),
           flood=all(x["flood"] >= 2 ** 192 * x["n"] * gamma(v, g) * x["k"] * B for g, x in fm),
           third_bound=all(x["flood"] >= third(v, g, x, B) for g, x in fm))
    if not (prime(P) and v["a"] >= 1 and all(g <= v["gmax"] <= v["N"] - low(v) and x["p0"] > max(2 ** x["k"], v["N"]) and P >= 36 * x["p0"] * weight(v, g) * x["flood"] for g, x in fm)):
        raise Refused("values")      # these have no play
    s.need(b_fits=all(17 * x["p0"] * weight(v, g) <= 16 * 2 ** x["b"] for g, x in fm), p0_prime=all(prime(x["p0"]) for _, x in fm), n_covers=all(x["n"] * g * x["k"] >= length(v) for g, x in fm))


def scales(out, v, g, x):
    """The words of an output at their scales, by polynomial and place."""
    P, bits = v["P"], int.from_bytes(out, "little")
    sc = [(2 ** (t + 1) * P + x["p0"]) // (2 * x["p0"]) for t in range(x["k"])]
    return [[sum(c for t, c in enumerate(sc) if bits >> (n * g + j) * x["k"] + t & 1) % P for j in range(g)] for n in range(x["n"])]


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.handles, n.done, n.box, n.true, n.leaked, n.log, n.bound, n.err, n.sealed = {}, {}, {}, {}, [], {}, {}, {}, {}

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def named(n, v): return v if n.on("origin") else v | dict(origin=None)
    def name(n, pub): return H(n.named(pub["values"]), rep(pub["pk"], b""), digest(pub))

    def enc(n, value, k=None):
        h = n.rng.bytes(16)
        n.handles[h] = (k, value)
        return h

    def tok(n, K, mu, S): return H(K, "token", mu, S if n.on("S in token") else None)

    def circuit(n, build, pub, mu, S, T, tokens):
        v, (seed, K, Kp) = pub["values"], (n.handles[pub["ct"][x]][1] for x in ("s", "K", "Kp"))
        tk = lambda i: n.tok(H(Kp, 3, pub["eta"], i), mu, S)
        if build == "leak":
            return seed
        sig = signed(seed, K, mu, H(Kp, 0, mu))
        if build in ("open", "first"):
            return sig if build == "open" or sum(t == tk(i) for i, t in tokens) >= T else bytes(SIG)
        if S is not None:
            wk = y = H(Kp, 1, mu)
            for i in S:
                y = xor(y, tk(i))
            return xor(sig, stream(wk, mu)) + y
        parts = {i: opened(build, tk(i), mu, i) for i in range(1, v["Na"] + 1)}
        first = {i: parts[i][0] for i in range(1, T + 1)}
        return xor(sig, stream(at(first, 0), mu)) + b"".join(xor(at(first, i & 255), parts[i][0]) for i in range(T + 1, v["Na"] + 1)) + b"".join(p[1] for p in parts.values())

    def evaluate(n, build, pub, mu, S, T, tokens, g, x):
        """Anyone may run this, on any data."""
        label = H(build, pub["ct"], pub["eta"], pub["values"]["Na"], mu, S, T, tokens, g, x["k"], x["p0"], x["n"])
        if label not in n.done:
            v = pub["values"]
            P, k = v["P"], next((n.handles[h][0] for h in pub["ct"].values() if n.handles[h][0]), [0, 0, 0, 1])
            E, out = n.err.get(tuple(k), v["err"]), []      # the errors are those of the set-up
            for nu, row in enumerate(scales(n.circuit(build, pub, mu, S, T, tokens), v, g, x)):
                u = [draw(DIM, P, label, nu, j) for j in range(g)]
                out.append([w[:-1] + [(y + w[-1] % (2 * E + 1) - E - dot(w[:-1], k[:-1], P)) % P] for w, y in zip(u, row)])
            n.done[label] = out
        return n.done[label]

    def make(n, v, build, old=None, eta=None, vk=None):
        """The set-up as a function. old holds the key and the fixed data, in a resharing. Gives the public data and the private parts."""
        P, rnd = v["P"], lambda: draw(DIM, v["P"], n.rng.bytes(32))
        if old is None:
            seed, k = n.rng.bytes(32), rnd()[:-1] + [1]
            n.err[tuple(k)] = v["err"]
            old = k, dict(pk=keys(seed)[0], ct=dict(s=n.enc(seed, k), K=n.enc(keys(seed)[1][1], k), Kp=n.enc(n.rng.bytes(32), k)), build=build)
        k, pub = old[0], old[1] | dict(values=v, eta=eta or n.rng.bytes(32)) | (dict(vk=vk) if v["moves"] else {})
        name, Kp, every = n.name(pub), n.handles[pub["ct"]["Kp"]][1], range(1, v["N"] + 1)
        R = {u: [rnd() for _ in range(v["f"])] for u in ([0] if v["runs"] else range(0, v["gmax"], v["a"]))}
        pairs = {(i, j): n.rng.bytes(32) for i, j in combinations(every, 2)} if v["N"] < 100 else {}
        head, K = dict(name=name, tr=rep(pub["pk"], b""), digest=digest(pub)), lambda i: dict(K=H(Kp, 3, pub["eta"], i))
        share = lambda a, u: [(k[c] * a ** (low(v) + u) + sum(r[c] * a ** e for e, r in enumerate(R[u]))) % P for c in range(DIM)]
        part = lambda i: head | dict(index=i, shares={u: share(node(v, i), u) for u in R}, pairs={j: pairs[min(i, j), max(i, j)] for j in every if j != i and pairs}) | (
            {} if v["approvers"] and n.on("no token key") else K(i))
        n.true[name], n.bound[name] = k, lambda i: share(node(v, i), 0)      # bound stands for the commitments
        return pub, part, lambda i: head | dict(index=i) | K(i)

    def F0(n, parties, only=None):
        """Key generation by a protocol with abort. Each party has put its common input in the box."""
        got = [n.box.pop(p.id, None) for p in parties]
        if None in got or any(x != got[0] for x in got):
            return
        v, string, members, build, vk = got[0]
        pub, part, light = n.make(v, build, vk=vk)
        if string in n.known or v["majority"] and 2 * sum(p.corrupt_ for p in parties) >= len(members):
            n.leaked.append(n.true[n.name(pub)])
        for p in only or parties:      # a cheater may cut off the output of some parties
            p.output(values=v, part=part(v["list"].index(p.id) + 1) if p.id in v["list"] else light(v["approvers"].index(p.id) + 1))
        return pub

    def F1(n, olds):
        """A resharing by a protocol, with ideal commitments. The part of each new index is sealed under the key that was announced for it."""
        got = [n.box.pop(p.id, None) for p in olds]
        if None in got or any(x[0] != got[0][0] for x in got):
            return
        (name, number, old, v, fixed, eta, vk), shares = got[0][0], {node(x[0][2], x[1]): x[2] for x in got if n.bound[x[0][0]](x[1]) == x[2] or not n.on("old commitments")}
        sets = [(A, h) for A in combinations(shares, old["f"] + 1) for h in [gap(old["a"] - 1, A[:-1], A[-1]) // gap(0, A[:-1], A[-1])] if h]
        if len(shares) < max(old["T"], len(got)) or not sets:
            return
        (A, h), P = sets[0], v["P"]
        k = [sum(shares[a][t] * pow(h * prod(a - b for b in A if b != a), -1, P) for a in A) % P for t in range(DIM)]
        pub, part, _ = n.make(v, None, (k, fixed | dict(before=name, number=number)), None if n.on("new label") else eta, vk)
        n.sealed |= {(x, n.name(pub)): part(i) for i, x in enumerate(vk, 1)}
        [p.disk[name].setdefault("made", []).append(n.name(pub)) for p in olds]
        return pub

    def signed(n, old, pub, sigs): return len({i for i, x in sigs if 1 <= i <= len(old["vk"]) and n.valid(old["vk"][i - 1], x, "output", n.name(pub))}) >= old["values"]["T"]
    def chained(n, chain, sigs): return all(b["before"] == n.name(a) and n.signed(a, b, x) and all(a[y] == b[y] for y in FIXED) for a, b, x in zip(chain, chain[1:], sigs)) and len(sigs) == len(chain) - 1

    def post(n, old, pub, sigs):
        """The log. An output counts if it is the first out of its epoch, bears T signatures, and holds the fixed data and the values that stay."""
        holds = {"T sign": n.signed(old, pub, sigs), "log fixed": all(old[x] == pub[x] for x in FIXED), "log stay": stay(old["values"]) == stay(pub["values"])}
        if all([ok or not n.on(rule) for rule, ok in holds.items()]):
            n.log.setdefault(n.name(old), (n.name(pub), drawn_for(pub)))


FIXED = "pk", "ct", "build"
def drawn_for(pub): return H(pub.get("before"), pub.get("number"), pub["values"])      # the description of a set-up or a move


def announced(s, old, number, v, said):
    """The keys that the parties of a key that may move have drawn."""
    if (said is None) == v["moves"]:
        raise Refused("fields")
    s.need(announced=not said or len({k for k, _ in said}) == len(said) == v["N"] and all(s.net.valid(x, w, "announce", H(old, number, v), i, k) for i, (x, (k, w)) in enumerate(zip(v["list"], said), 1)))
    return said and [k for k, _ in said]


def opened(build, token, mu, i):
    x = flow(48, "check", token, mu, i)
    return (x[:32], x[32:]) if build == "checked" else (token, b"")


class Dealer(Party):
    def __init__(s, net, want, links):
        super().__init__(net, "dealer")
        s.want, s.links, s.used, s.word, (s.sk, s.id) = want, links, False, None, net.pair("sig")

    @step("to?", "said?")
    def hand(s, to=None, said=None):
        """Deals along the list of its caller, once, from fresh coins. A link is a key that the dealer shares with one party."""
        tests(s, s.want)
        s.need(once=not s.used)
        v, (pub, part, light) = s.want, s.net.make(s.want, CIRCUIT[s.want["variant"]], vk=announced(s, None, None, s.want, said))
        s.used = True
        ids, name, back = v["list"] if s.keeps("along the lists") or to is None else to, s.net.name(pub), []
        for kind, who in ((part, ids), (light, v["approvers"] or ())):
            for i, x in enumerate(who, 1):
                link = s.links[x].others.get(v["origin"], (0, s.links[x].link))[1]
                back.append(s.links[x].take(**kind(i), tag=H(link, kind(i)), origin=v["origin"]) == H(link, "stored", name, kind(i)))
        s.need(all_stored=all(back))
        s.word = s.net.sign(s.sk, "dealt", name)
        return pub


class User(Party):
    """Its caller names the values, and the values of the set-up once the key has moved."""

    def __init__(s, net, want, first=None):
        super().__init__(net, "user")
        s.want, s.first = want, first

    @step("pub", "word?", "reports?", "name?", "chain?", "sigs?")
    def adopt(s, pub, word=None, reports=(), name=None, chain=None, sigs=None):
        name = s.net.name(pub) if s.keeps("user hash") or name is None else name
        want = s.want if s.keeps("user moved") or chain or not s.first else s.first      # a user that does not know of the move holds the values of the set-up
        s.need(user_moved=bool(chain) == bool(s.first), user_values=pub["values"] == want)
        v = s.first or want      # origin, lists and f for the word and the reports come from the caller
        if chain:
            if v["origin"][0] != "dealer":      # a name from the caller is not played
                raise Refused("fields")
            s.need(user_first=chain[0]["values"] == s.first, user_chain=lambda: s.net.chained(chain + [pub], sigs or []),
                   user_stay=all(stay(a["values"]) == stay(pub["values"]) for a in chain))
            name = s.net.name(chain[0])
        if v["origin"][0] == "dealer":
            s.need(user_word=s.net.valid(v["origin"][1], word, "dealt", name))
            return pub["pk"]
        s.need(user_range=all(1 <= i <= len(both(v)) for i, _ in reports))      # holders first, then approvers
        good = [i for i, r in reports if s.net.valid(both(v)[i - 1], r, "report", name, i)]
        return pub["pk"] if len(set(good) if s.keeps("user count") else good) >= (len(both(v)) if s.keeps("user all") else v["f"] + 1) else None


def words(v, g, ys, subsets=None):
    """Combine, first part. ys maps an index to its values by polynomial. Windows, then the system of Lemma 1 by divided differences."""
    x, P, m, out = v["formats"][g], v["P"], low(v), 0
    p0, lift, near = x["p0"], lambda y: (2 * P * y + 2 ** x["b"]) >> x["b"] + 1, lambda t: (2 * x["p0"] * (t % P) + P) // (2 * P) % x["p0"]
    for nu in range(x["n"]):
        order = sorted(i for i in ys if nu in ys[i])
        if v["masked"]:
            found = [near(sum(lift(ys[i][nu]) for i in order if i in subsets[nu]))]
        else:
            if len(order) < m + g:
                return
            a, wins, base = frame(tuple(node(v, i) for i in order[:m + g]), m, g)
            d = [near(sum(w * lift(ys[i][nu]) for w, i in zip(wins[r][1], order[r:]))) * pow(wins[r][0], -1, p0) % p0 for r in range(g)]
            newton = [d[0]]
            for t in range(1, g):
                d = [(d[r + 1] - d[r]) * pow(a[r + m + t] - a[r], -1, p0) % p0 for r in range(g - t)]
                newton.append(d[0])
            found = [sum(newton[t] * base[m + t][m + j] for t in range(j, g)) % p0 for j in range(g)]
        if max(found) >> x["k"]:
            return
        out |= sum(w << (nu * g + j) * x["k"] for j, w in enumerate(found))
    return (out % 2 ** length(v)).to_bytes(length(v) // 8, "little")


@lru_cache(None)
def frame(a, m, g):
    base = [[1]]      # the products of X - a, lowest coefficient first
    for y in a[:-1]:
        base.append([u - y * w for u, w in zip([0] + base[-1], base[-1] + [0])])
    return a, [window(a[r:r + m + 1]) for r in range(g)], base


def unwrap(v, mu, out, tokens, T=None):
    build, T, rest = CIRCUIT[v["variant"]], T or v["T"], (out or b"")[SIG:]
    if not out or build in ("open", "first"):
        return out or b""
    if v["form"] == "named":
        for t in tokens.values():
            rest = xor(rest, t)
        return xor(out[:SIG], stream(rest, mu))
    points, checks = {}, rest[32 * (v["Na"] - T):]
    for i, t in tokens.items():
        part, check = opened(build, t, mu, i)
        if check == checks[16 * (i - 1):16 * i][:len(check)] and len(points) < T:
            points[i] = part if i <= T else xor(part, rest[32 * (i - T - 1):32 * (i - T)])
    return xor(out[:SIG], stream(at(points, 0), mu)) if len(points) == T else b""


class Coordinator(User):
    """An honest coordinator. It takes the public data as a user does, and holds a link key for each index, and for each approver of a second list."""

    def __init__(s, net, want, links, second=None):
        super().__init__(net, want)
        s.name, s.pub, s.links, s.second = "coordinator", None, links, second or {}

    def load(s, **m): s.pub = wire(m["pub"]) if s.adopt(**m) else None

    @step("req", "replies", "parts?")
    def search(s, req, replies, parts=None):
        """parts holds the J that the coordinator itself gave to an index, if it is not the J of req."""
        if s.pub is None:
            raise Refused("held")
        v, ys, ts = s.pub["values"], {}, {}
        mu, g = rep(rep(s.pub["pk"], b""), req["M"]), req["g"]
        if v["form"] == "named" or v["variant"] not in ("wrap", "checked") or max(v["T"], low(v) + g) > v["N"] - v["f"]:
            raise Refused("no search")
        J = lambda i: (parts or {}).get(i, req["J"])
        s.need(search_one_list=not v["approvers"], search_unmasked=not v["masked"], whole_J=all(set(J(i)) == set(range(v["formats"][g]["n"])) for i in s.links))
        b = v["formats"][g]["b"]
        for i, body, tag in replies:      # a body holds values, a token and the length of a value in bits
            if body[0] is not None and (body[2] != b or any(u >> b for u in (body[0].values() if isinstance(body[0], dict) else body[0]))) or body[1] is not None and len(body[1]) != 32:
                continue      # free values keep their length
            if not s.keeps("sender link") or tag == sealed(s.net, s.second[i] if body[0] is None and s.second else s.links[i], req | dict(J=J(i)), body):
                y = dict(zip(J(i), body[0], strict=True)) if isinstance(body[0], list) else body[0]      # values come in the order of J
                [got.setdefault(i, x) for got, x in zip((ys, ts), (y, body[1])) if x is not None]
        full, sig, good = sorted(ys.keys() & ts.keys()), None, set()
        for A in combinations(full, v["N"] - v["f"]):
            y = unwrap(v, mu, words(v, g, {i: ys[i] for i in A}, req.get("subsets")), {i: ts[i] for i in A})
            if verify(s.pub["pk"], req["M"], y) or not s.keeps("verify"):
                sig, good = sig or y, good | set(A)
        sure = [len(full) == v["N"] or not s.keeps("all replied"), "run" not in req or not s.keeps("dealt shares"), g not in v["W"] or not s.keeps("W formed")]
        return sig, sorted(set(full) - good) if sig and all(sure) else []


def sealed(net, key, req, body): return H(key, req | dict(J=None) if net.on("reply names request") else None, req["J"] if net.on("reply names J") else None, body)


class Light(Party):
    """An approver. Its caller names what it wants, holds its links and gives approvals. disk outlives a restart, and mem does not."""

    def __init__(s, net, want=None, corrupt=False):
        super().__init__(net, "party")
        s.sk, s.id = net.pair("sig")
        s.dk, s.ek = net.pair("kem")
        s.want, s.corrupt_, s.link, s.colink, s.string = want, corrupt, s.fresh(), s.fresh(), b"the string of the caller"
        s.build, s.disk, s.mem, s.yes, s.others, s.used, s.drawn, s.joined = None, {}, {}, set(), {}, set(), {}, set()      # used, drawn and joined are on the disk too

    def store(s, v, part, name=None):
        name = name or H(s.net.named(v), part["tr"], part["digest"])
        s.used.add(v["origin"])
        part["noise"] = s.fresh() if s.keeps("noise key") else H(name, part["index"])
        s.disk[name] = dict(runs={}, values=v, drawn=H(None, None, v)) | s.disk.get(name, {}) | part
        return name

    @step("name", "index", "tr", "digest", "tag", "K?", "shares?", "pairs?", "origin?")
    def take(s, tag, origin=None, **part):
        v, link = s.others.get(origin, (s.want, s.link))      # origin is the command of the caller, which holds values and link for it
        holder = isinstance(s, Node)
        whole = {"name", "index", "tr", "digest"} | ({"shares", "pairs"} if holder else set()) | ({"K"} if not (holder and v["approvers"] and s.keeps("no token key")) else set())
        name = H(s.net.named(v), part["tr"], part["digest"]) if s.keeps("own name") else part["name"]
        s.need(one_deal=part.keys() == whole and tag == H(link, part) and v["origin"] not in s.used and name not in s.disk, name_equal=part["name"] == name)
        s.need(own_place=(v["list"] if holder else v["approvers"])[part["index"] - 1] == s.id)
        back = H(link, "stored", name, part)
        s.store(v, part, name)
        return back

    @step("values", "string", "members", "build", "said?")
    def join(s, values, string, members, build, said=None):
        v = s.want if s.keeps("caller") else values
        tests(s, v)
        s.need(all_run=members == both(v), origin_unused=v["origin"] not in s.used, join_once=v["origin"] not in s.joined)
        keys = announced(s, None, None, v, said)
        s.joined.add(v["origin"])
        s.net.box[s.id] = (v, s.string if s.keeps("string") else string, members, s.build if s.keeps("build") else build, keys)
        return True

    @step("values", "part")
    def output(s, values, part):
        """The output of key generation is stored as a deal is. A cheater stores what it likes."""
        s.need(origin_at_the_store=s.corrupt_ or values["origin"] not in s.used)
        return s.store(values, part)

    @step("name")
    def report(s, name):
        r, v = s.held(name)
        return s.net.sign(s.sk, "report", name, both(v).index(s.id) + 1)

    def held(s, name):
        r = s.disk.get(name)
        if r is None or "shares" in r and name not in s.mem:
            raise Refused("held")
        s.need(output_counts="before" not in r or s.net.log.get(r["before"], [0])[0] == name)
        return r, r["values"] | dict(tr=r["tr"])

    def approves(s, name, M, S):
        by_name, by_set = s.keeps("approval name"), s.keeps("approval set")
        return any(m == M and (n == name or not by_name) and (t == S or not by_set) for n, m, t in s.yes)

    def sound(s, v, S, rules):
        if (S is None) == (v["form"] == "named"):
            raise Refused("fields")
        if S is not None:
            s.need(**dict(zip(rules, (rising(S), all(1 <= i <= v["Na"] for i in S), len(S) >= v["T"]))))

    @step("name", "M", "S?", "mu?", "tr?")
    def token(s, name, M, S=None, mu=None, tr=None):
        r, v = s.held(name)
        s.need(approver_format=formatted(M))
        s.sound(v, S, ("token_set",))
        s.need(token_set=S is None or r["index"] in S and len(S) >= v["T"] and all(1 <= i <= v["Na"] for i in S), approval=s.approves(name, M, S))
        tr = v["tr"] if s.keeps("approver tr") or tr is None else tr
        if len(tr) != 64:      # a free value keeps its length
            raise Refused("fields")
        return s.net.tok(r["K"], rep(tr, M) if s.keeps("approver mu") or mu is None else mu, S)


class Node(Light):
    """A holder, which also approves unless the committees are separate."""

    def restart(s, build=None): s.mem, s.build, s.swapped = {}, build or s.build, bool(build)

    @step("name", "pub")
    def load(s, name, pub):
        if name not in s.disk:
            raise Refused("held")
        s.need(hash_at_load=s.net.name(pub) == name, build=pub["build"] == s.build == CIRCUIT[pub["values"]["variant"]])
        tests(s, pub["values"])
        s.need(own_keys=lambda: "vk" not in pub or pub["vk"][s.disk[name]["index"] - 1] == s.drawn.get(s.disk[name]["drawn"], {}).get("vk"))
        s.mem[name] = pub
        return True

    def vectors(s, name, M, g, S, tokens, mu=None, fmt=None, T=None):
        """A1 to A3. Gives the format and the evaluated vectors."""
        r, v = s.held(name)
        if g not in v["formats"] or (tokens is None) == (v["variant"] == "first"):
            raise Refused("held")
        s.need(holder_format=formatted(M))
        s.sound(v, S, ("S_rises", "S_range", "S_size"))
        s.need(tokens_rise=tokens is None or rising([i for i, _ in tokens]) and all(1 <= i <= v["Na"] for i, _ in tokens))
        x = v["formats"][g] | ({} if s.keeps("format fields") or fmt is None else fmt)
        mu, T = rep(v["tr"], M) if s.keeps("holder mu") or mu is None else mu, v["T"] if s.keeps("circuit T") or T is None else T
        at_ = H(name, mu) if s.keeps("cache name") else M, S if s.keeps("cache S") else None, g, T, tokens
        cache = s.__dict__.setdefault("cache", {})
        build = s.build if s.keeps("build") or s.swapped else s.mem[name]["build"]
        return x, lambda: cache.setdefault(H(at_), s.net.evaluate(build, s.mem[name], mu, S, T, tokens, g, x))

    swapped = False

    @step("name", "M", "g", "J", "S?", "run?", "tokens?", "tags?", "subsets?", "vouched?", "vecs?", "mu?", "index?", "fmt?", "T?", "variant?")
    def answer(s, name, M, g, J, S=None, run=None, tokens=None, tags=None, subsets=None, vouched=None, vecs=None, mu=None, index=None, fmt=None, T=None, variant=None):
        x, own = s.vectors(name, M, g, S, tokens, mu, fmt, T)
        (r, v), l = s.held(name), (name, run, M, S, g, tokens, subsets)
        i, P, variant = r["index"], v["P"], v["variant"] if s.keeps("variant") or variant is None else variant
        if (tags is None) == (variant == "tags") or (subsets is None) == v["masked"] or not set(J) <= set(range(x["n"])) or vouched and not v["vouched"] or (g > 1 and v["runs"] or run) and run not in r["runs"]:
            raise Refused("fields")
        s.need(J_rises=rising(J))
        if variant == "open":
            s.need(holder_approval=s.approves(name, M, S))
        if variant == "tags":
            good = [d for d, t in tags if d in r["pairs"] and t == s.tag(r["pairs"][d], name, M, d, i)]
            if len(set(good) if s.keeps("tags distinct") else good) + s.approves(name, M, S) < v["T"]:
                raise Refused("tags")
        if vouched:
            good = [d for d, t in vouched if d in r["pairs"] and t == H(r["pairs"][d], "vouch", l if s.keeps("vouch request") else None, H(vecs), d, i)]
            if len(set(good) if s.keeps("vouchers distinct") else good) <= v["f"]:
                raise Refused("vouchers")
        elif s.keeps("own evaluation") or vecs is None:
            vecs = own()
        i = i if s.keeps("own index") or index is None else index
        if not 1 <= i <= v["N"]:      # a free index keeps its range
            raise Refused("fields")
        a, shares, noise = node(v, i), r["shares"], r["noise"]
        if run in r["runs"]:
            shares, noise = shares | r["runs"][run][0], r["runs"][run][1]
        label, out = H(noise, i if s.keeps("index in label") else None, l if s.keeps("l in label") else None, H(vecs) if s.keeps("h in label") else None), {}
        if subsets is not None:
            if len(subsets) != x["n"]:
                raise Refused("fields")
            s.need(subset_rises=all(map(rising, subsets)), subset_range=all(1 <= k <= v["N"] for A in subsets for k in A), subset_size=all(len(A) == v["f"] + 1 for A in subsets))
            J, lm = [nu for nu in J if i in subsets[nu] or not s.keeps("subset holds it")], read_by_masks(s.net, l)
            if any(k != i and k not in r["pairs"] for nu in J for k in subsets[nu]):
                raise Refused("held")
        for place, nu in enumerate(J):
            e = draw(1, 2 * x["flood"] + 1, label, nu if s.keeps("noise by place") else place)[0] - x["flood"]
            V = sum(pow(a, j % v["a"], P) * dot(vecs[nu][j], shares[j - j % v["a"]], P) for j in range(g))
            if subsets is not None:
                V = V * pow(prod(a - node(v, k) for k in subsets[nu] if k != i), -1, P) + sum(mask(r["pairs"][k], lm, nu, vecs[nu], i, k, P) for k in subsets[nu] if k != i)
            out[nu] = (2 ** (x["b"] + 1) * ((V + e) % P) + P) // (2 * P) % 2 ** x["b"]
        return out

    def reply(s, req, M=None, tr=None, mu=None):
        """An answer and a token in one message to the coordinator, under the key of the link. The network may add M, tr and mu beside the request."""
        y, M = s.answer(**req, mu=mu), req["M"] if s.keeps("token from l") or M is None else M
        r = s.disk[req["name"]]
        body = list(y.values()) if y and "subsets" not in req else y, s.token(**{k: req[k] for k in ("name", "S") if k in req}, M=M, tr=tr) if "K" in r else None, r["values"]["formats"][req["g"]]["b"]
        return r["index"], body, sealed(s.net, s.colink, req, body)

    def tag(s, key, name, M, d, i): return H(key, "tag", name, M if s.net.on("tag message") else None, (d, i) if s.net.on("tag ends") else None)

    @step("name", "M")
    def tags(s, name, M):
        r, _ = s.held(name)
        s.need(tag_approval=s.approves(name, M, None))
        return {i: s.tag(k, name, M, r["index"], i) for i, k in r["pairs"].items()}

    @step("name", "M", "g", "S?", "run?", "tokens?", "subsets?", "h?")
    def vouch(s, name, M, g, S=None, run=None, tokens=None, subsets=None, h=None):
        (x, own), (r, v) = s.vectors(name, M, g, S, tokens), s.held(name)
        if not v["vouched"]:
            raise Refused("fields")
        h, l = H(own()) if s.keeps("voucher evaluates") or h is None else h, (name, run, M, S, g, tokens, subsets)
        return {i: H(k, "vouch", l if s.net.on("vouch request") else None, h, r["index"], i) for i, k in r["pairs"].items()}

    def joins(s, D):
        name, _, gmax, A, kind = D
        r, v = s.held(name)
        if not v["runs"]:
            raise Refused("fields")
        s.need(run_approved=(name, "run", D) in s.yes, run_width=gmax == v["gmax"], A_rises=rising(A), A_range=all(1 <= d <= v["N"] for d in A))
        s.need(**({"A_size": len(A) == v["f"] + 1} if kind == "rows" else {"all_deal": len(A) == v["N"]}))
        return r, v, range(kind == "rows", gmax)

    @step("D", "degree?", "nodes?", "salt?")
    def deal(s, D, degree=None, nodes=None, salt=None):
        r, v, forms = s.joins(D)
        d, P, n = r["index"], v["P"], DIM if D[4] == "rows" else 1
        s.need(in_A=d in D[3])
        f, coins = v["f"] if s.keeps("deal degree") or degree is None else degree, s.fresh() if s.keeps("fresh coins") else r["noise"]
        c = [y * pow(prod(node(v, d) - node(v, k) for k in D[3] if k != d), -1, P) % P for y in r["shares"][0]] if n > 1 else draw(1, P, coins, "vector")
        to = [(i, dict([] if s.keeps("receiver node") else nodes or []).get(i, node(v, i))) for i in range(1, v["N"] + 1)]      # one value for each index
        Z = {(d + t) % v["N"] + 1: H(coins, t) for t in range(f)}      # f values fix a version; with seeds they come from the seeds of these receivers
        out = {}
        for j in forms:
            at_ = {node(v, i): grow(s.net, z, D if v["seeded"] else None, d, i, j, n, P, v["seeded"]) for i, z in Z.items()}
            for i, a in to:
                y = [(u * gap(j, list(at_), a) + w) % P for u, w in zip(c, interp(at_, a, P, n))]
                if i == d:
                    s.mem.setdefault(D, {})[j] = y
                else:
                    out.setdefault((i, a), {})[j] = seal(s.net, r["pairs"][i], s.net.peers[i], D, d, i, j, Z[i] if v["seeded"] and i in Z else pack(y, P), s.fresh() if s.keeps("fresh bytes") else salt)
        return out

    def gather(s, D, deals, own):
        r, v, forms = s.joins(D)
        i, P, n, got = r["index"], v["P"], DIM if D[4] == "rows" else 1, {}
        s.need(never_replaced=D not in r["runs"])
        for d in set(D[3]):
            if d == i:
                got[d] = s.mem.get(D) if s.keeps("own deal") or own is None else own
            elif d in deals:
                if d not in r["pairs"]:
                    raise Refused("held")
                got[d] = {j: unseal(s.net, r["pairs"][d], s.dk, v, D, d, i, j, deals[d].get(j), n) for j in forms}
            s.need(each_member=d in got)
            if d in got and (got[d] is None or None in got[d].values()):
                raise Refused("deal")
        return r, v, forms, got

    @step("D", "deals", "own?")
    def receive(s, D, deals, own=None):
        r, v, forms, got = s.gather(D, deals, own)
        r["runs"][D] = {j: [sum(y[j][c] for y in got.values()) % v["P"] for c in range(DIM)] for j in forms}, s.fresh() if s.keeps("new noise key") else r["noise"]
        return True

    @step("D", "deals", "matrix?")
    def opens(s, D, deals, matrix=None):
        r, v, forms, got = s.gather(D, deals, None)
        M = (lambda c, d: d ** c) if s.keeps("matrix") or matrix is None else lambda c, d: matrix[c][d]
        s.mem["sums", D] = {j: [sum(M(c, d) * y[j][0] for d, y in got.items()) % v["P"] for c in range(DIM)] for j in forms}
        return [(u - w) % v["P"] for u, w in zip(r["shares"][0], s.mem["sums", D][0])]

    @step("D", "delta")
    def ends(s, D, delta):
        r, v, forms = s.joins(D)
        if ("sums", D) not in s.mem:
            raise Refused("held")
        s.need(never_replaced=D not in r["runs"])
        r["runs"][D] = {j: [(u + w * node(v, r["index"]) ** (v["f"] + j)) % v["P"] for u, w in zip(s.mem["sums", D][j], delta, strict=True)] for j in forms if j}, s.fresh()
        return True

    def announce(s, old, number, v):
        """The caller names a set-up or a move. One key stands for the signing key and the epoch key."""
        h = H(old, number, v)
        k = s.drawn.setdefault(h, dict(zip(("sign", "vk"), s.net.pair("sig")), epoch=True, old=old))
        s.used |= {v["origin"]} if old else set()
        return "vk" in k and (k["vk"], s.net.sign(s.sk, "announce", h, v["list"].index(s.id) + 1, k["vk"]))

    @step("name", "number", "values", "said", "eta?", "fixed?")
    def agree(s, name, number, values, said, eta=None, fixed=None):
        """An old party joins a resharing."""
        r, v = s.held(name)
        if not v["moves"] or number in r.setdefault("joined", []):
            raise Refused("fields")
        s.need(old_approve=(name, "move", H(number, values)) in s.yes, old_stay=stay(values) == stay(r["values"]), fresh_log=name not in s.net.log)
        tests(s, values)
        fixed = {x: s.mem[name][x] for x in FIXED} if s.keeps("old fixed") or fixed is None else fixed
        s.net.box[s.id] = (name, number, r["values"], values, fixed, eta, announced(s, name, number, values, said)), r["index"], r["shares"][0]
        r["joined"].append(number)
        return True

    @step("name", "new")
    def sign(s, name, new):
        r, _ = s.held(name)
        return s.net.sign(s.drawn[r["drawn"]]["sign"], "output", new) if new in r.get("made", ()) else None

    @step("chain", "sigs")
    def accept(s, chain, sigs):
        """first holds the data of the set-up, which the party took as a user does."""
        pub, k = chain[-1], s.drawn.get(drawn_for(chain[-1]), {})
        part = s.net.sealed.get((k.get("vk"), s.net.name(pub)))
        if "epoch" not in k or not part or chain[0] != s.first or len(sigs) != len(chain) - 1 or not all(s.net.signed(a, b, x) for a, b, x in zip(chain, chain[1:], sigs)):
            raise Refused("held")
        s.need(new_fixed=all(pub[x] == s.first[x] for x in FIXED), new_stay=stay(pub["values"]) == stay(s.first["values"]))
        return s.load(name=s.store(pub["values"], part | dict(before=pub["before"], drawn=drawn_for(pub))), pub=pub)

    def erase(s, name):
        r = s.left[name] = s.disk.pop(name)
        for field in ("shares", "runs", "pairs", "K", "noise"):
            if s.keeps("erase " + field):
                r.pop(field, None)
        s.mem = {k: y for k, y in s.mem.items() if k != name and not (isinstance(k, tuple) and name == (k[1] if k[0] == "sums" else k)[0] and s.keeps("erase deals"))}

    def settle(s):
        """Give up, serve and leave, on the word of the log. left is what a late read of this machine finds."""
        s.left, log = {}, s.net.log
        for h, k in s.drawn.items():
            if k.get("old") in log:
                (new, its), mine = log[k["old"]], [x for x, r in s.disk.items() if r["drawn"] == h]
                if (its != h if s.keeps("same description") else new not in mine) and s.keeps("give up") or new in log and s.keeps("give up late"):
                    [s.erase(x) for x in mine], k.clear()
                elif new in mine:
                    k.pop("epoch", None), [s.erase(x) for x in mine if x != new and s.keeps("erase twins")]
        for name, r in list(s.disk.items()):
            if r["values"]["moves"] and (name in log or r.get("joined") and not s.keeps("leave late")):
                s.erase(name), [s.drawn[r["drawn"]].pop(x, None) for x in ("sign", "vk", "epoch")]      # the description stays, for giving up
                s.used, s.link = s.used if s.keeps("keep origins") else set(), None if s.keeps("erase link") else s.link


def stay(v): return {x: y for x, y in v.items() if x not in ("list", "N", "Na", "T", "f", "formats", "W", "gmax", "a")}
def read_by_masks(net, l): return H(l if net.on("masks read subsets") else l[:-1])
def mask(key, l, nu, ct, i, k, P): return draw(1, P, key, "mask", l, nu, ct)[0] * (1 if i < k else -1)
def grow(net, z, D, d, i, j, n, P, seeded): return draw(n, P, z, D, d, i, j if not seeded or net.on("seed reads j") else None)
def label(net, root, D, d, i, j, salt): return H(root, "deal", D if net.on("key reads D") else None, (d, i) if net.on("key reads ends") else None, j if net.on("key reads j") else None, salt)


def seal(net, pair, ek, D, d, i, j, y, salt):
    if not net.on("pair key"):
        salt, pair = net.encaps(ek, salt)
    key = label(net, pair, D, d, i, j, salt)
    body = xor(y, flow(len(y), key))
    return salt, body, H(key, body)


def unseal(net, pair, dk, v, D, d, i, j, box, n):
    """Gives n residues under P, or None."""
    if box is None:
        return
    (salt, body, tag), P = box, v["P"]
    key, size = label(net, pair if net.on("pair key") else net.decaps(dk, salt), D, d, i, j, salt), (P.bit_length() + 7) // 8
    y = xor(body, flow(len(body), key))
    if tag != H(key, body) and net.on("seal tag"):
        return
    if v["seeded"] and len(y) == 32:
        return grow(net, y, D, d, i, j, n, P, True)
    y = [int.from_bytes(y[t:t + size], "little") for t in range(0, len(y), size)]
    return y if len(y) == n and max(y) < P else None
