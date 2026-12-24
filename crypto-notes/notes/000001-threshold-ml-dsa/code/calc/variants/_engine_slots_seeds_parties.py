"""Parties for engine_slots_seeds.py: the tests of Tables A and B of proofs/seed-engine-packed.md. E = GF(32), K = GF(2^20), residues modulo p, R = GR(16, 5) and its check ring G = GR(16, 20)."""
import functools
from itertools import combinations

from _inputs_kit import H, Net, Party, Refused, flow, step
from _inputs_kit import xor as bx
from _seed_packed import EI, EM, reduce, solve, xor

ORD, PR = (1 << 20) - 1, 1048573
EXP, LOG = [1] * (2 * ORD), [0] * (1 << 20)
for _i in range(1, 2 * ORD):
    _v = EXP[_i - 1] << 1
    EXP[_i] = _v ^ 0x100009 if _v >> 20 else _v
for _i in range(ORD):
    LOG[EXP[_i]] = _i
km = lambda a, b: EXP[LOG[a] + LOG[b]] if a and b else 0
_z = next(z for e in range(1, 31) for z in [EXP[e * ORD // 31]] if EXP[5 * LOG[z] % ORD] ^ km(z, z) ^ 1 == 0)
UP = [xor(EXP[i * LOG[_z] % ORD] for i in range(5) if e >> i & 1) for e in range(32)]


def rmul(a, b):
    w = [0] * 9
    for i in range(5):
        for j in range(5):
            w[i + j] += a[i] * b[j]
    for i in (8, 7, 6, 5):
        w[i - 3] -= w[i]
        w[i - 5] -= w[i]
    return tuple(v % 16 for v in w[:5])


def rinv(a):
    o, e = (1, 0, 0, 0, 0), 247
    while e:
        o, a, e = rmul(o, a) if e & 1 else o, rmul(a, a), e >> 1
    return o


class Ring:
    def __init__(r, name, zero, one, add, neg, mul, inv, of, draw):
        r.name, r.zero, r.one, r.add, r.neg, r.mul, r.inv, r.of, r.draw, r.memo = name, zero, one, add, neg, mul, inv, of, draw, {}

    def sub(r, a, b): return r.add(a, r.neg(b))

    def sum(r, xs):
        o = r.zero
        for x in xs:
            o = r.add(o, x)
        return o

    def prod(r, xs):
        o = r.one
        for x in xs:
            o = r.mul(o, x)
        return o

    def w(r, x, node, nodes):
        """The Lagrange weight of node at x."""
        k = (x, node, tuple(nodes))
        if k not in r.memo:
            r.memo[k] = r.mul(r.prod(r.sub(x, m) for m in nodes if m != node), r.inv(r.prod(r.sub(node, m) for m in nodes if m != node)))
        return r.memo[k]

    def at(r, x, nodes, vals): return r.sum(r.mul(r.w(x, n, nodes), v) for n, v in zip(nodes, vals))
    def fits(r, nodes, vals, d): return all(r.at(x, nodes[:d + 1], vals[:d + 1]) == v for x, v in list(zip(nodes, vals))[d + 1:])


num = lambda b: int.from_bytes(b, "little")
E = Ring("E", 0, 1, int.__xor__, lambda a: a, lambda a, b: EM[a][b], lambda a: EI[a], lambda e: e, lambda b: b[0] & 31)
K = Ring("K", 0, 1, int.__xor__, lambda a: a, km, lambda a: EXP[ORD - LOG[a]] if a else 0, lambda e: UP[e], lambda b: num(b) & ORD)
P = Ring("P", 0, 1, lambda a, b: (a + b) % PR, lambda a: -a % PR, lambda a, b: a * b % PR, lambda a: pow(a, PR - 2, PR), None, lambda b: num(b) % PR)
R = Ring("R", (0,) * 5, (1, 0, 0, 0, 0), lambda a, b: tuple((u + v) % 16 for u, v in zip(a, b)), lambda a: tuple(-u % 16 for u in a), rmul, rinv,
         lambda e: tuple(e >> i & 1 for i in range(5)), lambda b: tuple(v & 15 for v in b[:5]))


def gmul(a, b):
    """G = R[Y]/(Y^4 + Y + 1)."""
    w = [R.zero] * 7
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            if any(u) and any(v):
                w[i + j] = R.add(w[i + j], rmul(u, v))
    for i in (6, 5, 4):
        w[i - 3], w[i - 4] = R.sub(w[i - 3], w[i]), R.sub(w[i - 4], w[i])
    return tuple(w[:4])


def ginv(a):
    assert a[1:] == G.zero[1:]      # only differences of points and slots are inverted
    return lift(rinv(a[0]))


lift = lambda v: (v, R.zero, R.zero, R.zero)
G = Ring("G", (R.zero,) * 4, lift(R.one), lambda a, b: tuple(map(R.add, a, b)), lambda a: tuple(map(R.neg, a)), gmul, ginv, lambda e: lift(R.of(e)),
         lambda b: (lambda x: tuple(R.draw(x[i:]) for i in (0, 5, 10, 15)))(flow(20, "G", b)))
RING = dict(E=E, K=K, P=P, R=R, G=G)
def point(T, ring, j): return j + 1 if ring is P else ring.of(T["pts"][j])
def slot(T, ring, s): return -s % PR if ring is P else ring.of(T["a"][s])
def family(T): return sorted({tuple(sorted(set(c) | {j})) for c in T["anchors"] for j in range(T["N"]) if j not in c})
def val(key, *label): return flow(8, "F", key, label)
def mac(key, *label): return flow(16, "F", key, label)
TERMS = ("N", "f", "M", "k", "pts", "a", "anchors")


def anchors(N, M, f, k):
    g = max(g for g in range(1, N + 1) if M - f > g * (k - 1))
    n = N - M + f + g * (k - 1) + 1
    return [c for i in range(g) for c in combinations(range(i, n, g), k)]


def profile(N, M, f, k, fold=True, **more):
    """lanes counts the places of a bundle of bits in each slot, and five fill it. With low, the low part has T blocks of this many places. Else it has one place, which all signers open.
    shown names a party and places, which are then open places on bits known to this party."""
    a = list(range(k))
    return dict(dict(N=N, M=M, f=f, k=k, a=a, pts=list(range(32 - N, 32)), anchors=anchors(N, M, f, k), fold=fold, unpacked=False, T=2 * f + 1, check="points", lanes=4), **more)


def places(T): return range(T["T"] * T["low"]) if "low" in T else ()
def openers(T, S, n): return [S[(n // T["low"] + i) % len(S)] for i in range(len(S) // 2 + 1)]      # the runs of section 2 of proofs/cores.md


def word(T, ring, B, who, j):
    """The point of j of the polynomial that is zero on the slots and at the preparers outside B."""
    x = point(T, ring, j)
    return ring.prod([ring.sub(x, slot(T, ring, s)) for s in range(T["k"])] + [ring.sub(x, point(T, ring, l)) for l in who if l not in B])


def ends(f):
    """A refusal in a step of a batch ends the batch."""
    @functools.wraps(f)
    def run(s, **msg):
        s.need(**{"B7 a refusal ends the batch": not s.cur.get("dead")})
        try:
            return f(s, **msg)
        except Refused:
            s.cur["dead"] = True
            raise
    return run


class Keys(Party):
    """Table A. The store lasts over a restart, and mem does not."""

    def __init__(s, net, j, corrupt, pair):
        super().__init__(net, j, corrupt)
        s.j, s.pair, s.store, s.mem, s.lie = j, pair, dict(profile={}, setup={}, key={}, admitted={}), dict(salt=None, run={}, out={}, att={}), {}

    def keeps(s, rule):
        """Cheaters form their values by the rules in force, and skip all tests."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def base(s, ok, why):
        if not ok and not s.corrupt:
            raise Refused("base: " + why)

    @step("name", "fields", "family?")
    def take_profile(s, name, fields, family=None):
        T = fields
        s.base(2 * T["f"] + 1 <= T["M"] <= T["N"] and (T["fold"] or T["M"] > 3 * T["f"]), "sizes")
        miss = lambda: all(any(not set(c) & set(D) for c in T["anchors"]) for D in combinations(range(T["N"]), T["N"] - T["M"] + T["f"]))
        s.need(**{"A2 slots up to M - 2f": 1 <= T["k"] <= T["M"] - 2 * T["f"], "A2 slots up to f + 1": T["k"] <= T["f"] + 1,
                  "A3 distinct points and slots": T["a"][0] == 0 and len(set(T["a"] + T["pts"])) == T["k"] + T["N"],
                  "A4 size of an anchor": all(len(set(c)) == T["k"] for c in T["anchors"]), "A4 an anchor in each set": miss})
        s.store["profile"][name] = dict(T, listed=None if family is None or s.keeps("A5 family formed") else family)
        return True

    def terms(s, prof, unpacked):
        T = s.store["profile"][prof]
        s.base(not unpacked or T["unpacked"], "no unpacked form")
        return dict({k: T[k] for k in TERMS}, anchors=[] if unpacked else T["anchors"], listed=T["listed"])

    def sets(s, T):
        seeds = [("seed", U, [l for l in range(T["N"]) if l not in U]) for U in combinations(range(T["N"]), T["f"])]
        return seeds + [("cover", B, list(B)) for B in (family(T) if T["listed"] is None else T["listed"])]

    @step("prof", "unpacked")
    def setup_salt(s, prof, unpacked):
        s.mem["su"] = dict(terms=s.terms(prof, unpacked), salt=s.fresh())
        return s.mem["su"]["salt"]

    @step("terms", "salts")
    def setup_send(s, terms, salts):
        u = s.mem["su"]
        s.base(salts[s.j] == u.pop("salt"), "salt")
        s.need(**{"A6 terms of the caller": terms == u["terms"]})
        u.update(terms=terms, name=H("setup", terms, salts), keys={})
        out = {}
        for n, (kind, U, who) in enumerate(s.sets(terms)):
            maker, nxt = who[n % len(who)], who[(n + 1) % len(who)]
            if s.j in (maker, nxt):
                u["keys"][kind, U] = k = flow(32, s.pair[maker + nxt - s.j], kind, "key", u["name"], U)
                if s.j == maker:
                    out.update({(kind, U, l): bx(k, flow(32, s.pair[l], kind, "send", u["name"], U, s.j, l)) for l in who if l not in (maker, nxt)})
        return out

    def both(s, u, l):
        every = s.keeps("A7 echo on keys for covers")
        return H([H(kind, U, u["keys"][kind, U]) for kind, U, who in s.sets(u["terms"]) if s.j in who and l in who and (every or kind == "seed")])

    @step("keys")
    def setup_echo(s, keys):
        u = s.mem["su"]
        s.base("keys" in u and "echoed" not in u, "order")
        u["echoed"] = True
        for n, (kind, U, who) in enumerate(s.sets(u["terms"])):
            if s.j in who and (kind, U) not in u["keys"]:
                u["keys"][kind, U] = bx(keys[kind, U], flow(32, s.pair[who[n % len(who)]], kind, "send", u["name"], U, who[n % len(who)], s.j))
        return {l: mac(s.pair[l], "echo", u["name"], s.j, l, s.both(u, l)) for l in s.pair}

    @step("macs")
    def setup_store(s, macs):
        u = s.mem.pop("su")
        s.base(all(macs[l] == mac(s.pair[l], "echo", u["name"], l, s.j, s.both(u, l)) for l in s.pair), "echo")
        s.store["setup"][u["name"]] = u
        return u["name"]

    @step("prof", "unpacked", "terms", "salt", "keys")
    def take_setup(s, prof, unpacked, terms, salt, keys):
        s.need(**{"A6 terms of the caller": terms == s.terms(prof, unpacked)})
        name = H("dealt", terms, salt)
        s.base(name not in s.store["setup"], "taken")
        s.store["setup"][name] = dict(terms=terms, name=name, keys=keys)
        return name

    @step("kid", "setup")
    def admit(s, kid, setup):
        s.store["admitted"].setdefault(kid, set()).add(setup)
        return True

    def prof(s, kid): return kid if kid in s.store["profile"] else s.store["key"][kid]["prof"]

    @step("kid", "setup")
    def salt(s, kid, setup):
        s.base(setup in s.store["admitted"].get(kid, ()) and setup in s.store["setup"], "not admitted")
        T, forms = s.store["setup"][setup]["terms"], (False, True) if s.store["profile"][s.prof(kid)]["unpacked"] else (False,)
        s.need(**{"A9 terms of the key": lambda: any(T == s.terms(s.prof(kid), u) for u in forms)})
        s.mem["salt"] = (kid, setup, s.fresh())
        return s.mem["salt"][2]

    def restart(s):
        old, s.mem = s.mem, dict(salt=None, run={}, out={}, att={})
        if not s.keeps("A16 memory only"):
            s.mem["out"] = old["out"]


def deal(net, T):
    """An honest dealer of a set-up. It gives the strings by holder."""
    d, salt = Keys(net, -1, False, {}), net.rng.bytes(32)
    one = None if d.keeps("A8 a key for each set") else net.rng.bytes(32)
    keys = {(kind, U): (one if kind == "cover" and one else net.rng.bytes(32), who) for kind, U, who in d.sets(T)}
    return [dict(terms=T, salt=salt, keys={n: k for n, (k, who) in keys.items() if j in who}) for j in range(T["N"])]


class Batch(Keys):
    """Table B up to the pass. A wire maps its slots to points. A form is a list of parts (slot, products, linear terms)."""

    def phi(s, r, ring, U, t):
        a, zeros = slot(r["T"], ring, t), [point(r["T"], ring, l) for l in U]
        return ring.zero if a in zeros else ring.w(point(r["T"], ring, s.j), a, [a] + zeros)

    def source(s, r, name, ring, slots, kind, owner=None, use="src", apart=False, at=None):
        """kind is "bit", "whole" or the n of values modulo 2^n. It keeps points and, for an owner, the value."""
        piece = lambda k, t: (lambda b: b[0] & 1 if kind == "bit" else ring.draw(b) if kind == "whole" else (b[0] % 2 ** kind, 0, 0, 0, 0))(val(k, use, r["rid"], at or name, t if apart else 0))
        mine = [(U, k) for (kd, U), k in r["keys"].items() if kd == "seed" and owner not in U and s.j not in U]
        r["w"][name] = {t: ring.sum(ring.mul(piece(k, t), s.phi(r, ring, U, t)) for U, k in mine) for t in slots}
        r["from"][name] = (use, ring, slots, owner)
        if owner == s.j:
            r["known"][name] = ring.sum(piece(k, 0) for U, k in mine)

    def get(s, r, name, t): w = r["w"][name]; return w.get(t, next(iter(w.values())))
    def on(s, r, ring, part, emb=lambda v: v): return ring.sum([ring.mul(emb(s.get(r, x, part[0])), emb(s.get(r, y, part[0]))) for x, y in part[1]] + [ring.mul(emb(c), emb(s.get(r, x, part[0]))) for c, x in part[2]])
    def arc(s, r, n): return r["who"][:n]

    def program(s, r, q):
        T, b, pl, src = r["T"], q["body"], [], lambda *a, **k: s.source(r, *a, **k)
        use, f, packed = T.get("use", range(T["k"])), T["f"], q.get("form", "packed") == "packed"
        pos = [(t, i) for t in use for i in range(T["lanes"])]
        def place(rd, kind, name, ring, t, lane, form, grp=None, n=None, to=None, by=None):
            mask = None if kind in ("open", "note") else ("m", "cd" if name in ("c", "d") and not s.keeps("B6 a mask for each place") else name, t, lane)
            if mask and mask not in r["w"]:
                src(mask, RING[ring], [t], "bit" if ring == "E" else "whole", by if kind == "input" else None, "mask")
            pl.append(dict(r=rd, kind=kind, id=(name, t, lane), ring=ring, t=t, lane=lane, form=form, mask=mask, grp=grp if packed else None, n=n, to=to, by=by,
                           who=[by] if by is not None else r["who"] if packed and grp else s.arc(r, (2 * f if any(p[1] for p in form) or kind == "loose" else f) + 1)))
        if b["prog"] == "carry":
            s.base(len(q["carried"]) == len(pos), "count")
            s.need(**{"B4 slots of carried wires": all(t in r["w"][name] for (t, i), name in zip(pos, q["carried"]))})
            for (t, i), name in zip(pos, q["carried"]):
                place(1, "kept", "t", "E", t, i, [(t, [], [(1, name)])], "t")
            r["outs"] = [("t", t, i) for t, i in pos]
        elif b["prog"] == "keygen":
            packed = (T["N"] == T["M"] or not s.keeps("A10 no bundle among more holders")) and (bool(T["anchors"]) or not s.keeps("A10 no bundle without anchors"))
            [src(n, P, [0], "whole") for n in ["s2"] + [("s2", n) for n in places(T)]]
            [src(("K", v, t), K, [t], "whole", v, at=None if s.keeps("B17 a key element of its own") else ("K", v)) for v in r["who"] for t in use]
            for t, i in pos:
                src(("b", t, i), E, [t], "bit"), src(("u", t, i), E, [t], "bit")
                place(1, "kept", "z", "E", t, i, [(t, [(("b", t, i), ("u", t, i))], [])], "z")
            r["outs"] = ["s2"] + [("s2", n) for n in places(T)] + [("K", v, t) for v in r["who"] for t in use]
        else:
            d, layout = b["dealer"], () if s.keeps("B5 one slot for a gate") else q.get("layout", ())
            s.base(d in r["who"] and len(set(b["S"])) == len(b["S"]) == T["T"] and set(b["S"]) <= set(r["who"]), "roles")
            for t, i in pos:
                src(("own", t, i), E, [t], "bit", d), src(("b", t, i), E, [t], "bit", T.get("right")), src(("u", t, i), E, [t], "bit", T.get("right")), src(("y", t, i), E, [t], "bit")
                a = (("a", t), (t + ((t, i) in layout)) % T["k"], i)
                place(1, "input", ("a", t), "E", a[1], i, [], by=d)
                if (t, i) in T.get("shown", (None, ()))[1]:
                    for rd, n in ((2, "c"), (2, "d"), (3, "W")):
                        src((n, t, i), E, [t], "bit", T["shown"][0])
                        place(rd, "open", n, "E", t, i, [(t, [], [(1, (n, t, i))])], n)
                    continue
                place(2, "kept", "c", "E", t, i, [(t, [(a, ("b", t, i))], [])], "c")
                place(2, "kept", "d", "E", t, i, [(t, [(a, ("u", t, i))], [])], "d")
                place(3, "kept", "W", "E", t, i, [(t, [(("c", t, i), ("y", t, i))] if T.get("split") else [], [(1, ("d", t, i)), (1, ("c", t, i))])], "W")
                if T.get("lone"):      # a kept place whose factor is a public value of round 1
                    place(2, "kept", "g", "E", t, i, [(t, [], [(1, ("y", t, i))])], "g")
                if T.get("ring"):
                    assert not T["fold"]      # the check in G runs with no fold only
                    src(("rho", t, i), R, [t], T["ring"])
                    place(1, "open", "rho2", "R", t, i, [(t, [(("rho", t, i),) * 2], [(R.one, ("rho", t, i))])], "rho2", T["ring"])
            for t in use:
                src(("r", t), P, sorted({0, t}), "whole", apart=not s.keeps("B5 the same pieces in each slot"))
                place(1, "open", "sq", "P", t, 0, [(t, [(("r", t),) * 2], [])], "sq")
                place(1, "input", ("B", t), "P", 0, 0, [], by=d)
            src("nu", P, [0], "whole", d), [src(n, P, [0], "whole") for n in ["x"] + [("x", n) for n in places(T)]]
            place(2, "note", "e", "P", 0, 0, [], by=d)
            for v in b["S"] if T["check"] == "tags" else ():
                parts = [(t, [(("K", v, t), ("What", t))], []) for t in (use if s.keeps("B17 a tag over all slots") else [0])]
                place(4, "loose", ("tag", v), "K", 0, 0, parts, to=v)
            r["outs"] = [("W", t, i) for t, i in pos] + ["x"] + [("x", n) for n in places(T)] + [("bit", t) for t in use] + [("m", ("tag", v), 0, 0) for v in b["S"] if T["check"] == "tags"]
            r["pos"], r["tie"] = pos, list(use)
        r["pl"], r["r0"], r["last"], r["chk"] = pl, max(p["r"] for p in pl if p["kind"] != "loose"), 99, {}

    @step("kid", "setup", "who", "outs", "form?", "body", "carried", "salts", "layout?")
    def join(s, **q):
        kid, setup, salt = s.mem["salt"] or (None,) * 3
        s.base((kid, setup) == (q["kid"], q["setup"]), "key")
        all_, u, T0 = q["who"] + q["outs"], s.store["setup"][setup], s.store["profile"][s.prof(kid)]
        T, gen = dict(T0, **u["terms"]), q["body"]["prog"] == "keygen"
        s.base(len(set(all_)) == len(all_) == len(q["salts"]) and set(all_) <= set(range(T["N"])) and q["salts"][all_.index(s.j)] == salt and len(q["who"]) > 2 * T["f"], "request")
        s.base(gen == (kid in s.store["profile"]) and (not gen or q["who"] == list(range(T["N"]))) and gen == ("form" not in q), "key generation")
        fam = family(T) if T["listed"] is None else T["listed"]
        if not gen:
            s.need(**{"B2 number of preparers": len(q["who"]) == T["M"], "B3 form admitted": q["form"] == "packed" or T0["unpacked"],
                      "B3 keys for covers held": q["form"] != "packed" or s.j in q["outs"] or bool(T["anchors"]) and all(("cover", B) in u["keys"] for B in fam if s.j in B)})
        r = dict(T=T, who=q["who"], all=all_, keys=u["keys"], w={}, known={}, r=0, sent=0, pub={}, priv={}, body=q["body"], kid=kid, setup=setup)
        r["from"] = {}
        s.base(all(c in s.mem["out"] and s.mem["out"][c][1:] == (kid, setup) for c in q["carried"]) and len(set(q["carried"])) == len(q["carried"]), "carried")
        for c in q["carried"]:
            r["w"][c] = s.mem["out"][c][0]
        if not gen:
            r["w"].update({n: w for n, w in s.store["key"][kid]["w"].items() if n != "s2" and q["body"]["prog"] == "main"})
        named = {k: v for k, v in q.items() if k != "form" or s.keeps("B3 form in the name")}
        r["rid"] = r["g"] = H("name", named)
        s.program(r, q)
        s.mem["salt"] = None
        s.mem["run"][r["rid"]] = s.cur = r
        return {v: mac(s.pair[v], "join", r["rid"], s.j, v) for v in all_ if v != s.j}

    @step("total")
    @ends
    def joined(s, total):
        r = s.cur
        s.base(num(total) == xor(num(mac(s.pair[l], "join", r["rid"], l, s.j)) for l in r["all"] if l != s.j), "Join")
        s.base(r["sent"] == 0, "order")
        r["ok"] = True
        return True

    def pad(s, ring, who, *label): return ring.sum((lambda p: p if s.j < l else ring.neg(p))(ring.draw(val(s.pair[l], *label))) for l in who if l != s.j)
    def L(s, r, ring, who, t): return ring.w(slot(r["T"], ring, t), point(r["T"], ring, s.j), [point(r["T"], ring, l) for l in who])
    def cut(s, p, v): return v & 1 if p["ring"] == "E" else v[0] % 2 ** p["n"] if p["ring"] == "R" else v

    def term(s, r, p):
        ring = RING[p["ring"]]
        t = ring.sum(ring.mul(s.L(r, ring, p["who"], part[0]), s.on(r, ring, part)) for part in p["form"])
        return ring.sub(t, ring.mul(s.L(r, ring, p["who"], p["t"]), r["w"][p["mask"]][p["t"]])) if p["mask"] else t

    def packs(s, r, ps):
        """The first sum of a bundle."""
        ring, T = RING[ps[0]["ring"]], r["T"]
        I = lambda t: ring.w(point(T, ring, s.j), slot(T, ring, t), [slot(T, ring, u) for u in range(T["k"])])
        th = lambda i: 1 if ring is P else ring.of(1 << i)
        return ring.sum(ring.mul(ring.mul(I(p["t"]), th(p["lane"])), ring.sub(s.on(r, ring, p["form"][0]), r["w"][p["mask"]][p["t"]] if p["mask"] else ring.zero)) for p in ps)

    def covers(s, r, rd, ring, grp):
        inside, label = s.keeps("B8 sets among the preparers"), ("cover", ring.name, rd, r["g"] if s.keeps("B8 digest in covers") else r["rid"], grp if s.keeps("B6 a position for each bundle") else 0)
        return [(k, label, word(r["T"], ring, B, r["who"], s.j)) for (kd, B), k in r["keys"].items() if kd == "cover" and (not inside or set(B) <= set(r["who"]))]

    def value(s, r, p):
        number = lambda t: sum(r["known"]["own", t, i] << i for i in range(r["T"]["lanes"]))
        if p["id"][0] == "e":
            return (sum(l * number(t) for l, t in zip(r["lam"], r["tie"])) - r["known"]["nu"]) % PR
        kind, t = p["id"][0]
        x = r["known"]["own", t, p["lane"]] if kind == "a" else (number(t) + s.lie.get("tie", 0) * (t == 0)) % PR
        return RING[p["ring"]].sub(x, r["known"][p["mask"]])

    def coins(s, r, ring, name, n): return [ring.draw(val(r["g"], name, ring.name, i)) for i in range(n)]

    @step()
    @ends
    def send(s):
        r = s.cur
        rd = r["r"] + 1
        s.base(r.get("ok") and r["sent"] == r["r"], "order")
        r["sent"], out = rd, {}
        s.before(r, rd)
        ps = [p for p in r["pl"] if p["r"] == rd and s.j in p["who"]]
        for p in ps:
            ring = RING[p["ring"]]
            if p["by"] is not None:
                out[p["id"]] = s.value(r, p)
            elif not p["grp"]:
                out[p["id"]] = s.cut(p, ring.add(s.term(r, p), s.pad(ring, p["who"], "pad", rd, r["g"], p["id"])))
        for grp in sorted({p["grp"] for p in ps if p["grp"]}):
            these = [p for p in ps if p["grp"] == grp]
            ring = RING[these[0]["ring"]]
            cov = s.covers(r, rd, ring, grp)
            m = ring.add(s.packs(r, these), ring.sum(ring.mul(ring.draw(val(k, *lb)), z) for k, lb, z in cov))
            out["bundle", grp] = tuple(v % 2 ** these[0]["n"] for v in m) if ring is R and s.keeps("B8 modulo 2^n") else m
            s.net.trace.append((s, dict(r, w=dict(r["w"])), rd, these, cov))
        r["mine"] = {p["id"]: out[p["id"]] for p in ps if p["by"] is not None}
        return out

    @step("reply")
    @ends
    def take(s, reply):
        r = s.cur
        rd = r["r"] + 1
        s.base(r["sent"] == rd or s.j not in r["who"], "order")
        ps = [p for p in r["pl"] if p["r"] == rd and p["to"] in (None, s.j)]
        top = lambda p: 2 if p["ring"] == "E" else 2 ** p["n"] if p["ring"] == "R" else PR if p["ring"] == "P" else ORD + 1
        s.base(all(p["id"] in reply for p in ps) and all(reply[i] == v for i, v in r.get("mine", {}).items()), "lists")
        s.base(len(reply) == len(ps) and all(0 <= reply[p["id"]] < top(p) for p in ps if not p["grp"]), "form")
        s.need(**{"B9 form of a reply": all(0 <= reply[p["id"]] < top(p) for p in ps if p["grp"])})
        for p in ps:
            e = reply[p["id"]]
            (r["priv"] if p["to"] is not None else r["pub"])[p["id"]] = e
            if p["kind"] in ("kept", "input"):
                r["w"][p["id"]] = {t: RING[p["ring"]].add(v, e) for t, v in r["w"][p["mask"]].items()}
        hashed = lambda p: p["to"] is None and (s.keeps("B9 replies in the chain") if p["grp"] else s.keeps("B11 levels in the chain") if p["id"][0] == "lev" else True)
        r["g"], r["r"], r["mine"] = H("chain", rd, r["g"], [reply[p["id"]] for p in ps if hashed(p)]), rd, {}
        s.after(r, rd)
        return r["r"] < r["last"]

    def before(s, r, rd):
        for p in r["pl"] if rd == 2 else ():
            if p["id"][0] == "g":
                p["form"] = [(p["t"], [], [(r["pub"]["sq", 0, 0] & 1, ("y", p["t"], p["lane"]))])]
        if rd == 4 and "pos" in r:
            for t in r["tie"]:
                r["w"]["What", t] = {t: xor(km(1 << i, UP[r["w"]["W", t, i][t]]) for i in range(r["T"]["lanes"]))}

    def extra(s, r, rd, kind, id, ring, t, wire, n):
        r["w"]["tmp", id] = wire
        mask = ("m",) + id if kind == "kept" else None
        if mask:
            s.source(r, mask, ring, [0], "whole", use="mask")
        r["pl"].append(dict(r=rd, kind=kind, id=id, ring=ring.name, t=t, lane=0, form=[(u, [], [(1, ("tmp", id))]) for u in wire], mask=mask, grp=None, n=None, to=None, by=None, who=s.arc(r, n), check=True))

    def start(s, r, ring, of):
        """X, Y and Z for one check ring, with a part for each slot."""
        T, emb = r["T"], (lambda v: UP[v]) if ring is K else lift if ring is G else (lambda v: v)
        rows = [p for p in r["pl"] if p["kind"] in ("kept", "open") and p["ring"] == of and (not p["grp"] or s.keeps("B10 a row for each place"))]
        if not any(p["kind"] in ("kept", "open") and p["ring"] == of for p in r["pl"]):
            return
        names, slots = sorted({p["id"][0] for p in rows}), list(range(T["k"]))
        al, be = s.coins(r, ring, "alpha", len(names)), s.coins(r, ring, "beta", 5 * T["k"])
        X, Y, Z, co = ({t: [] for t in slots} for _ in range(4))
        for p in rows:
            om = ring.mul(al[names.index(p["id"][0])], be[p["lane"] + 5 * p["t"] * s.keeps("B10 weights by slot")])
            om = ring.mul(om, lift((2 ** (4 - p["n"]), 0, 0, 0, 0))) if ring is G else om
            t, prods, lin = p["form"][0]
            X[t] += [ring.mul(om, emb(s.get(r, x, t))) for x, y in prods]
            Y[t] += [emb(s.get(r, y, t)) for x, y in prods]
            co[t] += [(om, x) for x, y in prods]
            new = r["w"][p["id"]][t] if p["kind"] == "kept" else (r["pub"][p["id"]], 0, 0, 0, 0) if ring is G else r["pub"][p["id"]]
            Z[t].append(ring.mul(om, ring.sub(emb(new), s.on(r, ring, (t, [], lin), emb))))
        c, n = dict(Z={t: ring.sum(Z[t]) for t in slots}, X=X, Y=Y, co=co, counts=[], zeta=[], slots=slots), max(map(len, X.values()))
        if n and T["fold"]:
            room = n + 1 if s.keeps("B10 room for the last mask") or ring is P else n
            c["counts"] = min(([a, b] for a in range(2, 9) for b in range(1, 9) if a * b >= room), key=lambda v: (v[0] * v[1], max(v)))
            c["counts"] = [b for b in c["counts"] if b > 1]
            size = c["counts"][0] * c["counts"][-1] ** (len(c["counts"]) - 1)
            s.source(r, ("x0", of), ring, slots, "whole", use="last", apart=s.keeps("B10 a last mask for each slot"))
            for t in slots:
                X[t][:], Y[t][:] = (X[t] + [r["w"]["x0", of][t]] + [0] * size)[:size], (Y[t] + [0] * size)[:size]
        r["chk"][ring.name] = c

    @staticmethod
    def fold(ring, v, b, z):
        n, co = len(v) // b, [ring.w(z, m, range(b)) for m in range(b)]
        return [ring.sum(ring.mul(co[m], v[m * n + i]) for m in range(b)) for i in range(n)]

    def after(s, r, rd):
        f = r["T"]["f"]
        if rd == 1 and "tie" in r:
            r["lam"] = s.coins(r, P, "lam", len(r["tie"]))
            for t in r["tie"]:
                a = r["pub"]["sq", t, 0]
                v = pow(2 * a, (PR - 5) // 8, PR)
                root = a * v * (2 * a * v * v - 1) % PR
                s.base(a and root * root % PR == a, "no root")
                r["w"]["bit", t] = {0: (r["w"]["r", t][0] * P.inv(min(root, PR - root) or 1) + 1) * P.inv(2) % PR}
            s.base(all(e % 2 == 0 for i, e in r["pub"].items() if i[0] == "rho2"), "odd square")
        if rd == r["r0"]:
            s.start(r, K, "E"), s.start(r, P, "P"), s.start(r, G, "R")
            deep = max(len(c["counts"]) for c in r["chk"].values())
            r["open"] = rd + deep + 1 if deep else None
            r["last"] = max([r["open"] or rd] + [p["r"] for p in r["pl"]])
        for name, c in r["chk"].items():
            ring, i = RING[name], rd - r["r0"]
            if 1 <= i <= len(c["counts"]):
                b, z = c["counts"][i - 1], s.coins(r, ring, "zeta", 1)[0]
                s.base(z > 14, "node")
                l = [ring.w(z, m, range(2 * b - 1)) for m in range(2 * b - 1)]
                for t in c["slots"]:
                    c["X"][t], c["Y"][t], c["Z"][t] = s.fold(ring, c["X"][t], b, z), s.fold(ring, c["Y"][t], b, z), ring.mul(l[0], c["Z"][t])
                c["Z"][0] = ring.add(c["Z"][0], ring.sum(ring.mul(ring.sub(l[m], l[0]) if m < b else l[m], r["w"]["lev", name, i, m][0]) for m in range(1, 2 * b - 1)))
                c["zeta"].append(z)
            if i < len(c["counts"]):
                b = c["counts"][i]
                for m in range(1, 2 * b - 1):
                    part = {t: ring.sum(map(ring.mul, s.fold(ring, c["X"][t], b, m), s.fold(ring, c["Y"][t], b, m))) for t in c["slots"]}
                    s.extra(r, rd + 1, "kept", ("lev", name, i + 1, m), ring, 0, part, 2 * f + 1)
            if c["counts"] and rd + 1 == r["open"]:
                for t in c["slots"]:
                    s.extra(r, rd + 1, "open", ("x", name, t), ring, t, {t: c["X"][t][0]}, f + 1)

    def tested(s, r, name):
        ring, c, out = RING[name], r["chk"][name], []
        if c["counts"]:
            x = {t: r["pub"]["x", name, t] for t in c["slots"]}
            out += [(("X", t), {t: ring.sub(c["X"][t][0], x[t])}) for t in c["slots"] if t == 0 or s.keeps("B12 each opened x")]
            out += [("sum", {t: ring.sub(ring.mul(x[t], c["Y"][t][0]), c["Z"][t]) for t in c["slots"]})] * s.keeps("B12 the sum after folds")
        else:
            keep = c["slots"] if s.keeps("B12 the sum over all slots") else [0]
            out.append(("sum", {t: ring.sub(ring.sum(map(ring.mul, c["X"][t], c["Y"][t])), c["Z"][t]) for t in keep}))
        if name == "P" and s.keeps("B12 the gap of ties"):
            out.append(("tie", {0: (r["w"]["nu"][0] + r["pub"]["e", 0, 0] - sum(l * r["w"][("B", t), 0, 0][0] for l, t in zip(r["lam"], r["tie"]))) % PR}))
        return out if s.keeps("B12 a blind for each wire") else [("all", parts) for _, parts in out]

    def blinded(s, r, ring, who, wires, label, apart=False):
        acc = ring.zero
        for i, parts in wires:
            s.source(r, ("bl", label, i), ring, list(parts), "whole", use="blind", apart=apart)
            acc = ring.add(acc, ring.sum(ring.mul(s.L(r, ring, who, t), ring.mul(r["w"]["bl", label, i][t], v)) for t, v in parts.items()))
        return acc

    @step()
    @ends
    def verdict(s):
        r = s.cur
        s.base(r["r"] == r["last"] and "m" not in r, "order")
        m = lambda v, n: RING[n].add(s.blinded(r, RING[n], r["who"], s.tested(r, n), (v if s.keeps("B12 a blind for each target") else 0, n), not s.keeps("B12 one blind in all slots")) if s.j in r["who"] else RING[n].zero,
                                     s.pad(RING[n], sorted(set(r["who"]) | {v}), "verdict", r["g"], v, n))
        out = {v: {n: m(v, n) for n in r["chk"]} for v in (r["all"] if s.j in r["who"] else [s.j])}
        r["m"] = out.pop(s.j)
        return out

    @step("sums")
    @ends
    def finish(s, sums):
        r = s.cur
        s.base("done" not in r and sums.keys() == r["m"].keys(), "order")
        r["done"] = True
        s.base(all(RING[n].add(sums[n], r["m"][n]) == RING[n].zero for n in sums), "verdict")
        if r["body"]["prog"] == "keygen":
            kid = H("keyname", r["g"])
            s.store["key"][kid] = dict(prof=r["kid"], w={n: r["w"][n] for n in r["outs"]}, known={n: r["known"][n] for n in r["outs"] if n in r["known"]})
            s.store["admitted"][kid] = {r["setup"]}
            return kid
        for n in r["outs"]:
            s.mem["out"][r["g"], n] = (r["w"][n], r["kid"], r["setup"], dict(T=r["T"], S=r["body"].get("S"), rid=r["rid"], priv=r["priv"]))[:3]
        if s.j in r["body"].get("S", ()):
            s.mem["out"][r["g"], "record"] = (dict(T=r["T"], S=r["body"]["S"], rid=r["rid"], priv=r["priv"], pos=r["pos"], keys=r["keys"], g=r["g"]), r["kid"], r["setup"])
            s.mem["att"][r["g"]] = dict(step=0)
        return r["g"]


class Holder(Batch):
    """Table B after the message. An attempt is named by the last digest of its batch."""

    def restart(s):
        super().restart()
        s.mem["att"] = {g: dict(step=0) for g, n in s.mem["out"] if n == "record"}

    def turn(s, att, n):
        a = s.mem["att"].get(att)
        s.base(a and a["step"] == n, "order")
        a["step"] = -1
        r = dict(s.mem["out"][att, "record"][0])
        r["w"] = {n: w[0] for (g, n), w in s.mem["out"].items() if g == att and n != "record"}
        r["key"], r["from"], r["known"] = s.store["key"][s.mem["out"][att, "record"][1]], {}, {}
        return a, r

    @step("att", "msg", "slots?")
    def top(s, att, msg, slots=None):
        a, r = s.turn(att, 0)
        moved, S = {} if s.keeps("B17 slots from memory") else slots or {}, r["S"]
        a.update(d=H(att, msg), step=1, moved=moved)
        out = {(t, i): (EM[s.L(r, E, S, moved.get((t, i), t))][r["w"]["W", t, i][t]] ^ s.pad(E, S, "top", a["d"], t, i)) & 1 for t, i in r["pos"]}
        tags = {v: km(s.L(r, K, S, 0), r["w"]["m", ("tag", v), 0, 0][0]) ^ s.pad(K, S, "tag", a["d"], v) for v in S} if r["T"]["check"] == "tags" else {}
        a["own"] = tags.pop(s.j, None)
        return dict(top=out, tags=tags)

    @step("att", "top", "tag")
    def low(s, att, top, tag):
        a, r = s.turn(att, 1)
        s.base(sorted(top) == r["pos"] and all(v in (0, 1) for v in top.values()), "form")
        a.update(top=top, c=num(H("c", a["d"], top)) % PR, d=H(a["d"], top))
        if r["T"]["check"] == "tags":
            slots = sorted({t for t, i in top}) if s.keeps("B17 a tag over all slots") else [0]
            s.base(tag ^ a["own"] ^ r["priv"][("tag", s.j), 0, 0] == xor(km(r["key"]["known"]["K", s.j, t], xor(top[t, i] << i for i in range(r["T"]["lanes"]))) for t in slots), "tag")
            return dict(true=True)
        a["step"] = 2
        if "low" in r["T"]:
            return dict(low={n: (s.L(r, P, O, 0) * s.rest(a, r, n) + s.pad(P, O, "low", a["d"], n)) % PR for n in places(r["T"]) for O in [openers(r["T"], r["S"], n)] if s.j in O})
        return dict(low=(s.L(r, P, r["S"], 0) * s.rest(a, r) + s.pad(P, r["S"], "low", a["d"])) % PR)

    def rest(s, a, r, n=None): return r["w"]["x" if n is None else ("x", n)][0] - a["c"] * r["key"]["w"]["s2" if n is None else ("s2", n)][0]

    def wires(s, a, r):
        by = s.keeps("B19 a weight for each value in each slot")
        chi = lambda t, i: K.draw(val(a.get("seed") or a["d"], "chi", t * by, i))
        part = {t: xor(km(chi(u, i), UP[r["w"]["W", u, i][u] ^ a["top"][u, i]]) for u, i in r["pos"] if a["moved"].get((u, i), u) == t) for t, _ in r["pos"]}
        if "low" in r["T"]:
            return part, sum((s.rest(a, r, n) - a["psi"][n]) * P.draw(val(a["d"], "chi2", n)) for n in places(r["T"])) % PR
        return part, (s.rest(a, r) - a["psi"]) * P.draw(val(a["d"], "chi2")) % PR

    @step("att", "psi")
    def eight(s, att, psi):
        a, r = s.turn(att, 2)
        s.base(len(psi) == len(places(r["T"])) and all(0 <= v < PR for v in psi) if "low" in r["T"] else 0 <= psi < PR, "form")
        s.need(**{"B18 2f + 1 signers": len(r["S"]) > 2 * r["T"]["f"]})
        a.update(psi=psi, d=H(a["d"], psi), step=3)
        if r["T"]["check"] == "points":
            return {l: mac(s.pair[l], "eight", a["d"], s.j, l) for l in r["S"] if l != s.j}
        part, low = s.wires(a, r)
        part = part if s.keeps("B21 a part in each slot") else {0: part[0]}
        m = {v: (s.blinded(r, K, r["S"], [("W", part)], (att, v)) ^ s.pad(K, r["S"], "check", a["d"], v),
                 (s.blinded(r, P, r["S"], [("psi", {0: low})], (att, v)) + s.pad(P, r["S"], "check", a["d"], v)) % PR) for v in r["S"]}
        a.update(own=m.pop(s.j), step=5)
        return m

    @step("att", "macs", "seed?")
    def points(s, att, macs, seed=None):
        a, r = s.turn(att, 3)
        a["seed"] = None if s.keeps("B19 weights from its own digest") else seed
        s.need(**{"B18 MACs first": lambda: all(macs.get(l) == mac(s.pair[l], "eight", a["d"], l, s.j) for l in r["S"] if l != s.j)})
        part, low = s.wires(a, r)
        one = xor(km(v, K.inv(point(r["T"], K, s.j) ^ slot(r["T"], K, t))) for t, v in part.items())
        a.update(own=(one, low), step=4)
        return dict(vals=(one, low), macs={l: s.cover_mac(a, s.j, l, (one, low)) for l in r["S"] if l != s.j})

    def cover_mac(s, a, j, l, vals): return mac(s.pair[j + l - s.j], "points", a["d"], j, l, vals if s.keeps("B19 MACs on both values") else vals[1])

    @step("att", "vals", "macs")
    def decide(s, att, vals, macs):
        a, r = s.turn(att, 4)
        S, T = r["S"], r["T"]
        s.base(sorted(vals) == sorted(S) and all(macs.get(l) == s.cover_mac(a, l, s.j, vals[l]) for l in S if l != s.j), "MACs")
        if s.keeps("B19 its own value from memory"):
            vals[s.j] = a["own"]
        xs, lows = [point(T, P, l) for l in S], [vals[l][1] for l in S]
        s.need(**{"B19 degree f - 1": lambda: K.fits([point(T, K, l) for l in S], [vals[l][0] for l in S], T["f"] - 1)})
        s.base(K.fits([point(T, K, l) for l in S], [vals[l][0] for l in S], T["f"]), "degree f")
        s.need(**{"B20 degree f": lambda: P.fits(xs, lows, T["f"]), "B20 the value 0": lambda: P.at(0, xs, lows) == 0})
        return True

    @step("att", "sums")
    def blind(s, att, sums):
        a, r = s.turn(att, 5)
        s.base(sums[0] == a["own"][0] and (sums[1] + a["own"][1]) % PR == 0, "blinds")
        return True


class World:
    """The coordinator and the network. It relays messages, and a play changes them through lie(stage, target, message)."""

    def __init__(w, net, T, C=(), family=None, how="run", terms=None, unpacked=False, change=None):
        w.net, w.T, w.C, net.trace, N = net, T, set(C), [], T["N"]
        pair = {p: net.rng.bytes(32) for p in combinations(range(N), 2)}
        w.p = [Holder(net, j, j in w.C, {l: pair[min(j, l), max(j, l)] for l in range(N) if l != j}) for j in range(N)]
        w.good = [j for j in range(N) if j not in w.C]
        w.ok = all([p.take_profile(name="P", fields=T, **({} if family is None else dict(family=family))) for p in w.p])
        w.su = w.ok and w.setup("P", how, terms, unpacked, change)
        w.T = dict(T, **(terms or {}))
        w.kid = w.su and w.keygen(unpacked)

    def setup(w, prof, how="run", terms=None, unpacked=False, change=None):
        T = dict(w.p[0].terms(prof, unpacked), **(terms or {}))
        if how == "deal":
            got = [p.take_setup(prof=prof, unpacked=unpacked, **d) for p, d in zip(w.p, deal(w.net, T))]
        else:
            salts = [p.setup_salt(prof=prof, unpacked=unpacked) for p in w.p]
            sent = [p.setup_send(terms=T, salts=salts) for p in w.p]
            if None in sent:
                return None
            keys = [{(kind, U): k for m in sent for (kind, U, l), k in m.items() if l == j} for j in range(len(w.p))]
            change and change(keys)
            echo = [p.setup_echo(keys=k) for p, k in zip(w.p, keys)]
            got = [p.setup_store(macs={l: echo[l][p.j] for l in p.pair}) for p in w.p]
        return got[0] if all(got) else None

    def keygen(w, unpacked=False):
        [p.admit(kid="P", setup=w.su) for p in w.p]
        got = w.batch("P", dict(prog="keygen"), list(range(w.T["N"])), form=None)
        return got[0] if all(got.values()) else None

    def batch(w, kid, body, who=None, outs=(), form="packed", carried=(), lie=lambda st, v, m: m, more=None, su=None, forms=None):
        who, su, w.sums = list(who or range(w.T["M"])), su or w.su, None
        all_, none = who + list(outs), dict.fromkeys(who + list(outs))
        w.in_, salts = all_, [w.p[j].salt(kid=kid, setup=su) for j in all_]
        if None in salts:
            return none
        join = {j: w.p[j].join(kid=kid, setup=su, who=who, outs=list(outs), body=body, carried=list(carried), salts=salts, **(more or {}), **({} if form is None else dict(form=(forms or {}).get(j, form)))) for j in all_}
        if None in join.values() or not all([w.p[v].joined(total=xor(num(join[j][v]) for j in all_ if j != v).to_bytes(16, "little")) for v in all_]):
            return none
        ref, rd, w.sent, w.seen = w.p[who[0]].cur, 0, {}, {}      # ref serves for the program, which is public
        while True:
            rd += 1
            w.sent[rd] = m = {j: w.p[j].send() for j in who}
            if None in m.values():
                return none
            full = w.seen[rd] = w.add(ref, rd, m)
            go = [w.p[v].take(reply=lie(rd, v, {p["id"]: full[p["id"]] for p in ref["pl"] if p["r"] == rd and p["to"] in (None, v)})) for v in all_]
            if None in go:
                return none
            if not any(go):
                break
        if not w.link(ref):
            return none
        w.m = m = {j: w.p[j].verdict() for j in all_}
        if None in m.values():
            return none
        w.sums = {v: {n: RING[n].sum(m[j][v][n] for j in who if j != v) for n in ref["chk"]} for v in all_}
        return {v: w.p[v].finish(sums=lie("verdict", v, w.sums[v])) for v in all_}

    def link(w, ref):
        """The ideal proof in the exponent: the note of a cheating dealer reads the bits that it entered, or the batch ends."""
        if ref["body"].get("dealer") not in w.C:
            return True
        T, who = ref["T"], [j for j in ref["who"] if j not in w.C][:ref["T"]["f"] + 1]
        at = lambda ring, n, t: ring.at(slot(T, ring, t), [point(T, ring, j) for j in who], [w.p[j].cur["w"][n][t] for j in who])
        r = w.p[who[0]].cur
        number = lambda t: sum(at(E, p["id"], p["t"]) << p["lane"] for p in r["pl"] if p["id"][0] == ("a", t))
        return (sum(l * number(t) for l, t in zip(r["lam"], r["tie"])) - at(P, "nu", 0) - r["pub"]["e", 0, 0]) % PR == 0

    def slots(w, ref, ring, msgs): return [ring.at(slot(ref["T"], ring, t), [point(ref["T"], ring, j) for j in msgs], list(msgs.values())) for t in range(ref["T"]["k"])]

    def add(w, ref, rd, m):
        out, memo = {}, {}
        for p in (p for p in ref["pl"] if p["r"] == rd):
            ring = RING[p["ring"]]
            if p["grp"]:
                if p["grp"] not in memo:
                    memo[p["grp"]] = w.slots(ref, ring, {j: m[j].get(("bundle", p["grp"]), ring.zero) for j in ref["who"]})
                v = memo[p["grp"]][p["t"]]
                out[p["id"]] = v >> p["lane"] & 1 if ring is E else v[p["lane"]] % 2 ** p["n"] if ring is R else v
            else:
                vals = [m[j].get(p["id"], 0) for j in p["who"]]
                out[p["id"]] = sum(vals) % 2 ** p["n"] if ring is R else ring.sum(vals)
        return out

    def true(w, g, name, ring, t=None, who=None):
        """For the judge of a play: the value of a wire, from f + 1 honest points, or None if they fit no polynomial."""
        who = who or [j for j in w.good if (g, name) in w.p[j].mem["out"]]
        pts = [w.p[j].mem["out"][g, name][0] for j in who]
        t = next(iter(pts[0])) if t is None else t
        xs, vs = [point(w.T, ring, j) for j in who], [v[t] for v in pts]
        return ring.at(slot(w.T, ring, t), xs[:w.T["f"] + 1], vs[:w.T["f"] + 1]) if ring.fits(xs, vs, w.T["f"]) else None

    def sign(w, g, S, msg=b"m", lie=lambda st, v, m: m, more=None, seed=None):
        """The steps after the message. It gives the honest signers that take true, and what they were told."""
        P_, good = [w.p[j] for j in S], [j for j in S if j not in w.C]
        m = {p.j: p.top(att=g, msg=msg[p.j] if isinstance(msg, dict) else msg, **(more or {})) for p in P_}
        if None in m.values():
            return [], None
        top = {k: xor(m[j]["top"][k] for j in S) for k in m[S[0]]["top"]}
        told = {v: lie("top", v, dict(top)) for v in S}
        m = {v: w.p[v].low(att=g, top=told[v], tag=xor(m[j]["tags"].get(v, 0) for j in S)) for v in S}
        if w.T["check"] == "tags" or None in m.values():
            return [v for v in good if m[v]], (told, None)
        w.low = m
        total = [sum(m[j]["low"].get(n, 0) for j in S) % PR for n in places(w.T)] if "low" in w.T else sum(m[j]["low"] for j in S) % PR
        psi = {v: lie("psi", v, total) for v in S}
        m = {v: w.p[v].eight(att=g, psi=psi[v]) for v in S}
        if None in m.values():
            return [], (told, psi)
        if w.T["check"] == "blinds":
            return [v for v in good if w.p[v].blind(att=g, sums=(xor(m[j][v][0] for j in S if j != v), sum(m[j][v][1] for j in S if j != v) % PR))], (told, psi)
        w.pts = m = {v: w.p[v].points(att=g, macs={l: m[l][v] for l in S if l != v}, **({} if seed is None else dict(seed=seed))) for v in S}
        if None in m.values():
            return [], (told, psi)
        return [v for v in good if w.p[v].decide(att=g, **lie("points", v, dict(vals={l: m[l]["vals"] for l in S}, macs={l: m[l]["macs"][v] for l in S if l != v})))], (told, psi)
