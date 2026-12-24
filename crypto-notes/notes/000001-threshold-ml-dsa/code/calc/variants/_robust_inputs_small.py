"""The small model for tables_robust_inputs.py: values are forms over one small field, and products are forms in further variables.

Wires come from streams under the subkeys that a party holds, by lists and slices. A key has two values and one more for the number, and a challenge is one value.
The nonce x is a drawn wire, where the text keeps it at a place. The response has two lanes. Nonce and noise hide the first. Noise alone hides the second, which stands for
c s_1 modulo the step of the nonce. The first check is ideal: its error is zero exactly on true replies. A kit has two cells, a play names their bits, and the view holds these bits.
"""
from itertools import combinations

from _inputs_kit import *

num = lambda *a: int.from_bytes(flow(8, *a), "little") % PRIME


@functools.lru_cache(None)
def lag(xs, x):
    out = []
    for a in xs:
        top = low = 1
        for b in xs:
            if b != a:
                top, low = top * (x - b) % PRIME, low * (a - b) % PRIME
        out.append(top * pow(low, -1, PRIME) % PRIME)
    return out


def comb(ws, xs): return sum((x * w for w, x in zip(ws, xs)), Lin())


class World(Net):
    """Each variable has a value. The view decides which forms the adversary knows."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.value, n.by, n.group, n.members, n.links, n.pairs, n.opens, n.bits, n.words, n.basis = {0: 1}, {}, {}, {}, {}, {}, [], [], {}, {}
        n.span = {False: None, True: None}

    def on(n, rule):
        """A rule on how all parties form a value."""
        n.met.add(rule)
        return rule not in n.drop

    def new(n, value, group=None, key=False):
        v = len(n.value)
        n.value[v] = int(value) % PRIME
        n.keyvars += [v] * key
        if group is not None:
            n.group[v] = group
            n.members.setdefault(group, []).append(v)
        return Lin({v: 1})

    def stream(n, key, count, *label):
        out = []
        for i in range(count):
            at = key, repr(plain(label)), i
            if at not in n.var:
                n.var[at] = next(iter(n.new(num(*at)).c))
                n.by.setdefault(key, []).append(n.var[at])
            out.append(Lin({n.var[at]: 1}))
        return out

    def val(n, x):
        if isinstance(x, Lin):
            return sum(c * n.value[v] for v, c in x.c.items()) % PRIME
        if isinstance(x, dict):
            return {k: n.val(v) for k, v in x.items()}
        return [n.val(y) for y in x] if isinstance(x, (list, tuple)) else x

    def pair_var(n, u, v):
        if (u, v) not in n.pairs:
            n.pairs[u, v] = next(iter(n.new(n.value[u] * n.value[v]).c))
        return n.pairs[u, v]

    def times(n, a, b):
        """A product of a blind a and a form b, both on bases of wires."""
        ga = {n.group[u] for u in a.c if u}
        if not ga or not any(b.c.keys() - {0}):
            return a * n.val(b) if ga else b * n.val(a)
        link = n.links.setdefault(ga.pop(), dict(left=set(), right=set()))
        link["left"].add(a), link["right"].add(b)
        return sum((Lin({n.pair_var(u, v) if u and v else u or v: x * y}) for u, x in a.c.items() for v, y in b.c.items()), Lin())

    def point(n, name, dim, row, x):
        """The point x of a wire as a form on the basis of this wire, plus an offset that lists and slices fix."""
        if name not in n.basis:
            sums = [sum((w[i] for w in n.words[name].values()), Lin()) for i in range(dim)]
            n.basis[name] = [n.new(n.val(t), name) for t in sums]
            n.forms += [b - t for b, t in zip(n.basis[name], sums)]
        h = comb(row, n.basis[name])
        return h + (n.val(x) - n.val(h))

    def reduce(n, s, x):
        r = {k: v for k, v in x.c.items() if k and k not in s["gone"]}
        while r:
            lead = max(r, key=lambda k: (k not in s["key"], k))
            if lead not in s["piv"]:
                return lead, r
            t, p = r[lead], s["piv"][lead]
            r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v and k not in s["gone"]}
        return None, r

    def add(n, s, x):
        lead, r = n.reduce(s, x)
        if r:
            inv = pow(r[lead], -1, PRIME)
            s["piv"][lead] = {k: v * inv % PRIME for k, v in r.items()}
        return bool(r)

    def solve(n, guess=True):
        """The span of the view. With guess the adversary also knows each verdict bit."""
        s = n.span[guess]
        if s is None or s["key"] != set(n.keyvars):
            s = n.span[guess] = dict(piv={}, gone=set(), key=set(n.keyvars), at=0, done=set(), told=set())
        more = True
        while more:
            known, more = n.close() | s["told"], False
            while True:
                new = [c for ps, c in n.follows if c not in known and all(p in known for p in ps)]
                if not new:
                    break
                known |= set(new)
            for v in [v for k in known for v in n.by.get(k, ()) if v not in s["gone"]]:
                row = s["piv"].pop(v, None)
                s["gone"].add(v)
                if row:
                    n.add(s, Lin(row))
            for x in n.forms[s["at"]:] + n.bits * guess:
                n.add(s, x)
            s["at"] = len(n.forms)
            for x, key in n.opens:
                if key not in known and not n.reduce(s, x)[1]:
                    s["told"].add(key)
                    more = True
            for g, link in n.links.items():
                right = sorted({v for b in link["right"] for v in b.c if v})
                groups = {n.group[v] for v in right}
                right = [v for h in groups for v in n.members[h]]
                for side, forms, others in ((0, link["left"] | {Lin({u: 1}) for u in n.members[g]}, right), (1, link["right"] | {Lin({v: 1}) for v in right}, n.members[g])):
                    for a in forms:
                        if (g, side, a, len(others)) not in s["done"] and not n.reduce(s, a)[1]:
                            s["done"].add((g, side, a, len(others)))
                            t = n.val(a) - a.c.get(0, 0)
                            for o in others:
                                more |= n.add(s, Lin({n.pair_var(*((u, o) if side == 0 else (o, u))): c for u, c in a.c.items() if u}) - Lin({o: t}))
        s["known"] = known
        return s

    def knows(n, x, guess=True):
        s = n.solve(guess)
        return x in s["known"] if isinstance(x, bytes) else all(not n.reduce(s, y)[1] for y in (x if isinstance(x, list) else [x]))

    def fixes(n):
        s = n.solve()
        return sum(k in s["key"] for k in s["piv"])

    def read(n, x):
        """The adversary computes a value from its view."""
        if not n.knows(x, False):
            raise Refused("not in the view")
        return [Lin(n.val(y)) for y in x] if isinstance(x, list) else Lin(n.val(x))


class Small:
    def __init__(A, net, N, f, T, kz, none=0):
        A.net, A.N, A.f, A.T, A.kz, A.dz, A.nb, A.none, A.truth = net, N, f, T, kz, f + kz - 1, 2 // kz, none, {}
        A.one = [Lin(1)]

    def enc(A, x): return A.net.val(x)
    def same(A, x, y): return A.net.val(x) == A.net.val(y)
    def flat(A, x): return [Lin(v) for v in A.net.val(x)]
    def add(A, ring, xs): return [sum(t, Lin()) for t in zip(*xs)]
    def neg(A, ring, x): return [-y for y in x]
    def zero(A, x): return not any(A.net.val(x))
    def size(A, x, n): return isinstance(x, list) and len(x) == n and all(isinstance(y, Lin) for y in x)
    def W(A, who, j, slot=0): return lag(tuple(who), -slot)[list(who).index(j)]
    def at(A, ring, pts, x):
        who = tuple(pts)
        return [comb(lag(who, x), t) for t in zip(*pts.values())]
    def value(A, ring, pts): return A.at(ring, pts, 0)
    def pads(A, j, sub, n, *label): return [sum(t, Lin()) for t in zip([Lin()] * n, *[[x if j < l else -x for x in A.net.stream(k, n, "pad", *label)] for l, k in sub.items()])]

    # ---- the key, from an ideal dealer
    def share(A, slots, who, deg=None):
        base = slots + [A.net.new(A.net.rng.integers(PRIME), A.net.group.get(next(iter(slots[0].c)))) for _ in range(A.f)]
        at = tuple(-i for i in range(len(slots))) + tuple(range(1, A.f + 1))
        return {j: comb(lag(at, j), base) for j in who}

    def keygen(A):
        n, who = A.net, range(1, A.N + 1)
        A.s = [n.new(n.rng.integers(PRIME), ("key", i), True) for i in range(3)]
        one = [A.share([x], who) for x in A.s]
        turn = [A.share(A.s[b * A.kz:(b + 1) * A.kz], who) for b in range(A.nb)]
        return b"public key", {j: dict(s=[one[0][j], one[1][j]], gam=[one[2][j]], turns=[t[j] for t in turn]) for j in who}

    # ---- wires from streams
    def wires(A, b):
        k, c = b["kap"], b["count"]
        if b["kind"] in ("attempts", "loaded"):
            each = lambda a: [(("x", a, i), "x", k, 0) for i in range(2 // k)] + [(("r", a, 0), "x", k, 0)] + [(("mu", a, i), "x", A.kz, 0) for i in range(A.nb)] + \
                [(("coin", a, 0), "x", 1, 0), (("short", a, 0), "x", 1, 0), (("u", a, 0), "a", 1, 0)] + [(("blind", a, i), "x", 1, 0) for i in range(A.T)]
            out = [w for a in range(c) for w in each(a)] + [(("a", 0, i), "a", 1, 0) for i in (0, 1)] + [(("load", 0, i), "a", k, 1) for i in (0, 1)]
            out += [(("beta2", 0, 0), "x", k, 1), (("mu2", 0, 0), "x", 1, 0)] + [(("bmu", 0, i), "a", A.kz, 0) for i in range(A.nb)]
        elif b["kind"] == "kits":
            out = [((t, a, i), "a", 1, 0) for a in range(c) for t, m in (("rho", 1), ("cell", 2)) for i in range(m)]
        else:
            out = [(("turn", 0, i), "a", A.kz, 0) for i in range(A.nb)] * (b["kind"] in ("turns", "named turns")) + [(("a", 0, i), "a", 1, 0) for i in range(2 + (b["kind"] != "named turns"))] * (b["kind"] != "turns")
        return out + [(("beta", 0, 0), "a", 1, 0), (("mus", 0, 0), "a", 1, 0)]

    def row(A, slots, equal, j):
        w = lag(tuple(-i for i in range(slots)) + tuple(range(1, A.f + 1)), j)
        return [sum(w[:slots]) % PRIME] + w[slots:] if equal else w

    @functools.lru_cache(None)
    def solve(A, slots, equal, info):
        """The basis from the points of an information set."""
        M = [A.row(slots, equal, j) + [int(i == t) for t in range(len(info))] for i, j in enumerate(info)]
        for c in range(len(info)):
            p = next(r for r in range(c, len(info)) if M[r][c])
            M[c], M[p] = M[p], M[c]
            M[c] = [x * pow(M[c][c], -1, PRIME) % PRIME for x in M[c]]
            for r in range(len(info)):
                if r != c:
                    M[r] = [(x - M[r][c] * y) % PRIME for x, y in zip(M[r], M[c])]
        return [r[len(info):] for r in M]

    def turn(A, b, i):
        L = b["L"]
        return [L[(i + b["rid"][0] + t) % len(L)] for t in range(len(L))]

    def deal(A, p, b):
        """Lists of the words that p deals, in the parts that it holds."""
        out, b["word"] = {}, {}
        for i, (name, part, slots, equal) in enumerate(A.wires(b)):
            order = A.turn(b, i)
            if p.j in order[:A.f + 1] and part in b["sub"]:
                dim, rest = A.f + (1 if equal else slots), [l for l in order if l != p.j]
                st = {l: A.net.stream(b["sub"][part][l], 1, "deal", b["tag"], name, p.j, l)[0] for l in rest}
                base = [comb(r, [st[l] for l in rest[:dim]]) for r in A.solve(slots, equal, tuple(rest[:dim]))]
                b["word"][name] = comb(A.row(slots, equal, p.j), base)
                out.update({(name, l): st[l] - comb(A.row(slots, equal, l), base) for l in rest[dim:]})
                if not p.shadow:
                    A.net.words.setdefault((b["rid"], name), {})[p.j] = base
        return out

    def slices(A, b, lists):
        return {j: {name: Lin(-sum(A.net.val(x.get((name, j), 0)) for x in lists.values())) for name, *_ in A.wires(b)} for j in b["L"]}

    def take(A, p, b, slices):
        w = b["w"] = {}
        b.pop(("before", 1), None), b.pop(("before", 2), None)
        for i, (name, part, slots, equal) in enumerate(A.wires(b)):
            if part in b["sub"]:
                x = slices[name] + sum((b["word"][name] if d == p.j else A.net.stream(b["sub"][part][d], 1, "deal", b["tag"], name, d, p.j)[0] for d in A.turn(b, i)[:A.f + 1]), Lin())
                x = Lin(A.net.val(x)) if p.shadow else A.net.point((b["rid"], name), A.f + (1 if equal else slots), A.row(slots, equal, p.j), x)
                w.setdefault(name[:2], []).append(x)
                if not p.shadow:
                    A.truth.setdefault((b["rid"], name), {})[p.j] = A.net.val(x)

    def slot(A, b, name, s=0): return A.net.basis[b["rid"], name][s]
    def places(A, b): return dict(attempts=2, loaded=2, kits=1, turns=1).get(b["kind"], int(b["kind"] == "named turns"))
    def values(A, b, n): return 2 * b["count"] if b["kind"] == "kits" else 2 if n == 1 else b["count"]

    def place(A, p, b, n):
        """Terms of round n of the program, under pads from part a."""
        w, j, L, k = b["w"], p.j, b["L"], b["kap"]
        if "a" not in b["sub"] or b["kind"] == "kits":
            return []
        src = p.key(b)["s"] if b["kind"] in ("loaded", "turns") else w["a", 0]
        if n == 1:
            mask = [w["turn", 0][i // A.kz] * A.W(L, j, i % A.kz) if "turns" in b["kind"] else w["load", 0][i] * A.W(L, j) for i in (0, 1)]
            t = [src[i] * A.W(L, j) - mask[i] for i in (0, 1)]
        else:
            t = [sum((A.net.times(w["load", 0][i], w["x", a][i // k]) * A.W(L, j, i % k) for i in (0, 1)), Lin()) + (w["r", a][0] - w["u", a][0]) * A.W(L, j) for a in range(b["count"])]
        if not p.shadow:
            A.truth.setdefault((b["rid"], n), {})[j] = A.enc(t)
        return A.add("", [t, A.pads(j, b["sub"]["a"], len(t), b["tag"], n, b["g"])])

    def reply(A, b, n, sent):
        """The true reply. For kits the ideal program gives the bits (0, 1) or (1, 1), or a pair that the play names."""
        if b["kind"] == "kits":
            out = [Lin((b["bits"][a][i] if isinstance(b["bits"][a], tuple) else i or b["bits"][a]) - A.net.val(A.slot(b, ("cell", a, i)))) for a in range(b["count"]) for i in (0, 1)]
            A.net.bits += [A.slot(b, ("cell", a, i)) for a in range(b["count"]) for i in (0, 1)]
            A.truth[b["rid"], n] = {0: A.enc(out)}
            return out
        return A.flat(A.add("", sent.values()))

    def error(A, b):
        """Zero exactly if all replies are true and all tested wires fit."""
        ok = all([sum(t) % PRIME for t in zip(*A.truth[b["rid"], n].values())] == e for n, e in b.get("replies", {}).items())
        for name, part, slots, equal in A.wires(b):
            pts = A.truth[b["rid"], name]
            who = tuple(pts)[:A.f + (1 if equal else slots)]
            base = [sum(x * pts[l] for x, l in zip(r, who)) for r in A.solve(slots, equal, who)]
            ok = ok and (name[0] in ("mu", "bmu") or all(sum(x * y for x, y in zip(A.row(slots, equal, l), base)) % PRIME == pts[l] for l in pts))
        return 0 if ok else 1 + num("error", b["g"]) % 999

    def sel(A, s, j): return lag(tuple(-i for i in range(A.kz)), j)[s]

    def absorb(A, p, b, n, e):
        w = b["w"]
        b.setdefault("replies", {})[n] = A.enc(e)
        if "a" not in b["sub"]:
            return
        w.update(b.setdefault(("before", n), dict(w)))
        if b["kind"] == "kits":
            for a in range(b["count"]):
                w["cell", a] = A.add("", [w["cell", a], e[2 * a:2 * a + 2]])
        elif "turns" in b["kind"]:
            w["turn", 0] = A.shift(w["turn", 0], e, p.j)
        elif n == 1:
            w["load", 0] = A.add("", [w["load", 0], e])
        else:
            for a in range(b["count"]):
                w["u", a] = [w["u", a][0] + e[a]]

    def shift(A, turn, e, j): return [x + sum((e[i * A.kz + s] * A.sel(s, j) for s in range(A.kz)), Lin()) for i, x in enumerate(turn)]
    def mulist(A, p, b): return [x + sum((b["w"]["mu", a][i] * num("form", b["g"], a, i) for a in range(b["count"])), Lin()) for i, x in enumerate(b["w"]["bmu", 0])]
    def blind(A, p, b): return A.add("", [[(b["w"]["beta", 0][0] * A.error(b) - b["w"]["mus", 0][0]) * A.W(b["L"], p.j)], A.pads(p.j, b["sub"]["a"], 1, b["tag"], "blind", b["g"])])
    def bare(A, b, a): return dict(x=b["w"]["x", a % b["count"]], mu=b["w"]["mu", a % b["count"]])

    def commit(A, j, b, a, pts, seed, term):
        L, noise = b["L"], A.net.stream(seed, 2, "noise")
        y = [pts["x"][0] * A.W(L, j) + noise[0], noise[1]]
        A.truth.setdefault((b["gn"], a), {}).setdefault(j, y)
        return A.add("", [[y[i] - pts["mu"][i // A.kz] * A.W(L, j, i % A.kz) for i in (0, 1)], A.pads(j, term, 2, "commit", b["gn"])])

    def members(A, b, a): return b["L"]
    def diff(A, p, b): return [x - y for x, y in zip(p.key(b)["s"] + p.key(b)["gam"], b["w"]["a", 0])]

    def row_u(A, b, a, j, e, who): return sum((b["w"]["x", a][i // b["kap"]] * (A.net.val(e[i]) * A.W(who, j, i % b["kap"])) for i in (0, 1)), Lin()) - b["w"]["r", a][0] * A.W(who, j)
    def round2(A, p, b, who): return A.add("", [[A.row_u(b, a, p.j, b["e"], who) for a in b["live"]], A.pads(p.j, {l: k for l, k in b["sub"]["x"].items() if l in who}, len(b["live"]), b["tag"], "e_u", b["g"])])

    def round3(A, p, b, g, rows):
        j, L, wt = p.j, b["L"], lambda i: num("rows", g, i) * A.W(b["L"], p.j)
        X = sum(((A.row_u(b, a, j, b["e"], L) * pow(A.W(L, j), -1, PRIME) - x) * wt(i) for i, (a, x) in enumerate(zip(b["live"], b["eu"])) if rows[0]), Lin())
        X = X + sum(((d - e) * wt(-1 - i) for i, (d, e) in enumerate(zip(b["diff"], b["e"])) if rows[1]), Lin())
        return A.add("", [[A.net.times(b["w"]["beta2", 0][0], X) - b["w"]["mu2", 0][0] * A.W(L, j)], A.pads(j, b["sub"]["x"], 1, b["tag"], "blind 2", b["g"])])

    def attempt(A, b, a, eu): return dict(u=[b["w"]["u", a][0] + eu], **{t: b["w"][t, a] for t in ("mu", "coin", "short", "blind")})
    def kit(A, b, a): return dict(rho=b["w"]["rho", a], cell=b["w"]["cell", a])

    def commitment(A, b, a, sent):
        """The sums e, and an ideal commitment to the response y."""
        e = A.flat(A.add("", sent.values()))
        y = [A.slot(b, ("mu", a, i // A.kz), i % A.kz) + e[i] for i in (0, 1)]
        if A.same(y, A.add("", A.truth[b["gn"], a].values())):      # a bent commitment never verifies
            A.truth[H("w", A.enc(y))] = y
        return e, H("w", A.enc(y))

    # ---- after the message
    def mu(A, pk, msg): return H("mu", pk, msg)
    def star(A, x): return A.size(x, 1)
    def pick(A, pk, mu, w, star, d1):
        c = H("pick", pk, mu, w, A.enc(star), d1)
        return None if c[0] < A.none else (c, c[:2])
    def c(A, ct): return 1 + num("c", ct) % (PRIME - 1)
    def key(A, own, *label): return A.net.stream(own, 1, *label)
    def under(A, key, n, *label):
        """The stream of Hash on a key. It opens once the key is known."""
        kb = H(*label, A.enc(key))
        A.net.opens.append((key[0], kb))
        return A.net.stream(kb, n, "under")
    def wrap(A, ring, x, key, *label, sign=1): return A.add(ring, [x, [y * sign for y in A.under(key, len(x), *label)]])
    def number(A, att, kit, key, c): return [kit["rho"][0] + att["u"][0] * c + key["gam"][0] * (c * c)]
    def response(A, att, turns, c): return [m + t * c for m, t in zip(att["mu"], turns)]
    def cell(A, kit, P): return [kit["cell"][int(A.zero(P[0]))]]
    def m1(A, j, S, coin, sub, *label): return A.add("", [[coin[0] * A.W(S, j)], A.pads(j, sub, 1, *label)])
    def sums(A, j, S, blind, gap, key, sub, *label):
        t = A.add("", [[A.net.times(x, gap) * A.W(S, j) for x in blind], A.pads(j, sub, len(S), *label)])
        return [[x + key[0] if l == j else x] for l, x in zip(S, t)]
    def gap(A, coin, star): return coin[0] - sum(star, Lin())
    def miss(A, b): return 1 - b[0]
    def refusal(A, j, S, short, b, sub, *label): return A.add("", [[A.net.times(short[0], b[0]) * A.W(S, j)], A.pads(j, sub, 1, *label)])
    def link(A, x, key, d, sign=1): return [x[0] + A.net.stream(key, 1, "link", d)[0] * sign]
    def poly(A, ring, S, pts): return [A.flat(A.at(ring, pts, x)) for x in [0] + list(S)[:A.f]]
    def on(A, ring, S, P, j): return A.at(ring, dict(zip([0] + list(S) + [l for l in range(1, A.N + 1) if l not in S], P)), j)
    def trace(A, P): return A.enc(P[0])
    def bit(A, b): return [Lin(b)]
    def rows(A, ring, P): return isinstance(P, list) and all(A.size(x, 1) for x in P)
    def fits(A, ring, pts, deg):
        who = list(pts)
        return all(A.same(A.at(ring, {l: pts[l] for l in who[:deg + 1]}, j), pts[j]) for j in who[deg + 1:])

    def sets(A, ring, pts, deg, need):
        """All largest sets of need or more parties whose points fit."""
        out = []
        for who in combinations(pts, deg + 1):
            at = [j for j in pts if j in who or A.same(A.at(ring, {l: pts[l] for l in who}, j), pts[j])]
            out += [at] * (len(at) >= need and at not in out)
        return out

    def finish(A, pk, msg, mu, w, e, pick, Z):
        """An ideal verifier: it accepts the true response only."""
        z = [A.at("Z", Z, -(i % A.kz))[i // A.kz] + e[i] for i in (0, 1)]
        return w in A.truth and A.same(z, [y + s * A.c(pick[0]) for y, s in zip(A.truth[w], A.s)]) and (pick[0], A.enc(z))
