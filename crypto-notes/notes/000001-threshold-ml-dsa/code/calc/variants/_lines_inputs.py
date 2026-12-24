"""Parts and parties for large_lines_inputs.py: the printed codes, chains, ranges, and holders that make the tests of Tables A and B in proofs/large-lines.md.

A residue is a linear form with one variable for each number, and each variable has a value. Dealing, gates, ties and openings are one ideal box,
which runs the program that all honest holders have formed. need() is a test, which a cheater skips. forms() is a rule on how a value is formed, which all drop together.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor

import numpy as np

import _inputs_kit as kit
from _circulant_parts import challenge, gamma, larger, number
from _inputs_kit import H, Lin, Net, Party, Refused, step

Q, P = 8380417, 1021
lines = lambda M, r, e, inner=None: ("lines", M, tuple(r), tuple(e), inner)
ones, times, FOUR = (lambda M: ("ones", M)), (lambda a, b: ("times", a, b)), ("four", 4)
C8, C10, C11, C16 = lines(25, [11], [1, 3, 17]), lines(25, [23], [1, 20, 14, 24]), lines(25, [11, 13], [1, 10, 7]), lines(48, [8], [5, 22, 31, 26, 1])
C23, C33, INNER = lines(64, [49, 54], [62, 37, 38, 9]), lines(97, [27, 60, 84], [1, 43, 26, 94]), lines(25, [7], [1, 8, 3], 22)
PRINTED = {C8: 8, lines(25, [9], [1, 18, 21, 3]): 9, C10: 10, C11: 11, lines(32, [6], [17, 25, 3, 25]): 11, lines(32, [4, 23], [1, 3, 15]): 13, C16: 16, C23: 23, C33: 33, INNER: 11,
           lines(27, [14], [16, 25, 17, 11]): 11, lines(44, [32], [13, 39, 3, 43, 5]): 16, lines(52, [2, 26], [23, 25, 42, 22]): 21,
           FOUR: 2, times(ones(2), C8): 17, times(FOUR, INNER): 35, times(ones(2), C10): 21, times(ones(2), C16): 33}
dealers = lambda c: dealers(c[1]) * dealers(c[2]) if c[0] == "times" else c[1]
vectors = lambda c: vectors(c[2]) if c[0] == "times" else 1 + len(c[2]) if c[0] == "lines" else 1
words = lambda c: len(c[2]) + (c[4] is not None)
adders = lambda c: 1 + adders(c[2]) if c[0] == "times" else len(c[3]) + (words(c) > 1) if c[0] == "lines" else 1


def run(c, x, w, cut, neg, last=0, first=0):
    """The chain. x(v, b) is vector v on b digits, w the width of each adder, cut(s, a, b) moves a sum to b digits and reduces it, neg(s, b) is a complement."""
    if c[0] == "ones": return cut(x(0, w[0]).sum(-1, keepdims=True) + last + first, w[0], w[0])
    if c[0] == "four": y = x(0, w[0]); return cut(np.stack([y[..., 0] + y[..., 2] + y[..., 3], y[..., 1] + y[..., 2] + neg(y[..., 3], w[0])], -1) + last + first, w[0], w[0])
    if c[0] == "times":
        M1, M2 = dealers(c[1]), dealers(c[2])
        part = [run(c[1], lambda _, b: np.swapaxes(x(v, b).reshape(x(v, b).shape[:-1] + (M1, M2)), -1, -2), w[:1], cut, neg) for v in range(vectors(c))]
        return cut(np.concatenate([run(c[2], lambda v, b: cut(part[v][..., a], w[0], b), w[1:], cut, neg) for a in range(part[0].shape[-1])], -1) + last + first, w[-1], w[-1])
    _, M, r, e, inner = c
    s, at = sum(np.roll(x(1 + i, w[0]), t, -1) for i, t in enumerate(r)) + (0 if inner is None else np.roll(x(0, w[0]), inner, -1)) + first, w[0]
    for l, t in enumerate(e):
        b = w[l + (words(c) > 1)]; s, at = cut(s, at, b), b
        s = s + np.roll(s, t, -1)
    return cut(s + x(0, at) + last, at, at)


@lru_cache(None)
def shape(c):
    """E, with the column v M' + j for entry j of vector v, and the number of complements that each line reads."""
    M, A, same = dealers(c), adders(c), lambda s, a, b: s
    unit = np.eye(vectors(c) * M, dtype=np.int64)
    E = run(c, lambda v, b: unit[:, v * M:(v + 1) * M], [0] * A, same, lambda s, b: -s).T
    return E, -run(c, lambda v, b: np.zeros(M, np.int64), [0] * A, same, lambda s, b: -s - 1)


def absorbing(c, forms):
    """The columns that take Delta. With a rule on x1 or x2 dropped, the other of the two takes it."""
    if c[0] == "times": return [j // dealers(c[2]) * dealers(c) + i * dealers(c[2]) + j % dealers(c[2]) for i in absorbing(c[1], forms) for j in absorbing(c[2], forms)]
    if c[0] != "lines": return {"ones": [0], "four": [0, 1]}[c[0]]
    v = int(not forms("x1 absorbs") if c[4] is None else forms("x2 absorbs"))
    return list(range(c[1] * v, c[1] * (v + 1)))


@lru_cache(None)
def inverse(c, cols, m):
    """The inverse of these columns of E modulo m, or None."""
    A = [[int(v) % m for v in row] + [int(i == j) for j in range(len(cols))] for i, row in enumerate(shape(c)[0][:, list(cols)])]
    for i in range(len(A)):
        at = next((k for k in range(i, len(A)) if A[k][i] % m), None)
        if at is None: return None
        A[i], A[at] = A[at], A[i]
        t = pow(A[i][i], -1, m); A[i] = [v * t % m for v in A[i]]
        A = [row if k == i or not row[i] else [(v - row[i] * u) % m for v, u in zip(row, A[i])] for k, row in enumerate(A)]
    return np.array([row[len(A):] for row in A], dtype=object)


def lemma3(inner, weight, first, factors):
    g, at = inner * Fraction(2) ** (23 - first), first
    for b in factors: g, at = 2 * (g + Fraction(Q, 2 ** b) - Fraction(Q, 2 ** at)), b
    return weight, ceil(g + Fraction(2) ** (23 - at) - Fraction(Q, 2 ** at))


def on_cores(pos, minus, nc, b): return ceil(pos + minus * Fraction(2) ** (23 - b) - nc * Fraction(Q, 2 ** b)), ceil(pos * Fraction(2) ** (23 - b) + minus + (nc - 1) * Fraction(Q, 2 ** b))
def index(B, a, b): return (a << b) + (B >> 23 - b if b <= 23 else B << b - 23)


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.num, n.seen, n.joined, n.owned, n.views, n.out, n.calls, n.shift = {0: 1}, set(), {}, {}, {}, {}, {}, {}

    def one(n, key, *label):
        at = (key, repr(label), 0)
        if at not in n.var:
            n.var[at] = len(n.var) + len(n.keyvars) + 1; n.num[n.var[at]] = number(8, "value", key, at[1]) % kit.PRIME
        return Lin({n.var[at]: 1})

    def val(n, x): return sum(n.num[k] * v for k, v in x.c.items()) % kit.PRIME
    def draw(n, top, count): return [int(v) for v in n.rng.integers(0, top, count)]
    def dither(n, rid, i, S, top): return sum(number(1, "dither", rid, i, j) % (1 << top) for j in S)
    def challenge(n, digest, count, tau): return challenge(digest, count, tau)
    def agreed(n, what, rid): got = {what.get((rid, j)) for j in n.honest}; return len(got) == 1 and None not in got

    def rows(n, rid):
        """The rows of the mixed source at the places, with the shifts that the adversary names. A place with no line holds zero."""
        G = n.joined[rid]
        return [Lin() if at is None else sum((n.owned[rid, at[0], col][0] * int(e) for col, e in enumerate(G["E"][at[1]]) if e), Lin()) + n.shift.get(i, 0) for i, at in enumerate(G["places"])]

    def gates(n, rid, view):
        """Claims, ties and adders on values. None if a claim or a tie fails."""
        G, m = n.joined[rid], kit.PRIME
        c, w, use, rows, M, out = G["code"], G["widths"], G["use"], n.rows(rid), dealers(G["code"]), []
        exact, top = use in ("digit", "key", "round"), 3 if use == "nonce" else 4
        u = [n.dither(rid, i, G["S"], top) for i in range(len(rows))]
        got, D = {}, n.calls["D", rid] if G["private"] else view["D"]      # under a private reply the tie reads the wire x itself
        if use == "plain" and D != n.calls["D", rid]: return None
        for g in sorted({at[0] for at in G["places"] if at}):
            raw = [n.owned[rid, g, col][1:] for col in range(G["E"].shape[1])]
            B, a = (np.array([x[i] for x in raw], dtype=object) for i in (0, 1))
            if not exact and any(y != -gamma(x) % (1 << top) for x, y in raw): return None
            here = [(i, at[1]) for i, at in enumerate(G["places"]) if at and at[0] == g]
            value = B if exact else np.array([gamma(x) for x in B], dtype=object)
            gaps = [(G["E"][l] @ value - n.val(rows[i]) - (D[i] - G["off"][l] if exact else 0)) % m for i, l in here]
            if any(gaps if G["ties"] else [sum(gaps) % m]): return None      # with the rule dropped, one tie on the sum of the lines
            if exact:
                k = G["n"]; w = w or [k] * adders(c)
                T = run(c, lambda v, b: B[v * M:(v + 1) * M] >> k - b, w, lambda s, x, y: s >> x - y, lambda s, b: (1 << b) - 1 - s) << k - w[-1]
            else:
                bits = np.zeros(len(G["E"]), dtype=object)
                for i, l in here: bits[l] = u[i] * (use == "nonce")
                T = run(c, lambda v, b: np.array([index(x, y, b) for x, y in raw[v * M:(v + 1) * M]], dtype=object), w, lambda s, x, y: (s >> x - y if x >= y else s << y - x) % (1 << y + top),
                        lambda s, b: -s - 1, **({"last": bits << w[-1]} if G["last"] else {"first": bits << w[0]}))
            got.update({i: int(T[l]) for i, l in here})
        for i, row in enumerate(rows):
            T, x = got.get(i, 0), n.val(row)
            if exact:
                k = G["n"]; d = (1 << k) - m
                T = T % (1 << k) + d * (T >> k) if G["folds"] == 2 else T
                out.append((T % m, T % (1 << k) + d * ((T >> k) + 1)))
            elif use == "nonce": out.append((x, u[i], T >> w[-1], 0))
            else:
                mid, J = G["middle"], view["J"][i]
                kept, (far, rest) = (T >> w[-1] - mid if w[-1] >= mid else T << mid - w[-1]), divmod(J, 1 << mid)
                move = 16 * view["D"][i] if use == "plain" else 16 * ((Q - 1) >> G["r"]) * (J << G["r"] - mid - 4)
                out.append(((x + move) % Q, u[i], (((kept + rest) >> mid) + u[i] + far) % 16, move))
        return out

    def passes(n, rid):
        if rid not in n.out and n.agreed(n.views, rid): n.out[rid] = n.gates(rid, n.calls["view", rid])
        return n.out.get(rid) is not None


class Holder(Party):
    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    @step("P")
    def take(s, P):
        """Table A."""
        c, f, use, w = P["code"], P["f"], P["use"], P["widths"]
        exact, at = use in ("digit", "key", "round"), [x for x in P["places"] if x]
        if use != "key" or s.keeps("tested in key generation"):
            s.need(printed=c[0] == "ones" or c in PRINTED, for_f=c[0] == "ones" or PRINTED.get(c, f) >= f, modulus=c[0] == "ones" or P["m"] in (Q, 1021), ones_past_f=c[0] != "ones" or c[1] > f,
                   size=dealers(c) <= P["N"], distinct_in_the_profile=all(len(set(t)) == len(t) for t in P["turns"]))
        s.need(one_line=len(at) == len(P["places"]), one_place=len(set(at)) == len(at) and all(0 <= x[1] for x in at))
        E, nc = shape(c)
        if exact:
            s.need(weight_bound=abs(E).sum(1).max() <= (127 if use == "key" else {1: 20, 2: 49}[P["folds"]]), no_inner_x1=not P["private"] or c[0] == "ones" or c[0] == "lines" and c[4] is None)
            s.ranges = None
        else:
            r2 = P["r2"] if s.forms("r2 of cores") or c[0] != "lines" else c[2][0]
            s.need(count_of_widths=len(w) == adders(c), at_most_23=max(w) <= 23, equal_widths=c[0] == "lines" or len(set(w)) == 1, not_rising=all(a >= b for a, b in zip(w, w[1:])),
                   last_width=use != "block" or w[-1] >= r2 - 4, b2_in_the_plain_form=use != "plain" or w[-1] >= P["b2"])
            if c[0] == "lines":
                inner = words(c) if s.forms("inner words") else len(c[2])
                skip = words(c) > 1 and s.forms("widths by adder")
                span = [lemma3(inner, 1 + inner * 2 ** len(c[3]), w[0], w[skip:skip + len(c[3])])] * len(E)
            else:
                span = [on_cores(int(row[row > 0].sum()), int(-row[row < 0].sum()), int(k) * s.forms("nc on adders"), w[0]) for row, k in zip(E, nc)]
            s.ranges = [(a + 16 * (use == "block"), z) for a, z in span] if s.forms("ranges formed") or P.get("ranges") is None else [P["ranges"]] * len(E)
            s.margin = (8 if use == "nonce" else 16) * P["tau"] * P["eta"] if s.forms("window formed") else P.get("margin", 0)
        s.P, s.kid, s.E = P, H(P), E if s.forms("E formed") or P.get("E") is None else P["E"]
        s.off = [int(k) * ((1 << P["n"]) - 1) * s.forms("off formed") for k in nc] if exact else None
        s.salt, s.batch, s.att = None, {}, {}
        return s.kid

    @step()
    def hello(s):
        s.salt = s.fresh()
        return s.salt

    @step("kid", "salts", "turn", "dealers?")
    def request(s, kid, salts, turn, **copy):
        P, c = s.P, s.P["code"]
        if kid != s.kid or len(salts) != P["N"] or salts[s.name] != s.salt or not 0 <= turn < P["N"]: raise Refused("base")
        groups = sorted({at[0] for at in P["places"] if at})
        who = {g: [(j + turn) % P["N"] for j in P["turns"][g % len(P["turns"])]] for g in groups}
        if "dealers" in copy and not s.forms("dealers formed"): who = {g: copy["dealers"] for g in groups}
        s.need(distinct_at_the_request=all(len(set(x)) == len(x) for x in who.values()))
        rid, s.salt, w = H("name", kid, salts, turn, copy), None, P["widths"]
        exact = s.ranges is None
        w = (None if s.forms("all digits") else w) if exact else (w + w[-1:] * adders(c))[:adders(c)]
        G = dict(code=c, widths=w, use=P["use"], E=s.E, places=P["places"], who=who, S=P["S"], off=s.off, n=P.get("n"), folds=P.get("folds"), private=P.get("private"), r=P.get("r"), ties=s.forms("a tie for each line"),
                 middle=P.get("b2") if P["use"] == "plain" else P.get("r2", 4) - 4, last=P["use"] != "nonce" or s.forms("u in the last adder"))
        s.batch[rid] = dict(G=G, stage=0, own={})
        s.net.joined[rid], s.net.joined[rid, s.name] = G, H(G)
        return rid

    def at(s, rid, stage):
        x = s.batch.get(rid)
        if not x or x["stage"] != stage or not s.net.agreed(s.net.joined, rid):
            s.batch.pop(rid, None)
            raise Refused("base")
        x["stage"] += 1
        return x, x["G"]

    @step("rid")
    def deal(s, rid):
        """A residue for each number, from a key of its own for this batch, and on cores its bits."""
        x, G = s.at(rid, 0)
        key, M, n, pick = s.fresh(), dealers(G["code"]), s.net, getattr(s, "pick", None)
        for g, who in G["who"].items():
            for col in [col for col in range(G["E"].shape[1]) if who[col % M] == s.name]:
                xi = n.one(key, rid, g if s.forms("position names the group") else 0, col // M if s.forms("position names the vector") else 0, col % M)
                B = larger(n.val(xi))
                if pick and s.ranges: B = pick(B, G, col); xi = Lin(gamma(B))
                if s.corrupt and s.high and not s.ranges: xi = Lin((1 << G["n"]) - 1)      # the residue whose second name is the largest number
                x["own"][g, col] = xi
                n.owned[rid, g, col] = xi, B, -gamma(B) % (8 if G["use"] == "nonce" else 16)
        return True

    @step("rid", "D", "mine")
    def enter(s, rid, D, mine):
        """Exact lines. D is the public reply, or None, and mine holds the private replies to this dealer, by place."""
        x, G = s.at(rid, 1)
        c, m, M, n = G["code"], kit.PRIME, dealers(G["code"]), s.net
        if not all(0 <= v < m for v in list(D or []) + list(mine.values())) or D is not None and len(D) != len(G["places"]): raise Refused("base")
        cols = tuple(absorbing(c, s.forms) if D is not None else range(len(G["E"])))
        back = inverse(c, cols, m) if D is not None and s.forms("inverse") else np.eye(len(cols), dtype=object)
        if back is None: raise Refused("no inverse")
        for (g, col), xi in x["own"].items():
            want = np.zeros(len(G["E"]), dtype=object)
            for i, at in enumerate(G["places"]):
                if at and at[0] == g: want[at[1]] = (D[i] if D is not None else mine.get(i, 0)) - G["off"][at[1]]
            delta = back[cols.index(col)] @ want if col in cols else 0
            V = (n.val(xi) + delta) % m
            n.owned[rid, g, col] = xi, V + m * (s.corrupt and s.high and V + m < 1 << G["n"]), 0
        x["D"] = D
        return True

    @step("rid", "J", "D")
    def close(s, rid, J, D):
        x, G = s.at(rid, 1 + (s.ranges is None))
        k, use = len(G["places"]), G["use"]
        if use == "block" and not (len(J) == k and all(0 <= v < 16 << G["middle"] for v in J)) or use == "plain" and not (len(D) == k and all(0 <= v < Q for v in D)): raise Refused("base")
        if use == "plain": J = [(2 * (16 * d << G["middle"]) + Q) // (2 * Q) for d in D]
        x["view"] = dict(J=J, D=x.get("D", D))
        s.net.views[rid, s.name], s.net.calls["view", rid] = H(x["view"]), x["view"]
        return True

    @step("rid")
    def verdict(s, rid):
        x = s.batch.pop(rid, None)
        if not x or "view" not in x or not s.net.passes(rid): raise Refused("base")
        if s.ranges and s.name in x["G"]["S"]: s.att[rid] = dict(x, stage=0)
        return True

    def on(s, rid, stage):
        a = s.att.get(rid)
        if not a or a["stage"] != stage:
            s.att.pop(rid, None)
            raise Refused("base")
        a["stage"] += 1
        return a

    @step("rid", "message", "top")
    def low(s, rid, message, top):
        """Takes the top for an approved message, and calls for the opening under its challenge."""
        a = s.on(rid, 0)
        if len(top) != len(a["G"]["places"]) or not all(0 <= v < 16 for v in top): raise Refused("base")
        a["top"], a["c"] = top, s.net.challenge(H(rid, message, top), len(top), s.P["tau"])
        s.net.calls[("low", rid), s.name] = H(a["c"])
        return a["c"]

    def spans(s, G, copy): return [copy["ranges"] if "ranges" in copy and not s.forms("ranges from the profile") else s.ranges[at[1] if at else 0] for at in G["places"]]

    @step("rid", "psi", "ranges?")
    def release(s, rid, psi, **copy):
        """The window, then the check of all told values by the box."""
        a, n = s.on(rid, 1), s.net
        G, out = s.att.pop(rid)["G"], n.out[rid]
        k = 8 if G["use"] == "nonce" else 16
        spans = s.spans(G, copy)
        rest = [16 * d - Fraction(j * Q, 1 << G["middle"]) for d, j in zip(a["view"]["D"], a["view"]["J"])] if G["use"] == "plain" else [0] * len(psi)
        if len(psi) != len(spans) or not all(0 <= v < Q for v in psi): raise Refused("base")
        psi = [(v - floor(t)) % Q + floor(t) for v, t in zip(psi, rest)]
        if not all(t + z + s.margin <= v < t + Q - y - s.margin for v, t, (y, z) in zip(psi, rest, spans)): raise Refused("window")
        cs = k * a["c"] @ n.small
        if any((x - y - v) % Q or w1 != t for (x, _, w1, _), y, v, t in zip(out, cs, psi, a["top"])): raise Refused("base")
        for (x, U, w1, _), y, v in zip(out, cs, psi) if not s.corrupt else ():
            lift = (x + Q * ((U - x) % k) - Q * w1 + k // 2 * Q) % (k * Q) - k // 2 * Q
            n.seen.update({"released"} | ({"false lift"} if lift != v + y else set()))
        return True


class Group:
    """Holders 0 to N - 1 under one profile, and a coordinator that sees all messages."""

    def __init__(g, n, P, corrupt=(), pick=None, high=False):
        kit.PRIME = P.get("m", Q)
        g.n, g.P, g.p, n.honest = n, P, [Holder(n, j, j in corrupt) for j in range(P["N"])], [j for j in range(P["N"]) if j not in corrupt]
        for j in corrupt: g.p[j].pick, g.p[j].high = pick, high
        n.key = n.secret(len(P["places"])); n.small = n.rng.integers(-P["eta"], P["eta"] + 1, len(n.key))
        for x, v in zip(n.key, n.small): n.num[next(iter(x.c))] = int(v) % kit.PRIME
        g.kid = [x.take(P=P) for x in g.p]

    def all(g, name, among=None, **m):
        out = [g.n.show(getattr(g.p[j], name)(**{k: v(j) if callable(v) else v for k, v in m.items()})) for j in (among or range(len(g.p)))]
        return None if any(x is None for x in out) else out

    def batch(g, turn=0, J=None, secret=None, **copy):
        """One batch. On exact lines secret holds the values x, as forms. Gives the name if all pass."""
        n, P, k = g.n, g.P, len(g.P["places"])
        if None in g.kid: return None
        salts = [x.hello() for x in g.p]
        rid = g.all("request", kid=g.kid[0], salts=salts, turn=turn, **copy)
        if not rid or not g.all("deal", rid=rid[0]): return None
        rid, D = rid[0], None
        if P["use"] in ("digit", "key", "round"):
            D = n.calls["D", rid] = [0] * k if secret is None else [n.val(n.show(x - y)) for x, y in zip(secret, n.rows(rid))]
            who, private = n.joined[rid]["who"], P["private"]
            if not g.all("enter", rid=rid, D=None if private else D, mine=lambda j: {i: D[i] for i, at in enumerate(P["places"]) if private and who[at[0]][at[1]] == j}): return None
        if P["use"] == "plain": D = n.calls["D", rid] = n.draw(Q, k)
        J = n.draw(1 << P["r2"], k) if P["use"] == "block" and J is None else J and [J(n) for _ in range(k)]
        return rid if g.all("close", rid=rid, J=J, D=D if P["use"] == "plain" else None) and g.all("verdict", rid=rid) else None

    def sign(g, rid, **copy):
        n, S = g.n, g.P["S"]
        c = g.all("low", S, rid=rid, message=b"m", top=[x[2] for x in n.out[rid]])
        if not c or len({n.calls[("low", rid), j] for j in S if j in n.honest}) != 1: return False
        k = 8 if g.P["use"] == "nonce" else 16
        psi = [n.val(n.show(row + x[3] - sum((s * int(k * e) for s, e in zip(n.key, ci) if e), Lin()))) for row, x, ci in zip(n.rows(rid), n.out[rid], c[0])]
        return bool(g.all("release", S, rid=rid, psi=psi, **copy))
