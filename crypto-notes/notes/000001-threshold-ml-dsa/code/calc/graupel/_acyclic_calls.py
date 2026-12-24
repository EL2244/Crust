"""Calls on ciphertexts, written as lines of text. A port of lean/Graupel/Statement/Circuit/Calls.lean with a key on each wire.

With one key the lines are those of code/graupel/fhe/vectors/circuit.txt. With a chain of keys each line names the key of its wire,
and each switch is named by its source, its payload and its target. Levels, special primes and digits of switches are fixed afterwards.
"""
import math
from dataclasses import dataclass, replace

P = 769
P4 = P**4
BASE = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401, 378273281, 1001566721, 268477441, 269660161,
        1002355201, 95208961, 94026241, 1000975361, 536166401, 537349121, 266506241, 19909121, 20697601, 21091841, 16360961, 21880321,
        14784001, 24640001, 24837121, 13009921, 47308801, 935925761, 931392001, 939079681, 939671041, 929420801]
inv = lambda u: pow(u, -1, P4)
ID = (1, 0, 0, 0)


def compose(*maps):
    e, a, b, c = ID
    for m in maps:
        e, a, b, c = e * m[0] % 512, (a + m[1]) % 4, (b + m[2]) % 6, (c + m[3]) % 10
    return e, a, b, c


rot = lambda i: (pow(5, i, 512), 0, 0, 0)
RS = [rot(1 << k) for k in range(7)] + [(511, 0, 0, 0), (1, 2, 0, 0)]
GOL = [(1, 0, 0, i) for i in range(10)]
Z2, Z4, FROB = (1, 0, 2, 0), (1, 0, 4, 0), (257, 2, 3, 5)


@dataclass(frozen=True)
class Ct:
    wire: int
    level: int
    factor: int
    e: int
    key: str = "sk"


@dataclass
class Call:
    out: int
    op: str
    ct: Ct
    at: int
    drop: int = 0
    ins: tuple = ()
    k: tuple = ()
    k0: object = 0
    pairs: tuple = ()
    rest: object = None
    keys: tuple = ()
    arg: object = None
    group: int = None
    part: str = "block"


def payload(by): return "id" if by == ID else "map:%d,%d,%d,%d" % by if isinstance(by, tuple) else by
def name(src, by, dst): return "%s.%s.%s" % (src, payload(by).replace("map:", "m").replace(",", "_").replace(":", "_"), dst)


class Build:
    """keys is None for the one cycle, where the caller names a key of the base, and else the order of the secret keys."""

    def __init__(s, primes, keys=None):
        s.q, s.order, s.n, s.calls, s.switch, s.part, s.marks = primes, keys, 0, [], {}, "block", {}

    def gone(s, l, d): return math.prod(s.q[l - d:l]) % P4

    def put(s, steps, op, ct, at, **kw):
        s.n += steps
        ct = replace(ct, wire=s.n - 1)
        s.calls.append(Call(ct.wire, op, ct, at, part=s.part, **kw))
        return ct

    def mark(s, what, ct):
        s.marks.setdefault(what, []).append(ct)
        return ct

    def sw(s, src, by, dst):
        n = name(src, by, dst)
        s.switch.setdefault(n, (src, payload(by), dst))
        return n

    def row(s, op, i, level, e, key): return s.mark(op, s.put(1, op, Ct(0, level, 1, e, key), level, arg=i))

    def lin(s, a, terms, k0=0):
        return s.put(2, "lin", replace(a, key=terms[0][0].key), a.level, ins=tuple(x.wire for x, _ in terms), k=tuple(k for _, k in terms), k0=k0)

    def truncate(s, a, l): return s.lin(replace(a, level=l), [(a, 1)])
    def add(s, a, b): return s.lin(replace(a, level=min(a.level, b.level)), [(a, 1), (b, 1)])
    def sub(s, a, b): return s.lin(replace(a, level=min(a.level, b.level)), [(a, 1), (b, -1)])

    def lincomb(s, t, k0, l, f, e, n):
        return s.lin(Ct(0, l, f, e), [(x, ("s", n, k * f * inv(x.factor) % P4)) for x, k in t], ("s", n, k0 * f % P4))

    def lower(s, a, l, d, key): return Ct(0, l - d, a.factor * inv(s.gone(l, d)) % P4, a.e, key)
    def cut(s, a, at): return s.truncate(a, at) if at and at < a.level else a

    def rescale(s, a, d, at=None):
        a = s.cut(a, at)
        return s.put(3, "rescale", s.lower(a, a.level, d, a.key), a.level, drop=d, ins=(a.wire,))

    def apply(s, a, m, to=None, d=0, at=None):
        """m is the name of a key of the base, or a map with the target to. The map ID is a carry. at cuts the level first."""
        a = s.cut(a, at)
        l = a.level
        key = m if s.order is None else s.sw(a.key, m, to)
        return s.put(3, "apply", s.lower(a, l, d, to or a.key), l, drop=d, ins=(a.wire,), keys=(key,))

    def carry(s, a, to, at=None, d=0): return a if a.key == to and not d else s.apply(a, ID, to, d, at)

    def mulsum(s, t, rest, l, f, e, n, d):
        """n is the name of a key of the base, or the target key."""
        if s.order is None:
            keys, to = (n,), "sk"
        else:
            to, parts, rank = n, [], s.order.index
            for a, b in t:
                lo, hi = sorted((a.key, b.key), key=rank)
                parts += [(lo, ID), (hi, ID), (lo, "sq" if lo == hi else "times:" + hi)]
            parts += [(rest.key, ID)] if rest else []
            keys = tuple(dict.fromkeys(s.sw(x, by, to) for x, by in parts if (x, by) != (to, ID)))
        return s.put(2 * len(t) + (6 if rest else 3), "mulsum", s.lower(Ct(0, l, f, e), l, d, to), l, drop=d,
                     pairs=tuple((a.wire, b.wire) for a, b in t), rest=rest and rest.wire, keys=keys)

    def mul(s, a, b, d, n="rk_mid"): return s.mulsum([(a, b)], None, min(a.level, b.level), a.factor * b.factor % P4, a.e, n, d)
    def widen(s, a):
        assert a.factor % P == 1
        return s.mark("wide", s.put(1, "widen", replace(a, factor=1, e=4), a.level, ins=(a.wire,)))

    def raise_(s, a): return s.put(2, "raise", replace(a, e=4), a.level, ins=(a.wire,))
    def absorb(s, a, i): return s.put(2, "absorb", a, a.level, ins=(a.wire,), arg=i)

    def shift(s, a, m, to=None):
        """On the special primes, with no division. In the chain a wire that lies under the target already is extended."""
        l = a.level
        keys = (() if m is None else (m,)) if s.order is None else () if (a.key, m) == (to, ID) else (s.sw(a.key, m, to),)
        return s.put(1, "shift", replace(a, level=l, key=to or a.key), l, ins=(a.wire,), keys=keys)

    def mixsum(s, a, terms, d=0):
        x = terms[0][0]
        return s.put(3, "mixsum", s.lower(a, x.level, d, x.key), x.level, drop=d, ins=tuple(y.wire for y, _ in terms), k=tuple(k for _, k in terms))

    def hoist(s, terms, to, d=0, at=None, memo=None):
        """The sum of k times the image of a under m, for terms (a, m, k), under the key to, with one division. memo shares shifts."""
        memo = {} if memo is None else memo
        l = at or min(a.level for a, _, _ in terms)
        got = []
        for a, m, k in terms:
            if a.wire not in memo:
                memo[a.wire] = s.cut(a, l)
            if (a.wire, m) not in memo:
                memo[a.wire, m] = s.shift(memo[a.wire], m, to)
            got.append((memo[a.wire, m], k))
        return s.mixsum(terms[0][0], got, d)

    def plain(s, op, a, arg): return s.put(1, op, a, a.level, ins=(a.wire,), arg=arg)


def constant(c):
    if isinstance(c, int) or isinstance(c, str):
        return str(c)
    j = lambda l: "/".join(map(str, l)) or "-"
    if c[0] == "s":
        return "s%d:%d" % c[1:]
    if c[0] == "spots":
        return "p%d:spots:%s" % (c[1], j(c[2]))
    if c[0] == "rows":
        return "p%d:rows:%s:%s:%d" % (c[1], j(c[2]), j(c[3]), c[4])
    if c[0] == "marks":
        return "p%d:marks:%s:%d" % (c[1], j("%d@%d" % x for x in c[2]), c[3])
    return {"d": "d%d.%d", "a": "a%d.%d.%d"}[c[0]] % c[1:]


def text(c, sp, keyed):
    j = lambda l: ",".join(map(str, l)) or "-"
    terms = "in=%s k=%s" % (j(c.ins), j(map(constant, c.k)))
    body = {"seed": lambda: "seed b=%d" % c.arg, "sbar": lambda: "sbar i=%d" % c.arg, "gamma": lambda: "gamma",
            "lin": lambda: "lin %s k0=%s" % (terms, constant(c.k0)),
            "apply": lambda: "apply in=%d key=%s" % (c.ins[0], c.keys[0]) + (" drop=%d" % c.drop if keyed else ""),
            "mulsum": lambda: "mulsum in=%s rest=%s key%s=%s drop=%d" % (j("%d*%d" % x for x in c.pairs), "-" if c.rest is None else c.rest,
                                                                         "s" if keyed else "", j(c.keys), c.drop),
            "rescale": lambda: "rescale in=%d drop=%d" % (c.ins[0], c.drop), "widen": lambda: "widen in=%d" % c.ins,
            "raise": lambda: "raise in=%d" % c.ins, "shift": lambda: "shift in=%d" % c.ins + "".join(" key=" + k for k in c.keys),
            "mixsum": lambda: "mixsum " + terms + (" drop=%d" % c.drop if keyed else ""),
            "absorb": lambda: "absorb in=%d i=%s" % (c.ins[0], c.arg), "dual": lambda: "dual in=%d w=%s gain=%d" % (c.ins[0], *c.arg),
            "power": lambda: "power in=%d s=%d" % (c.ins[0], c.arg), "root": lambda: "root in=%d s=%d" % (c.ins[0], c.arg),
            "fold": lambda: "fold in=%d m=%s" % (c.ins[0], j(c.arg))}[c.op]()
    return "%d %s lvl=%d sp=%s e=%d" % (c.out, body, c.ct.level, sp, c.ct.e) + (" under=" + c.ct.key if keyed else "")
