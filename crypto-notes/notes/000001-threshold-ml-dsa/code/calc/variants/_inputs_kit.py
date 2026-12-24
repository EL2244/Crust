"""Parts that the toys on tables of inputs share (specs/definitions.md, "Tables of inputs").

A party is an object whose steps take messages. A message is a dict of plain values that is copied on the way, so no step reads the state of another party.
Each test that a play drops has a name, and a toy may make further tests with none. A net holds the names that are dropped, what the adversary knows, and the ideal parts (hashes, KEM, signatures).
Values may be linear forms over a small field, with one variable for each value that a stream gives. The rank of the view then decides whether the key shows.
controls() runs each play under all rules, where it must fail, and with the rules of its row dropped, where at least one play of the row must work, or none if the row is idle.
"""
import functools
import hashlib

import numpy as np

PRIME = 32003


class Lin:
    """A linear form modulo PRIME. The variable 0 is the constant 1."""

    __slots__ = ("c",)

    def __init__(a, c=0): a.c = {k: v % PRIME for k, v in (c if isinstance(c, dict) else {0: int(c)}).items() if v % PRIME}
    def __add__(a, b):
        if isinstance(b, np.ndarray):
            return NotImplemented
        b = b.c if isinstance(b, Lin) else {0: int(b)}
        return Lin({k: a.c.get(k, 0) + b.get(k, 0) for k in a.c.keys() | b.keys()})
    def __mul__(a, t): return NotImplemented if isinstance(t, np.ndarray) else Lin({k: v * int(t) for k, v in a.c.items()})
    def __neg__(a): return a * -1
    def __sub__(a, b): return a + -b
    def __rsub__(a, b): return -a + b
    def __mod__(a, m): return a
    def __eq__(a, b): return a.c == (b if isinstance(b, Lin) else Lin(b)).c
    def __hash__(a): return hash(tuple(sorted(a.c.items())))
    def __repr__(a): return "Lin(%r)" % sorted(a.c.items())
    __radd__, __rmul__ = __add__, __mul__


def wire(x):
    """A copy of a message. Only plain values travel."""
    if isinstance(x, np.ndarray):
        return np.array([wire(y) for y in x.flat], object).reshape(x.shape) if x.dtype == object else x.copy()
    if isinstance(x, dict):
        return {wire(k): wire(v) for k, v in x.items()}
    if isinstance(x, (list, tuple, set, frozenset)):
        return type(x)(wire(y) for y in x)
    if isinstance(x, Lin):
        return Lin(x.c)
    if x is None or isinstance(x, (bool, int, float, str, bytes, np.integer)):
        return x
    raise TypeError("not a message: %r" % type(x))


def plain(x):
    if isinstance(x, np.ndarray):
        return (x.shape, [plain(y) for y in x.flat] if x.dtype == object else hashlib.sha256(x.astype(np.int64).tobytes()).digest())
    if isinstance(x, dict):
        return sorted(((plain(k), plain(v)) for k, v in x.items()), key=repr)
    if isinstance(x, (set, frozenset)):
        return sorted((plain(y) for y in x), key=repr)
    return [plain(y) for y in x] if isinstance(x, (list, tuple)) else int(x) if isinstance(x, np.integer) else x


def flow(n, *a): return hashlib.shake_256(repr(plain(a)).encode()).digest(n)
def H(*a): return flow(32, "H", *a)
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b, strict=True))
def rising(xs): return all(a < b for a, b in zip(xs, xs[1:]))


class Refused(Exception):
    """A step refuses its message. The argument names the test."""


class Net:
    """The rules that are dropped, the view of the adversary and the ideal parts."""

    def __init__(n, seed=0, drop=()):
        n.rng, n.drop, n.met, n.refused = np.random.default_rng(seed), set(drop), set(), []
        n.known, n.follows, n.forms, n.var, n.keyvars, n.kem, n.sks = set(), [], [], {}, [], {}, {}

    def tell(n, *keys): n.known.update(keys)
    def rule(n, parents, child): n.follows.append((tuple(parents), child))

    def F(n, key, *label, size=32):
        """A derived key, which the adversary knows once it knows the key above."""
        out = flow(size, "F", key, label)
        n.rule((key,), out)
        return out

    def stream(n, key, count, *label):
        """Forms for the values that a key gives under a label. They are hidden while the key is."""
        at = lambda i: n.var.setdefault((key, repr(plain(label)), i), len(n.var) + len(n.keyvars) + 1)
        return np.array([Lin({at(i): 1}) for i in range(count)], object)

    def secret(n, count):
        """Forms for values of the signing key."""
        out = []
        for _ in range(count):
            n.keyvars.append(len(n.var) + len(n.keyvars) + 1)
            out.append(Lin({n.keyvars[-1]: 1}))
        return np.array(out, object)

    def show(n, x):
        """The adversary sees this message: its forms, and its byte strings as keys."""
        if isinstance(x, Lin):
            n.forms.append(x)
        elif isinstance(x, bytes):
            n.known.add(x)
        elif isinstance(x, dict):
            n.show(list(x.values()))
        elif isinstance(x, (list, tuple, set, frozenset)) or isinstance(x, np.ndarray) and x.dtype == object:
            for y in x.flat if isinstance(x, np.ndarray) else x:
                n.show(y)
        return x

    def close(n):
        more = True
        while more:
            new = [c for ps, c in n.follows if c not in n.known and all(p in n.known for p in ps)]
            n.known.update(new)
            more = bool(new)
        return n.known

    def fixes(n):
        """The number of independent sums on the key that the view fixes."""
        known = n.close()
        hidden, key, pivots, found = {v for (k, _, _), v in n.var.items() if k not in known}, set(n.keyvars), {}, 0
        for form in n.forms:
            r = {k: v for k, v in form.c.items() if k in hidden or k in key}
            while r:
                lead = max(r, key=lambda k: (k in hidden, k))
                if lead not in pivots:
                    inv = pow(r[lead], -1, PRIME)
                    pivots[lead] = {k: v * inv % PRIME for k, v in r.items()}
                    found += lead in key
                    break
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        return found

    def pair(n, kind):
        """A secret key and its public key, for kind "kem" or "sig"."""
        sk = n.rng.bytes(32)
        n.sks[flow(32, kind, sk)] = sk
        return sk, flow(32, kind, sk)

    def encaps(n, ek, coins):
        ct, ss = flow(32, "ct", ek, coins), flow(32, "ss", ek, coins)
        n.kem[ek, ct] = ss
        n.rule((coins,), ss)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), ss)
        return ct, ss

    def decaps(n, dk, ct): return n.kem.get((flow(32, "kem", dk), ct)) or n.F(dk, "reject", ct)
    def sign(n, sk, *m): return flow(32, "signed", sk, m)
    def valid(n, vk, sig, *m): return vk in n.sks and sig == n.sign(n.sks[vk], *m)


class Party:
    def __init__(s, net, name, corrupt=False): s.net, s.name, s.corrupt = net, name, corrupt

    def fresh(s, size=32):
        x = s.net.rng.bytes(size)
        if s.corrupt:
            s.net.tell(x)
        return x

    def keeps(s, rule):
        """False if the party is corrupt or the rule is dropped. It also serves rules that change how a value is formed."""
        s.net.met.add(rule)
        return not s.corrupt and rule not in s.net.drop

    def need(s, **tests):
        """Tests in order. A test is a truth value, or a function that is called when its turn comes."""
        for rule, t in tests.items():
            if s.keeps(rule.replace("_", " ")) and not (t() if callable(t) else t):
                raise Refused(rule.replace("_", " "))


def step(*fields):
    """Marks a method as a step on one message with exactly these fields. A field that ends in ? may be left out, and is most often a copy that the party drops while it keeps the rule which forms it. A refusal gives None."""
    must, may = {f for f in fields if not f.endswith("?")}, {f.rstrip("?") for f in fields}

    def mark(f):
        @functools.wraps(f)
        def run(s, **msg):
            try:
                msg = wire(msg)
                if not must <= msg.keys() <= may:
                    raise Refused("fields")
                return wire(f(s, **msg))
            except Refused as e:
                s.net.refused.append((s.name, f.__name__, e.args[0]))
        return run
    return mark


def controls(check, table, idle=(), honest=(), make=Net):
    """table and idle hold rows (rules, text, plays). rules is a name, or names joined by ", ". A play takes a net and gives True if the move worked.
    A row of table passes if no play works under all rules and one works with the rules dropped. A row of idle passes if none works in either case.
    honest holds runs under all rules, which must give True. Last, each name that the runs have met must stand in some row. A test with no name is not counted."""
    met, named = set(), set()

    def run(play, seed, drop):
        n = make(seed, drop)
        out = bool(play(n))
        met.update(n.met)
        return out, {r for _, _, r in n.refused}

    check("honest runs end well: %d" % len(honest), all(run(p, i, ())[0] for i, p in enumerate(honest)))
    for rows, wanted in ((table, True), (idle, False)):
        for rules, text, plays in rows:
            drop = rules.split(", ")
            named.update(drop)
            kept, gone = [run(p, i, ()) for i, p in enumerate(plays)], [run(p, i, drop)[0] for i, p in enumerate(plays)]
            under, by = sum(o for o, _ in kept), sum(bool(r & set(drop)) for _, r in kept)
            if wanted:
                check("%s: %d of %d, and %d under the rule, which refused in %d" % (text, sum(gone), len(plays), under, by), under == 0 and any(gone))
            else:
                check("no play found without %s: %d of %d" % (text, sum(gone), len(plays)), under == 0 and not any(gone))
    check("each rule of the code stands in a row, and each row names a rule of the code%s" % "".join(" [%s]" % r for r in sorted(met ^ named)), met == named)
