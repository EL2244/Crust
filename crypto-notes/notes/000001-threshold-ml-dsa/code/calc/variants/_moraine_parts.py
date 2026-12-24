"""Parts that the toys on forms of Moraine share: ideal signatures and proofs, a small digest with its trapdoor, and two-layer Moraine as the base.

A signature has twelve digits of four bits. Four are free, as most of z is, and eight are a tag under the secret key. Under the zero key anyone signs.
An ideal proof exists only for a statement and a witness that passed the tests of its relation, and the extractor reads this witness.
The digest has rank 1 over the integers modulo P. It shows how digits decode in a planted table, and says nothing on the hardness of LWE.
A toy names the rules that its tables print in World.open. A test of the base under such a name drops with the rule, and all others are firm: no play drops them.
"""
from _inputs_kit import *

P, B, NDIG, FREE, BF = 2 ** 31 - 1, 15, 12, 4, 1023
STEP, ZERO = P // (B + 1), bytes(32)


def num(n, *a): return int.from_bytes(flow(n, *a), "little")
def sign(sk, m, r=(3, 1, 4, 1)): return tuple(r) + tuple(num(4, "sig", sk, m, tuple(r)) >> 4 * i & 15 for i in range(NDIG - FREE))
def digits(X, top=B, count=NDIG): return isinstance(X, tuple) and len(X) == count and all(isinstance(x, int) and 0 <= x <= top for x in X)
def tr(pk): return H("tr", pk)
def address(pk): return num(4, "address", tr(pk)) % 1024


class World(Net):
    """The table of matrices with its plants, the ideal proofs and the log of the game."""
    open, e, block, blocks, cap = frozenset(), 1300000, 24, 2, 6

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.seed, n.K, n.plant, n.wit, n.honest, n.signed = seed, (-2, -1, 1, 2)[seed % 4], {}, {}, set(), set()
        n.sks[ZERO] = ZERO

    def again(n, plant):
        """The same game in another world. Its tests and refusals count in this one."""
        m = type(n)(n.seed, n.drop)
        m.plant, m.met, m.refused = plant, n.met, n.refused
        return m

    def err(n, label): return num(8, "E", n.seed, label) % (2 * n.e + 1) - n.e
    def mat(n, label):
        G, (a, b) = num(8, "G", n.seed, label) % P, n.plant.get(label, (0, 0))
        return (G + a) % P, (n.K * G + n.err(label) + b) % P

    def good(n, pk, m, X): return digits(X) and pk in n.sks and X == sign(n.sks[pk], m, X[:FREE])
    def proof(n, rel, stmt, wit):
        pi = H("proof", n.seed, rel, stmt, wit)
        n.wit[pi] = (rel, plain(stmt), wit)
        return pi
    def holds(n, rel, stmt, pi): return pi in n.wit and n.wit[pi][:2] == (rel, plain(stmt))
    def fresh(n, pairs): return [(pk, m) for pk, m in pairs or () if pk in n.honest and (pk, m) not in n.signed]

    def own(n, want=lambda pk: True):
        """A key pair of the attacker, drawn again until it has the wanted property."""
        while True:
            sk, pk = n.pair("sig")
            if want(pk):
                return sk, pk

    def pushed(n, labels, up=True):
        """Free digits that follow the signs of the errors, for a player that sees the trapdoor."""
        return [(B if (n.err(a) > 0) == up else 0,) * FREE for a in labels]


class Role(Party):
    def keeps(s, rule): return super().keeps(rule) if rule in s.net.open else not s.corrupt


class Signer(Role):
    """An honest key. The game logs each string that it signs."""
    def __init__(s, net, name):
        super().__init__(net, name)
        s.sk, s.pk = net.pair("sig")
        net.honest.add(s.pk)

    def put(s, m):
        s.net.signed.add((s.pk, m))
        return sign(s.sk, m, tuple(x & B for x in s.fresh(FREE)))

    @step("m")
    def sign(s, m): return s.put(m)


def sums(terms, width=NDIG): return tuple(tuple(sum(M[h] * X[g] for M, X in terms) % P for g in range(width)) for h in (0, 1))
def cut(Y): return tuple(tuple(y - (y & BF) for y in row) for row in Y), tuple(tuple(y & BF for y in row) for row in Y)
def opens(D, F, Y): return all((d + f - y) % P == 0 for r in zip(D, F, Y, strict=True) for d, f, y in zip(*r, strict=True))
def small(F, width=NDIG): return len(F) == 2 and all(digits(row, BF, width) for row in F)


def decode(n, D, mats):
    """The decoder of the two-layer proof, which centres digits and remainders."""
    mid, half = (B + 1) // 2, (BF + 1) // 2
    C = [[d + half - sum(M[h] for M in mats) * mid for d in D[h]] for h in (0, 1)]
    return tuple((y - n.K * x + STEP * mid + STEP // 2) % P // STEP for x, y in zip(*C))


def commit(salt, rows): return H("com", salt, rows)
def root(salt, coms): return H("top", salt, coms)
def ident(cm): return H("id", cm)


def build(n, places, salt, weights, label):
    """places maps an index to a key. Gives cm and the tables. An empty place has the zero key."""
    size = max(places) + 1
    rows = [[(places.get(i, ZERO), n.mat(label(places.get(i, ZERO), i, salt))) for i in range(b, b + n.block)] for b in range(0, size, n.block)]
    return dict(size=size, com=root(salt, [commit(salt, r) for r in rows]), salt=salt, weights=tuple(weights)), rows


def by_address(pk, i, salt): return address(pk)


class Registrar(Role):
    """Registration of two-layer Moraine."""
    label = staticmethod(by_address)

    @step("keys", "weights")
    def register(s, keys, weights):
        n = s.net
        s.need(size=0 < len(keys) <= n.block * n.blocks and len(weights) == len(keys), weights=all(w > 0 for w in weights),
               equal_keys=len(set(keys)) == len(keys), addresses=len({address(k) for k in keys}) == len(keys))
        cm, rows = build(n, dict(enumerate(keys)), s.fresh(), weights, s.label)
        return dict(id=ident(cm), cm=cm, rows=rows)


class Circuit(Role):
    """The relations. A step gives a proof if statement and witness pass."""

    @step("com", "salt", "offs", "msgs", "D", "rows", "X", "F")
    def inner(s, com, salt, offs, msgs, D, rows, X, F):
        s.need(opened=commit(salt, rows) == com, counts=len(offs) == len(msgs) == len(X) and rising(offs) and all(0 <= o < len(rows) for o in offs),
               valid=lambda: all(s.net.good(rows[o][0], m, x) for o, m, x in zip(offs, msgs, X)),
               remainders=small(F), digest=lambda: opens(D, F, sums([(rows[o][1], x) for o, x in zip(offs, X)])))
        return s.net.proof("inner", (com, salt, offs, msgs, D), (rows, X, F))

    @step("com", "salt", "sets", "coms", "parts")
    def outer(s, com, salt, sets, coms, parts):
        """sets holds triples (block, offsets, hash of messages), and parts triples (messages, digest, inner proof)."""
        s.need(path=root(salt, coms) == com, parts=len(sets) == len(parts) and all(0 <= b < len(coms) for b, _, _ in sets),
               message_hash=all(H("mh", ms) == mh for (_, _, mh), (ms, _, _) in zip(sets, parts)),
               inner_proofs=lambda: all(s.net.holds("inner", (coms[b], salt, offs, ms, D), pi) for (b, offs, _), (ms, D, pi) in zip(sets, parts)))
        return s.net.proof("outer", (com, salt, sets), (coms, parts))


def prove(n, reg, entries, circuit=Circuit):
    """An honest prover. entries holds lists of triples (index, message, signature), one list for each inner proof. Gives pair lists and an aggregate."""
    c, cm, rows = circuit(n, "circuit"), reg["cm"], reg["rows"]
    coms, sets, parts = [commit(cm["salt"], r) for r in rows], [], []
    for es in entries:
        b, offs, ms, X = es[0][0] // n.block, tuple(j % n.block for j, _, _ in es), tuple(m for _, m, _ in es), tuple(x for _, _, x in es)
        D, F = cut(sums([(rows[b][o][1], x) for o, x in zip(offs, X)]))
        parts.append((ms, D, c.inner(com=coms[b], salt=cm["salt"], offs=offs, msgs=ms, D=D, rows=rows[b], X=X, F=F)))
        sets.append((b, offs, H("mh", ms)))
    pi = c.outer(com=cm["com"], salt=cm["salt"], sets=tuple(sets), coms=coms, parts=parts)
    return dict(lists=[{j: m for j, m, _ in es} for es in entries], sets=tuple((b, offs, i) for i, (b, offs, _) in enumerate(sets)), pi=pi)


class Verifier(Role):
    """The check of two-layer Moraine. It trusts its identifier. It returns triples (set, index, message)."""
    def __init__(s, net, id):
        super().__init__(net, "verifier")
        s.id = id

    def statement(s, cm, lists, sets, com=None, salt=None):
        n, at = s.net, lambda b, offs: [n.block * b + o for o in offs]
        s.need(sets=0 < len(sets) <= 4 and all(offs and rising(offs) and 0 <= offs[0] and offs[-1] < n.block and 0 <= pl < len(lists) for _, offs, pl in sets),
               in_list=all(0 <= j < cm["size"] for b, offs, _ in sets for j in at(b, offs)), cap=all(len(offs) <= n.cap for _, offs, _ in sets),
               cover=lambda: all(set(L) == {j for b, offs, pl in sets if pl == i for j in at(b, offs)} for i, L in enumerate(lists)))
        if s.keeps("from cm") or com is None:
            com, salt = cm["com"], cm["salt"]
        x = (com, salt, tuple((b, offs, H("mh", tuple(lists[pl][j] for j in at(b, offs)))) for b, offs, pl in sets))
        return x, [(i, j, lists[pl][j]) for i, (b, offs, pl) in enumerate(sets) for j in at(b, offs)]

    @step("cm", "lists", "sets", "pi", "com?", "salt?")
    def check(s, cm, lists, sets, pi, **copies):
        s.need(identifier=ident(cm) == s.id)
        x, out = s.statement(cm, lists, sets, **copies)
        s.need(proof=s.net.holds("outer", x, pi))
        return out


def covering(n, who, out, j, m):
    """The number of the digest that covers the pair. The loose reading looks at the index only."""
    strict = who.keeps("covering")
    return min((i for i, k, mm in out if k == j and (mm == m or not strict)), default=None)


def decoded(n, reg, sub, out, j, m, who):
    """What a reduction decodes for a returned pair, from the extracted witness and the true table."""
    i = covering(n, who, out, j, m)
    b, offs, _ = sub["sets"][i]
    return decode(n, n.wit[sub["pi"]][2][1][i][1], [reg["rows"][b][o][1] for o in offs])


def key_at(n, reg, j): return reg["rows"][j // n.block][j % n.block][0]
def named(n, reg, out): return [(key_at(n, reg, j), m) for _, j, m in out or ()]


def won(n, reg, sub, j, m, planted, verifier=Verifier):
    """The inner game on ideal proofs: the check returns the pair, its place is planted, and the covering digest gives no signature."""
    v = verifier(n, reg["id"])
    out = v.check(cm=reg["cm"], **sub)
    return bool(out) and planted and any((k, mm) == (j, m) for _, k, mm in out) and not n.good(key_at(n, reg, j), m, decoded(n, reg, sub, out, j, m, v))


def spread(n, count, make):
    """Keys with distinct addresses, as an intake leaves them."""
    out = []
    while len(out) < count:
        x = make(len(out))
        pk = x.pk if isinstance(x, Signer) else x[1]
        if address(pk) not in {address(y.pk if isinstance(y, Signer) else y[1]) for y in out}:
            out.append(x)
    return out
