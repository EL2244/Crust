"""A batch of the engine on seeds with names for cheaters: keys as wires, tallies, the lock and accounts.

Small fields keep the toy fast. Bits have points in GF(16) and the check field GF(2^60). Residues are modulo 1021, with the check field F_(p^6).
SHAKE256 on key and label stands for the PRF. A wire is an affine form in basic wires, so each holder can compute points from its own seeds.
"""
import hashlib
import zlib
from functools import lru_cache
from itertools import combinations
from types import SimpleNamespace as Box

from numba import njit

p, ORDER, NR, KB, BLOCK, CAP = 1021, 2**60 - 1, 3, 14, 4, 1024


@njit("int64(int64,int64)")
def kmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
        if a >> 60: a ^= (1 << 60) | 3
    return r


@njit("int64(int64,int64,int64)")
def fadd(a, b, sign):
    r = 0
    for i in range(0, 60, 10): r |= ((a >> i & 1023) + sign * (b >> i & 1023)) % 1021 << i
    return r


@njit("int64(int64,int64)")
def fmul(a, b):
    w = [0] * 11
    for i in range(6):
        for j in range(6): w[i + j] += (a >> 10 * i & 1023) * (b >> 10 * j & 1023)
    for i in range(10, 5, -1):      # x^6 = x + 10, tested by fields()
        w[i - 5] += w[i] % 1021; w[i - 6] += 10 * (w[i] % 1021)
    r = 0
    for i in range(6): r |= w[i] % 1021 << 10 * i
    return r


class Fam:
    def __init__(s, name, add, sub, mul, size, w): s.name, s.add, s.sub, s.mul, s.size, s.w = name, add, sub, mul, size, w
    def __repr__(s): return s.name

    def power(s, a, e):
        o = 1
        for bit in bin(e)[2:]:
            o = s.mul(o, o); o = s.mul(o, a) if bit == "1" else o
        return o

    @lru_cache(None)
    def inv(s, a): return s.power(a, s.size - 2)

    def total(s, xs):
        o = 0
        for x in xs: o = s.add(o, x)
        return o

    def prod(s, *xs):
        o = 1
        for x in xs: o = s.mul(o, x)
        return o

    @lru_cache(None)
    def weight(s, x, node, nodes): return s.mul(s.prod(*[s.sub(x, m) for m in nodes if m != node]), s.inv(s.prod(*[s.sub(node, m) for m in nodes if m != node])))
    def at(s, x, pts): nodes = tuple(pts); return s.total(s.mul(s.weight(x, n, nodes), v) for n, v in pts.items())
    def pt(s, j): return EMB[j] if s is K else j % p
    def slot(s, i): return 0 if i == 1 else EMB[6 + i] if s is K else (1 - i) % p
    @lru_cache(None)
    def L(s, j, slot, panel): return s.weight(s.slot(slot), s.pt(j), tuple(s.pt(l) for l in panel))
    @lru_cache(None)
    def phi(s, U, slot, j): return s.weight(s.pt(j), s.slot(slot), (s.slot(slot),) + tuple(s.pt(l) for l in U))
    def pr(s, x, kind): return COORD[x] & 1 if s is K and kind == "small" else x

    def fits(s, pts, degree):
        base = {s.pt(j): v for j, v in list(pts.items())[:degree + 1]}
        return all(s.at(s.pt(j), base) == v for j, v in pts.items())


K = Fam("K", lambda a, b: a ^ b, lambda a, b: a ^ b, kmul, 2**60, 4)
F = Fam("F", lambda a, b: fadd(a, b, 1), lambda a, b: fadd(a, b, -1), fmul, p**6, 1)
_w = next(x for x in (K.power(2, ORDER // 15 * e) for e in range(1, 15)) if K.power(x, 4) ^ x ^ 1 == 0)
EMB = [K.total(K.power(_w, i) for i in range(4) if m >> i & 1) for m in range(16)]
COORD = {x: m for m, x in enumerate(EMB)}


def fields():
    """The element 2 generates the units of K, and x^6 - x - 10 is irreducible by Rabin's test."""
    x, unit = 1 << 10, lambda a: a != 0 and F.mul(a, F.inv(a)) == 1
    return all(K.power(2, ORDER // r) != 1 for r in (3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321)) and F.power(x, p**6) == x and unit(F.sub(F.power(x, p**3), x)) and unit(F.sub(F.power(x, p**2), x))


def inside(fam, kind, v):
    if type(v) is not int: return False
    if kind == "whole": return 0 <= v < 2**60 and (fam is K or all(v >> i & 1023 < p for i in range(0, 60, 10)))
    return 0 <= v < p if fam is F else v in COORD if kind == "point" else v in (0, 1)


def meets(form, x):
    """A form is a pair (family, kind) for one value, a number for so many bytes, or a list or dict of forms."""
    if isinstance(form, list): return isinstance(x, (list, tuple)) and len(x) == len(form) and all(map(meets, form, x))
    if isinstance(form, dict): return isinstance(x, dict) and x.keys() == form.keys() and all(meets(form[k], x[k]) for k in form)
    return isinstance(x, bytes) and len(x) == form if isinstance(form, int) else inside(*form, x)


def H(*parts, size=32): return hashlib.shake_256(repr(parts).encode()).digest(size)


@lru_cache(200000)
def stream(key, label, fam, kind, n):
    """n values: 'small' is a bit or a residue, 'point' an element of the field of points, 'whole' an element of the check field."""
    if fam is K:
        raw = H(key, label, "K", kind, size=8 * n if kind == "whole" else n)
        return [int.from_bytes(raw[8 * i:8 * i + 8], "little") >> 4 for i in range(n)] if kind == "whole" else [b & 1 if kind == "small" else EMB[b & 15] for b in raw]
    m = 6 * n if kind == "whole" else n
    raw = H(key, label, "F", kind, size=2 * m + m // 8 + 64)
    v = [x for x in (raw[i] | (raw[i + 1] & 3) << 8 for i in range(0, len(raw) - 1, 2)) if x < p][:m]
    return v if kind != "whole" else [sum(v[6 * i + t] << 10 * t for t in range(6)) for i in range(n)]


class W:
    """const + sum of coef * basic wire, held in one slot."""
    def __init__(s, fam, slot=1, const=0, terms=None): s.fam, s.slot, s.const, s.terms = fam, slot, const, terms or {}
    def to(s, slot): return W(s.fam, slot, s.const, s.terms)
    def times(s, c): return W(s.fam, s.slot, s.fam.mul(s.const, c), {a: s.fam.mul(x, c) for a, x in s.terms.items()} if c else {})

    def plus(s, o, op=None):
        op = op or s.fam.add
        if not isinstance(o, W): return W(s.fam, s.slot, op(s.const, o), s.terms)
        assert o.slot == s.slot or not o.terms or not s.terms
        t = dict(s.terms)
        for a, x in o.terms.items():
            t[a] = op(t.get(a, 0), x)
            if not t[a]: del t[a]
        return W(s.fam, s.slot if s.terms else o.slot, op(s.const, o.const), t)
    __add__ = plus
    def __sub__(s, o): return s.plus(o, s.fam.sub)
    def text(s): return (s.const, tuple(s.terms.items()))


def src(rid, label, fam, kind, n, own=(), slot=1): return [W(fam, slot, 0, {("src", rid, label, fam, kind, n, i, own): 1}) for i in range(n)]
def set_bits(raw, shift): return [((raw[0] + shift) % p + 3) >> i & 1 for i in range(10)]


class Keys:
    """One set-up of all N holders. Holder 0 has all seeds and serves only the checks of the toy."""
    def __init__(s, N, f, seed):
        s.N, s.f, s.all, s.name = N, f, tuple(range(1, N + 1)), H("set-up", seed, N, f)
        s.sets = list(combinations(s.all, f))
        s.seeds = {j: {U: H(seed, "seed", U) for U in s.sets if j not in U} for j in range(N + 1)}
        s.mem, s.signed, s.fresh = {j: {} for j in range(N + 1)}, set(), 0

    def coin(s): s.fresh += 1; return H("fresh", s.name, s.fresh)

    def piece(s, j, atom, U):
        """The piece of a basic wire under the seed of U, read by holder j."""
        if atom[0] == "src":
            _, rid, label, fam, kind, n, i, own = atom
            return 0 if set(own) & set(U) else stream(s.seeds[j][U], (rid, label), fam, kind, n)[i]
        if atom[0] == "set":
            _, rid, label, V, shift, i, *leaders = atom      # a description may name the set whose stream holds the residue, which is V itself in each program
            return set_bits(stream(s.seeds[j][leaders[0] if leaders else U], (rid, label), F, "small", 1), shift)[i] if U == V else 0
        _, _, fam, (_, terms) = atom
        return fam.total(fam.mul(c, s.piece(j, a, U)) for a, c in terms)

    def part(s, at, what, j, U):
        """A quantity that party j knows is a constant plus one part for each seed that j holds. This is the part of U, read by holder 'at'."""
        if what[0] == "point": return what[1].mul(s.piece(at, what[2], U), what[1].phi(U, what[3], j))
        if what[0] == "value": return s.piece(at, what[2], U)
        _, fam, label, O = what      # a word: zero at 0 and on the members of U that send
        x, inside = fam.pt(j), [l for l in U if l in O]
        r = stream(s.seeds[at][U], label, fam, "whole", len(O) - 1 - len(inside))
        return fam.prod(x, *[fam.sub(x, fam.pt(l)) for l in inside], fam.total(fam.mul(c, fam.power(x, t)) for t, c in enumerate(r)))

    def const(s, what): return what[2][3][0] if what[0] != "word" and what[2][0] == "car" else 0
    def know(s, j, what): return what[1].add(s.const(what), what[1].total(s.part(j, what, j, U) for U in s.seeds[j]))

    def read(s, l, what, j):
        """The point at l of a wire whose value at the place of j is the quantity."""
        fam = what[1]
        if what[0] == "point": return s.know(l, what)
        return fam.total(fam.prod(s.part(l, what, j, U), fam.phi(U, 1, l), fam.inv(fam.phi(U, 1, j))) for U in s.seeds[l] if j not in U)

    def key_wires(s, B): return [("value", K, a) for w in src(s.name, ("key", B), K, "whole", 4, B) for a in w.terms]

    @lru_cache(None)
    def key(s, j, B): return tuple(s.know(j, w) for w in s.key_wires(B))
    def sign(s, j, *m): s.signed.add((j, m)); return (j, m)
    def value(s, w): return w.fam.add(w.const, w.fam.total(w.fam.mul(c, s.know(0, ("value", w.fam, a))) for a, c in w.terms.items()))


def family(prep, f, kappa):
    """The sets that hold keys for covers: an anchor of kappa preparers inside a group, and one more preparer."""
    n = min((len(prep) - f - 1) // (kappa - 1), len(prep) // kappa)
    return sorted({tuple(sorted(A + (j,))) for g in range(n) for A in combinations(prep[g::n], kappa) for j in prep if j not in A})


def zword(fam, B, prep, kappa, j):
    x = fam.pt(j)
    return fam.prod(*[fam.sub(x, fam.slot(i)) for i in range(1, kappa + 1)], *[fam.sub(x, fam.pt(l)) for l in prep if l not in B])


# ---- Accounts of linear statements. A statement lists pairs (quantity, claimed value) of one family, read at the point of its party.
def summary(keys, j, st): return H("summary", keys.name, j, st)


def listed(keys, j, st, drop=()):
    """The refusals of step 4: all rows and wires lie in one ring and in slots of the profile, a value of a set reads the stream of this set, words have the labels of tallies, and counts stay under the cap."""
    same, under = lambda ring, fam: ring is fam or "rings" in drop, lambda n: n <= CAP or "caps" in drop

    def wire(fam, atom, top=True):
        match atom:
            case ("src", _, _, ring, "small" | "point" | "whole", int(n), int(i), tuple()): return same(ring, fam) and 0 <= i < n and under(n)
            case ("set", _, _, V, int(shift), int(i), *leaders): return same(K, fam) and V in keys.sets and 0 <= shift < p and 0 <= i < 10 and (leaders in ([], [V]) or "leaders under a value of a set" in drop)
            case ("car", _, ring, (const, tuple(terms))) if top: return same(ring, fam) and under(len(terms)) and inside(fam, "whole", const) and all(pair(x) and wire(fam, x[0], False) and inside(fam, "whole", x[1]) for x in terms)
        return False

    def row(fam, what):
        match what:
            case ("point", ring, atom, int(slot)): return same(ring, fam) and (1 <= slot <= keys.f + 1 or "slots" in drop) and wire(fam, atom)
            case ("word", ring, ("join" | "check", _, _), tuple(O)): return same(ring, fam) and j in O and len(O) > 2 * keys.f and O == tuple(l for l in keys.all if l in O)
        return False
    pair = lambda x: isinstance(x, tuple) and len(x) == 2
    return isinstance(st, tuple) and 0 < len(st) and under(len(st)) and any(all(pair(x) and row(fam, x[0]) and inside(fam, "whole", x[1]) for x in st) for fam in (K, F))


def account_value(keys, l, j, st, sig, drop=()):
    """What holder l sends. It needs no state."""
    if (type(j) is not int or j not in keys.all) and "the prover is a holder" not in drop: return None
    sm = summary(keys, j, st)
    if (sig != (j, ("account", sm)) or sig not in keys.signed) and "signature of an account" not in drop: return None
    if not listed(keys, j, st, drop): return None
    fam = st[0][0][1]
    delta = fam.total(fam.mul(c, fam.sub(keys.read(l, what, j), claim)) for c, (what, claim) in zip(stream(sm, "weights", fam, "whole", len(st)), st))
    veil = fam.total(fam.mul(stream(k, ("veil", j, sm), fam, "whole", 1)[0], fam.phi(U, 1, l)) for U, k in keys.seeds[l].items() if j in U)
    return delta if "veil" in drop else fam.add(delta, veil)


def key_points(keys, l, B, one, two, drop=()):
    """A holder sends its point of the key of B only on claims of two members on one digest with different values."""
    def formed(x):      # a value in its ring, on a pad of a pair or on a cover of a larger set
        match x[1]:
            case (_, _, ("pads", _, fam, int()), v): return len(B) == 2 and inside(fam, "whole", v)
            case (_, _, ("covers", (_, fam), int()), v): return len(B) > 2 and inside(fam, "whole", v)
        return False
    ok = lambda x: x in keys.signed and x[0] in B and x[1][0] == B and ("form of a signed claim" in drop or formed(x))
    if ok(one) and (ok(two) and one[0] != two[0] and one[1][:3] == two[1][:3] and one[1][3] != two[1][3] or "two signatures" in drop):
        return tuple(keys.know(l, ("point", K, w[2], 1)) for w in keys.key_wires(B))


def decode(fam, f, values):
    """The polynomial of degree f through 2f + 1 of the values, as a map, and the holders whose value is off. Values are tuples."""
    for base in combinations(values, f + 1):
        at = lambda x: tuple(fam.at(x, {fam.pt(j): values[j][i] for j in base}) for i in range(len(values[base[0]])))
        off = {j for j in values if at(fam.pt(j)) != values[j]}
        if len(values) - len(off) > 2 * f: return at, off
