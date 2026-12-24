"""Linear steps between rounds: how a vector of sums is put together from the vectors at hand, by few instructions a register.

A target has one sum a slot, {value: integer}, or None where anything may stand. A value lies in slots of vectors. The search runs backwards:
it takes a last instruction off the target until what is left is at hand."""
import ctypes as C
import hashlib
import os
import subprocess
import tempfile
from itertools import product

E_, V_, H_ = 8, 24, 40
I8, F = C.c_int8, C.c_float


class Src(C.Structure): _fields_ = [("kind", I8), ("a", I8), ("b", I8), ("idx", I8 * E_)]
class Step(C.Structure): _fields_ = [("op", I8), ("sign", I8), ("mask", C.c_uint8), ("x", Src), ("y", Src), ("e", I8 * E_)]
class Out(C.Structure): _fields_ = [("cost", F), ("lat", F), ("base", Src), ("n", C.c_int), ("steps", Step * 40)]
class In(C.Structure):
    _fields_ = ([(n, C.c_int) for n in "E nv nh masks loads perms mad factor bias limit nreg cap raw".split()] + [(n, F) for n in "alu mul shift bcast perm late lalu lperm lmul lload into".split()] +
                [("target", I8 * V_ * E_), ("care", I8), ("have", I8 * V_ * E_ * H_), ("kind", I8 * E_ * H_), ("given", I8 * H_), ("narrow", I8 * H_), ("width", I8 * H_), ("wv", I8 * V_)] +
                [(n, C.POINTER(F)) for n in ("p1", "p2", "l1", "l2")])


def library():
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "moves.c")
    so = os.path.join(tempfile.gettempdir(), "moves-%s.so" % hashlib.sha256(open(src, "rb").read()).hexdigest()[:12])
    if not os.path.exists(so):
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-o", so + str(os.getpid()), src], check=True)
        os.replace(so + str(os.getpid()), so)
    return C.CDLL(so)


LIB = library()


class Tools:
    """What the instruction set and the plan allow, costs (cycles for one register) and latencies. tables: of permutations, from perm_tables."""

    def __init__(self, slots, nreg, masks, loads, perms, mad, late, price, lat, tables=None, mad_in=("factor", "narrow", "wide"), signed=False, into=0, raw=False):
        self.x = x = In()
        self.mad, self.mad_in, self.signed, self.into = mad, mad_in if mad else (), signed, into
        x.E, x.nreg, x.masks, x.loads, x.perms, x.mad, x.late = slots, nreg, masks, loads, perms, mad, late
        x.raw = raw
        x.alu, x.mul, x.shift, x.bcast, x.perm = (price[k] for k in "alu mul shift bcast perm".split())
        x.lalu, x.lperm, x.lmul, x.lload = (lat[k] for k in "alu perm mul load".split())
        if tables:
            x.p1, x.l1, x.p2, x.l2 = tables


def perm_tables(E, one, two):
    """one(idx), two(idx): (cost, latency) of a permutation of slots from one or two vectors, or None. Up to four slots."""
    out = []
    for n, f in ((E, one), (2 * E, two)):
        got = [f(tuple(None if i < 0 else i for i in idx)) or (-1, 0) for idx in product(range(-1, n), repeat=E)]
        out += [(F * len(got))(*(x[k] for x in got)) for k in (0, 1)]
    return out


def build(target, have, wide, given, widths, t, kind, bias=0, limit=400):
    """target: a sum or None a slot, over values 0, 1, ..; widths: registers of each value. have: vectors, each a list of values (numbers), sums (tuples)
    or None; wide: their registers; given: those that lie in memory anyway. kind: "factor" (right modulo 2^52 is enough), "narrow" or "wide".
    bias: the slots that have to start from a multiple of p. Gives (cost, latency, base, steps), the steps in the order of the code."""
    x, out, E = t.x, Out(), t.x.E
    if len(widths) > V_ or any(abs(c) > 100 for s in target if s for c in s.values()):
        return None
    have = have[:H_]
    C.memset(x.target, 0, C.sizeof(x.target)), C.memset(x.have, 0, V_ * E_ * len(have)), C.memset(x.kind, 0, E_ * len(have))
    x.nv, x.nh, x.factor, x.bias, x.limit, care = len(widths), len(have), kind == "factor" or t.signed, bias, limit, 0
    x.cap, x.mad, x.into = 6, (kind in t.mad_in) * t.mad, t.into * (kind == "wide")
    for j, s in enumerate(target):
        if s is not None:
            care |= 1 << j
            for u, c in s.items():
                x.target[j][u] = c
    x.care = care - 256 * (care > 127)
    for i, v in enumerate(have):
        x.given[i], x.width[i], x.narrow[i] = i in given, wide[i], wide[i] == x.nreg and i not in t.wides
        for j, u in enumerate(v):
            if isinstance(u, int):
                x.kind[i][j], x.have[i][j][u] = 1, 1
            elif u is not None and all(abs(c) < 100 for _, c in u):
                x.kind[i][j] = 2
                for k, c in u:
                    x.have[i][j][k] = c
    for u, w in enumerate(widths):
        x.wv[u] = w
    if not LIB.build(C.byref(x), C.byref(out)):
        return None
    idx = lambda s: tuple(None if i < 0 else i for i in s.idx[:E])
    src = lambda s: (("id", s.a), ("bc", s.a, s.idx[0]), ("pm", s.a, idx(s)), ("p2", s.a, s.b, idx(s)), ("zero",), ("const",))[s.kind]
    steps = []
    for s in out.steps[:out.n]:
        op, e = "add sub addx subx set new mad shl".split()[s.op], tuple(s.e[:E])
        steps.append(("shl", e) if op == "shl" else ("mad", src(s.x), e) if op == "mad" else ("new", src(s.x), src(s.y), s.sign, s.mask) if op == "new" else
                     (op, src(s.x), s.mask, e) if op[-1] == "x" else (op, src(s.x), s.mask))
    return out.cost, out.lat, src(out.base), steps


def term(v):
    """What a slot of a vector at hand holds, as a sum."""
    return None if v is None else {v: 1} if isinstance(v, int) else dict(v)


def take(s, v, c):
    r = dict(s)
    for u, k in term(v).items():
        k = r.get(u, 0) - c * k
        if k:
            r[u] = k
        else:
            r.pop(u, None)
    return r


def partials(base, steps, have):
    """What the vector holds after each step (sums by slot), to be offered to later builds."""
    def vals(r):
        if r[0] == "id": return [term(v) for v in have[r[1]]]
        if r[0] == "bc": return [term(have[r[1]][r[2]])] * len(have[0])
        if r[0] == "pm": return [None if i is None else term(have[r[1]][i]) for i in r[2]]
        if r[0] == "p2": return [None if i is None else term((have[r[1]] + have[r[2]])[i]) for i in r[3]]
        return [{} for _ in have[0]]
    add = lambda a, b, c: None if a is None or b is None else take(a, tuple(b.items()), -c)
    now, out = vals(base), []
    if base[0] in ("pm", "p2"):
        out.append(now)
    for s in steps:
        if s[0] == "shl":
            now = [x and {u: c << e for u, c in x.items()} for x, e in zip(now, s[1])]
        elif s[0] == "mad":
            now = [add(x, y, c) if c else x for x, y, c in zip(now, vals(s[1]), s[2])]
        elif s[0] == "new":
            now = [add(a, b, s[3]) if s[4] >> j & 1 else x for j, (x, a, b) in enumerate(zip(now, vals(s[1]), vals(s[2])))]
        else:
            y, c = vals(s[1]), -1 if s[0][:3] == "sub" else 1
            e = s[3] if len(s) > 3 else [0] * len(now)
            now = [(y[j] if s[0] == "set" else add(x, y[j], c * 2**e[j])) if s[2] >> j & 1 else x for j, x in enumerate(now)]
        out.append(now)
    return out
