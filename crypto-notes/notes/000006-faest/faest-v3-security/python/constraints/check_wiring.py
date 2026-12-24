"""Checks the wiring of the constraints for all witnesses and public keys at once.

It runs transcription.py on symbolic affine forms. The four gadgets for one byte, which
check_constraints.py checks on all inputs, stay uninterpreted symbols. Every constraint is then
compared with the textbook relation for Rijndael.
"""

import os
import random

import rijndael as RJ
from transcription import GF, ZK, Param

ONE = 1  # An affine form is an integer: bit 0 is the constant, and the others are variables.


class Sym:
    """A value is ("bit", form), ("prod", form, form) or ("lin", {symbol: coefficient})."""

    def __init__(self):
        self.F = GF(8)

    def add(self, a, b):
        if a[0] == "bit" and b[0] == "bit":
            return ("bit", a[1] ^ b[1])
        assert a[0] == "lin" and b[0] == "lin"
        d = dict(a[1])
        for k, v in b[1].items():
            d[k] = d.get(k, 0) ^ v
            if not d[k]:
                del d[k]
        return ("lin", d)

    def addc(self, a, c):
        assert a[0] == "bit" and c in (0, 1)
        return ("bit", a[1] ^ c)

    def const(self, c):
        return ("bit", c)  # c = 0/1 or a symbolic public bit

    def smul(self, c, a):
        assert a[0] == "lin"
        return ("lin", {k: RJ.gm(c, v) for k, v in a[1].items()})

    def mul(self, a, b):
        if a[0] == "bit":
            return ("prod", a[1], b[1])
        ((k1, v1),) = a[1].items()
        ((k2, v2),) = b[1].items()
        assert v1 == v2 == 1
        return ("lin", {("M",) + tuple(sorted([k1, k2])): 1})

    def lift(self, a, f):
        return a


class Tree:
    """The free term algebra, in which equal terms get equal numbers."""

    def __init__(self):
        self.F = GF(8)
        self.t = {}

    def n(self, *a):
        return ("n", self.t.setdefault(a, len(self.t)))

    def add(self, a, b):
        return self.n("+", a, b)

    def addc(self, a, c):
        return self.n("c+", a, c)

    def mul(self, a, b):
        return self.n("*", a, b)

    def smul(self, c, a):
        return self.n("c*", c, a)

    def const(self, c):
        return self.n("c", c)

    def lift(self, a, f):
        return self.n("l", a, f)


f = lambda x: tuple(b[1] for b in x)


class Z(ZK):
    """The transcription, with the gadgets for one byte as symbols."""

    def ByteCombine(self, x):
        return ("lin", {("B", f(x)): 1})

    def SquareAndCombine(self, x):
        return ("lin", {("Q", f(x)): 1})

    def SBoxEval(self, st):
        return [("lin", {("S", f(st[8 * i : 8 * i + 8])): 1}) for i in range(len(st) // 8)]

    def InverseSBoxEval(self, st):
        return [("lin", {("Si", f(st[8 * i : 8 * i + 8])): 1}) for i in range(len(st) // 8)]


# ---- The expected list, which does not use transcription.py. A byte is a tuple of eight forms.
xor = lambda a, b: tuple(p ^ q for p, q in zip(a, b))
cst = lambda c: tuple(c >> i & 1 for i in range(8))


def linmap(fn, a):  # apply an F2-affine byte map given as a function on 0..255
    o = list(cst(fn(0)))
    for i in range(8):
        col = fn(1 << i) ^ fn(0)
        for j in range(8):
            if col >> j & 1:
                o[j] ^= a[i]
    return tuple(o)


AI = [0] * 256
for v in range(256):
    AI[RJ.aff(v)] = v
MCm = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]


def run(lam, em):
    p = Param(lam, em)
    N = p.Nst
    sh = {4: (0, 1, 2, 3), 6: (0, 1, 2, 3), 8: (0, 1, 3, 4)}[N]
    nv = [0]

    def fresh(n):
        o = [1 << (nv[0] + 1 + i) for i in range(n)]
        nv[0] += n
        return o

    w = fresh(p.l)
    x = fresh(p.Nbits)
    y = fresh(p.beta * p.Nbits)
    ke = fresh((p.R + 1) * p.Nbits) if em else None

    def kexp(a):
        assert a == x
        return ke

    cs = Z(Sym(), p).All([("bit", v) for v in w], x, y, kexp)
    # The gadgets of Figures 7.5 to 7.7 act on each byte of a state as they do on a single byte.
    G = ZK(Tree(), p)
    T = [("v", v) for v in w[: p.Nbits]]
    for fn in (G.Conjugates, G.SBoxEval, G.InverseSBoxEval):
        assert fn(T) == [fn(T[8 * i : 8 * i + 8])[0] for i in range(p.Nb)]
    assert G.InverseAffine(T, p.Nb) == [
        b for i in range(p.Nb) for b in G.InverseAffine(T[8 * i : 8 * i + 8], 1)
    ]
    by = lambda v: [tuple(v[8 * i : 8 * i + 8]) for i in range(len(v) // 8)]
    ref = [("prod", v, v ^ ONE) for v in w] + [("prod", w[0], w[1])]
    W = by(w)
    if em:
        K = by(ke)
        pos = lam // 8
    else:
        Nk = p.Nk
        K = W[: 4 * Nk]
        pos = 4 * Nk
        rc = 1
        for j in range(Nk, 4 * (p.R + 1)):
            prev = K[4 * (j - 1) : 4 * j]
            old = K[4 * (j - Nk) : 4 * (j - Nk) + 4]
            if j % Nk == 0 or (Nk > 6 and j % Nk == 4):
                new = W[pos : pos + 4]
                pos += 4
                # new = old + S(a) + rcon exactly when b = Aff^-1(new + old + rcon) is inv(a).
                for r in range(4):
                    a = prev[(r + 1) % 4] if j % Nk == 0 else prev[r]
                    g = xor(xor(new[r], old[r]), cst(rc if (j % Nk == 0 and r == 0) else 0))
                    b = linmap(lambda v: AI[v], g)
                    M = lambda s, t: ("M",) + tuple(sorted([s, t]))
                    ref += [
                        ("lin", {M(("Q", a), ("B", b)): 1, ("B", a): 1}),
                        ("lin", {M(("B", a), ("Q", b)): 1, ("B", b): 1}),
                    ]
                if j % Nk == 0:
                    rc = RJ.xt(rc)
            else:
                new = [xor(a, b) for a, b in zip(old, prev)]
            K += new
    rk = lambda j: K[4 * N * j : 4 * N * (j + 1)]
    for b in range(p.beta):
        if em:
            inn = W[: 4 * N]
            out = [xor(a, c) for a, c in zip(W, by(y))]
        else:
            inn = by(x)
            inn[0] = xor(inn[0], cst(b))
            out = by(y)[16 * b : 16 * b + 16]
        s = [xor(a, c) for a, c in zip(inn, rk(0))]
        for r in range(p.R // 2):
            if r < p.R // 2 - 1:
                t = W[pos : pos + 4 * N]
                pos += 4 * N
            else:
                t = [xor(a, c) for a, c in zip(out, rk(p.R))]
            for c in range(N):
                # s_{2r+1} = MC(SR(S(s_{2r}))) + k, and t[rw, c - sh] = S(s_{2r+1}[rw, c]).
                for rw in range(4):
                    d = {
                        ("Si", t[4 * ((c - sh[rw]) % N) + rw]): 1,
                        ("B", rk(2 * r + 1)[4 * c + rw]): 1,
                    }
                    for q in range(4):
                        d[("S", s[4 * ((c + sh[q]) % N) + q])] = MCm[rw][q]
                    assert len(d) == 6
                    ref.append(("lin", d))
            ns = []
            for c in range(N):
                for rw in range(4):
                    a = rk(min(2 * r + 2, p.R))[4 * c + rw]
                    for q in range(4):
                        a = xor(a, linmap(lambda v: RJ.gm(MCm[rw][q], v), t[4 * c + q]))
                    ns.append(a)
            s = ns
    assert pos * 8 == p.l and len(ref) == len(cs) == p.C
    assert all(a == b for a, b in zip(cs, ref)), [
        i for i, (a, b) in enumerate(zip(cs, ref)) if a != b
    ][:5]
    # The expected list vanishes on honest values from rijndael.py, and not after a bit is flipped.
    SI = [0] * 256
    for v in range(256):
        SI[RJ.SB[v]] = v
    bits = lambda bs: [b >> i & 1 for b in bs for i in range(8)]
    for trial in range(5):
        k = bytearray(os.urandom(lam // 8))
        k[0] &= 0xFE
        k = bytes(k)
        xb = os.urandom(4 * N)
        wit = list(k)
        ys = b""
        if em:
            tr = {}
            o = RJ.enc(xb, k, tr)
            ys = bytes(a ^ c for a, c in zip(o, k))
            kb = [v for q in RJ.expand(xb, N)[0] for v in q]
            trs = [tr]
        else:
            Wd, _ = RJ.expand(k, 4)
            wit += [
                v
                for j, q in enumerate(Wd)
                if j >= p.Nk and (j % p.Nk == 0 or (p.Nk > 6 and j % p.Nk == 4))
                for v in q
            ]
            trs = []
            kb = []
            for b in range(p.beta):
                tr = {}
                ys += RJ.enc(k, bytes([xb[0] ^ b]) + xb[1:], tr)
                trs.append(tr)
        for tr in trs:
            for j in range(2, p.R, 2):
                wit += list(tr[j])

        def viol(wit, ys):
            A = 1 | sum(
                v << (i + 1) for i, v in enumerate(bits(wit) + bits(xb) + bits(ys) + bits(kb))
            )
            e = lambda fm: (fm & A).bit_count() & 1
            B = lambda t: sum(e(q) << i for i, q in enumerate(t))

            def at(k):
                if k[0] == "M":
                    return RJ.gm(at(k[1]), at(k[2]))
                v = B(k[1])
                return {"B": v, "Q": RJ.gm(v, v), "S": RJ.SB[v], "Si": SI[v]}[k[0]]

            n = 0
            for c in ref:
                if c[0] == "prod":
                    v = e(c[1]) & e(c[2])
                else:
                    v = 0
                    for k_, cf in c[1].items():
                        v ^= RJ.gm(cf, at(k_))
                n += v != 0
            return n

        assert viol(wit, ys) == 0
        w2 = list(wit)
        w2[random.randrange(1, len(w2))] ^= 1 << random.randrange(8)
        assert viol(w2, ys) > 0
    name = ("EM-" if em else "") + str(lam)
    print(f"PASS {name}: all {p.C} constraints equal the reference symbolically", flush=True)


for em in (0, 1):
    for lam in (128, 192, 256):
        run(lam, em)
