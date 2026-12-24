# small fields, spans and evaluation vectors
import itertools, random


class Fp:
    def __init__(s, p):
        s.q = p
        s.p = p

    def add(s, a, b):
        return (a + b) % s.p

    def sub(s, a, b):
        return (a - b) % s.p

    def mul(s, a, b):
        return a * b % s.p

    def inv(s, a):
        return pow(a, s.p - 2, s.p)


class F2k:
    def __init__(s, k, poly):
        s.q = 1 << k
        s.k = k
        s.e = [0] * (2 * s.q)
        s.l = [0] * s.q
        x = 1
        for i in range(s.q - 1):
            s.e[i] = x
            s.l[x] = i
            x <<= 1
            if x & s.q:
                x ^= poly
        for i in range(s.q - 1, 2 * s.q):
            s.e[i] = s.e[i - (s.q - 1)]

    def add(s, a, b):
        return a ^ b

    sub = add

    def mul(s, a, b):
        return 0 if a == 0 or b == 0 else s.e[s.l[a] + s.l[b]]

    def inv(s, a):
        return s.e[(s.q - 1 - s.l[a]) % (s.q - 1)]


def mons_ind(m, d):
    return list(itertools.product(range(d + 1), repeat=m))


def mons_tot(m, D):
    return [e for e in itertools.product(range(D + 1), repeat=m) if sum(e) <= D]


def ev(F, mons, z):
    mx = max(max(e) for e in mons)
    pw = []
    for x in z:
        r = [1]
        for _ in range(mx):
            r.append(F.mul(r[-1], x))
        pw.append(r)
    out = []
    for e in mons:
        v = 1
        for i, k in enumerate(e):
            if k:
                v = F.mul(v, pw[i][k])
        out.append(v)
    return out


def cube(m):
    return list(itertools.product((0, 1), repeat=m))


class Span:
    "echelon basis; each row carries a tail (values or bookkeeping)"

    def __init__(s, F):
        s.F = F
        s.rows = []

    def copy(s):
        t = Span(s.F)
        t.rows = list(s.rows)
        return t

    def red(s, v, tail=()):
        F = s.F
        v = list(v)
        tail = list(tail)
        for pv, r, t in s.rows:
            c = v[pv]
            if c:
                if isinstance(F, Fp):
                    p = F.p
                    v = [(a - c * b) % p for a, b in zip(v, r)]
                    tail = [(a - c * b) % p for a, b in zip(tail, t)]
                else:
                    v = [a ^ F.mul(c, b) for a, b in zip(v, r)]
                    tail = [a ^ F.mul(c, b) for a, b in zip(tail, t)]
        return v, tail

    def has(s, v):
        return not any(s.red(v)[0])

    def add(s, v, tail=()):
        v, tail = s.red(v, tail)
        for i, c in enumerate(v):
            if c:
                ic = s.F.inv(c)
                s.rows.append((i, [s.F.mul(ic, a) for a in v], [s.F.mul(ic, a) for a in tail]))
                return True
        return False

    def value(s, v, a):
        "value of a determined functional, tails = values in K^a"
        r, t = s.red(v, [0] * a)
        return None if any(r) else [s.F.sub(0, x) for x in t]

    def dim(s):
        return len(s.rows)


def cube_part(F, U, E):
    "basis of <U> cap <E> in coordinates of the independent list E"
    n = len(E)
    sp = Span(F)
    out = []
    for u in U:
        sp.add(u, [0] * n)
    for i, e in enumerate(E):
        t = [0] * n
        t[i] = 1
        r, tt = sp.red(e, t)
        if any(r):
            sp.add(e, t)
        else:
            out.append(tt)
    return out
