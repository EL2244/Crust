"""Rings, hashes, ideal parts and the view of the adversary for rows_move_toy.py.

A shape lists forms and check rings. In the real shapes values lie in GR(2^n, w), F_q and F_P. In the symbolic shape a value is a linear form over a small field,
with one variable for each value that a stream gives, so the rank of the view decides whether it fixes the key.
"""
import hashlib
from functools import lru_cache
from itertools import combinations

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

Q, P = 8380417, 60392640 * 8380417 + 1
plain = lambda x: (x.tolist() if x.dtype == object else hashlib.sha256(x.astype(np.int64).tobytes()).digest()) if isinstance(x, np.ndarray) else [plain(y) for y in x] if isinstance(x, (list, tuple)) else [(k, plain(v)) for k, v in sorted(x.items())] if isinstance(x, dict) else x
flow = lambda n, *a: hashlib.shake_256(repr(plain(a)).encode()).digest(n)
H = lambda *a: flow(64, "H", *a)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
LOW = {3: (0, 1), 4: (0, 1), 8: (0, 1, 3, 4), 7: (0, 1)}      # x^3 + x + 1, x^4 + x + 1, x^8 + x^4 + x^3 + x + 1, x^7 + x + 1


class Ring:
    """GR(m, w), or a prime field at w = 1. Constants are tuples, and arrays have the coordinates on the last axis."""

    def __init__(R, m, w=1):
        R.m, R.w, R.kind = m, w, object if m > 2 ** 30 else np.int64
        R.one, R.zero = (1,) + (0,) * (w - 1), (0,) * w
        pw = list(np.eye(w, dtype=np.int64))
        for _ in range(w - 1):
            v = np.roll(pw[-1], 1); top, v[0] = v[0], 0
            v[list(LOW[w])] -= top
            pw.append(v % m)
        R.T = np.array([[pw[a + b] for b in range(w)] for a in range(w)]).astype(R.kind)

    @lru_cache(None)
    def mat(R, c): return np.tensordot(np.array(c, R.kind), R.T, 1) % R.m

    def times(R, x, c): return (x @ R.mat(c) if R.w > 1 else x * c[0]) % R.m
    def mul(R, a, b): return tuple(int(v) for v in R.times(np.array(a, R.kind), b))
    def sub(R, a, b): return tuple((x - y) % R.m for x, y in zip(a, b))
    def point(R, j): return (j % R.m,) if R.w == 1 else tuple(j >> i & 1 for i in range(R.w))

    @lru_cache(None)
    def power(R, c, e): return R.one if e == 0 else R.mul(R.power(c, e - 1), c)

    @lru_cache(None)
    def inv(R, c):
        if R.w == 1:
            return (pow(c[0], -1, R.m),)
        x = R.power(c, 2 ** R.w - 2)
        for _ in range(5):
            x = R.mul(x, R.sub((2,) + R.zero[1:], R.mul(c, x)))
        assert R.mul(x, c) == R.one, "not a unit"
        return x

    @lru_cache(None)
    def weight(R, zeros, at, one):
        """The value at point 'at' of the polynomial with zeros at these points and the value 1 at 'one'. Points are numbers, and 0 is the slot."""
        r = R.one
        for u in zeros:
            r = R.mul(r, R.mul(R.sub(R.point(at), R.point(u)), R.inv(R.sub(R.point(one), R.point(u)))))
        return r

    def read(R, pts, at): return sum(R.times(v, R.weight(tuple(u for u in pts if u != p), at, p)) for p, v in pts.items()) % R.m
    def horner(R, co, j): return sum(R.times(c, R.power(R.point(j), a)) for a, c in enumerate(co)) % R.m
    def values(R, count, key, *label): return (np.frombuffer(flow(8 * count, key, label), np.uint64) % np.uint64(R.m)).astype(np.int64).astype(R.kind)
    def draw(R, count, key, *label): return R.values(count * R.w, key, *label).reshape(count, R.w)
    def elements(R, v): return np.concatenate([v, np.zeros(-len(v) % R.w, R.kind)]).reshape(-1, R.w)
    def lift(R, v): return np.concatenate([v[:, None], np.zeros((len(v), R.w - 1), R.kind)], 1)
    def unit(R, count): return R.lift(np.ones(count, np.int64).astype(R.kind))
    def flat(R, e, count): return e.reshape(-1)[:count]


class Check:
    """An extension of degree e of a ring, held as e elements. parts: the forms that it weighs, with their factors."""

    def __init__(c, name, R, e, parts): c.name, c.R, c.e, c.parts = name, R, e, parts

    def mul(c, a, b):
        R, e = c.R, c.e
        t = [sum(R.times(a[i], tuple(int(v) for v in b[k - i])) for i in range(e) if 0 <= k - i < e) for k in range(2 * e - 1)]
        for k in range(2 * e - 2, e - 1, -1):
            for low, x in ([(0, 10)] if R.w == 1 else [(i, -1) for i in LOW[e]]):      # y^2 = 10 has no root modulo q
                t[k - e + low] = t[k - e + low] + x * t[k]
            t[k - 1] = t[k - 1] % R.m
        return np.array(t[:e]) % R.m

    def weights(c, coin, count):
        """coin, coin^2, ...: for each power the products with the basis of the ring."""
        R, out, x = c.R, [], coin
        for _ in range(count):
            out.append(np.tensordot(x, R.T, 1) % R.m)
            x = c.mul(x, coin)
        return np.array(out)

    def weigh(c, G, x): return np.tensordot(x, G, ([0, 1], [0, 2])) % c.R.m if c.R.kind is not object else (x[:, None, :, None] * G.transpose(0, 1, 2, 3)).sum((0, 2)) % c.R.m


class Sym(Ring):
    """Linear forms modulo a small prime. Variable 0 is the constant 1 and variables 1, 2, ... are the values of the key."""

    def __init__(R, size):
        R.m, R.w, R.kind, R.one, R.zero, R.size = 32003, 1, np.int64, (1,), (0,), size
        R.var, R.next = {}, 8

    def times(R, x, c): return x * c[0] % R.m
    def mul(R, a, b): return (a[0] * b[0] % R.m,)

    def values(R, count, key, *label):
        out = np.zeros((count, R.size), np.int64)
        for i in range(count):
            k = (key, repr(plain(label)), i)
            if k not in R.var:
                R.var[k], R.next = R.next, R.next + 1
            out[i, R.var[k]] = 1
        return out

    draw = values
    def elements(R, v): return v
    def lift(R, v): return v
    def flat(R, e, count): return e
    def unit(R, count): return np.eye(1, R.size, dtype=np.int64).repeat(count, 0)


class SymCheck(Check):
    def weights(c, coin, count): return [pow(2 + int.from_bytes(H(coin)[:4], "little") % 32000, i + 1, c.R.m) for i in range(count)]
    def weigh(c, G, x): return sum(g * r for g, r in zip(G, x))[None] % c.R.m


class Shape:
    def __init__(S, sizes, w=3, sym=0, narrow=False):
        S.sym = sym
        if sym:
            R = Sym(sym)
            S.ring, S.size, S.checks = dict(s=R), dict(s=sizes), [SymCheck("c", R, 1, (("s", 1),))]
        else:
            a, b, q, p = Ring(2 ** 18, w), Ring(2 ** 17, w), Ring(Q), Ring(P)
            S.ring, S.size = dict(s1r=a, s2r=b, s1q=q, gam=p), dict(zip(("s1r", "s2r", "s1q", "gam"), sizes))
            S.checks = [Check("two", b, 11 - w, (("s1r", 1), ("s2r", 1))) if narrow else Check("two", a, 11 - w, (("s1r", 1), ("s2r", 2))), Check("q", q, 2, (("s1q", 1),)), Check("P", p, 1, (("gam", 1),))]
        S.count = {x: -(-n // S.ring[x].w) for x, n in S.size.items()}
        S.cell = dict(S.count, **{"b" + c.name: c.e for c in S.checks})      # a cell has the elements and the blinding values
        S.of = dict(S.ring, **{"b" + c.name: c.R for c in S.checks})

    def powers(S, coins): return {c.name: c.weights(coins[c.name], sum(S.count[x] for x, _ in c.parts)) for c in S.checks}

    def comb(S, G, V, blind=True):
        return {c.name: (blind * V.get("b" + c.name, 0) + c.weigh(G[c.name], np.concatenate([V[x] * t % c.R.m for x, t in c.parts]))) % c.R.m for c in S.checks}

    def read(S, pts, at, of=None): return {x: (of or S.of)[x].read({j: v[x] for j, v in pts.items()}, at) for x in next(iter(pts.values()))}
    def add(S, a, b, sign=1, of=None): return {x: (a[x] + sign * b[x]) % (of or S.of)[x].m for x in a}
    def chk(S): return {c.name: c.R for c in S.checks}


same = lambda a, b: all((a[x] == b[x]).all() for x in a)


def fit(S, pts, deg, need, of=None):
    """The senders of a set of 'need' or more points that lie on polynomials of this degree, or None. A search over subsets stands for the decoder."""
    who = sorted(pts)
    for base in combinations(who, deg + 1) if len(who) >= max(need, deg + 1) else ():
        ok = [j for j in who if j in base or same(S.read({i: pts[i] for i in base}, j, of), pts[j])]
        if len(ok) >= need:
            return ok


class Net:
    """What the adversary holds: keys, rules by which keys follow from keys, and all linear forms that were sent."""

    def __init__(n, shape, rng, drop=(), real=False):
        n.S, n.rng, n.drop, n.real, n.known, n.rules, n.forms, n.kem, n.sks = shape, rng, set(drop), real, {bytes(32)}, [], [], {}, {}
        n.coms, n.chain, n.gen, n.filler = {}, set(), None, (flow(32, "ek", bytes(32)), bytes(32))      # descriptions by digest, the lists that blocks name, genesis, and keys that anyone can use
        n.sks.update(dict.fromkeys(n.filler, bytes(32)))

    def tell(n, *keys): n.known.update(keys)
    def rule(n, parents, child): n.rules.append((parents, child))

    def F(n, key, *label, size=32):
        out = flow(size, "F", key, label)
        n.rule((key,), out)
        return out

    def show(n, V):
        if n.S.sym:
            n.forms.extend(r for v in V.values() for r in v)
        return V

    def close(n):
        more = True
        while more:
            more = False
            for parents, child in n.rules:
                if child not in n.known and all(p in n.known for p in parents):
                    n.known.add(child); more = True
        return n.known

    def fixes(n):
        """The number of values of the key that the view fixes."""
        R, known = n.S.ring["s"], n.close()
        if not n.forms:
            return 0
        hidden = [v for (key, _, _), v in R.var.items() if key not in known]
        A, p, row = np.array(n.forms)[:, hidden + list(range(1, 1 + n.S.size["s"]))], R.m, 0
        A = A[A.any(1)]
        for col in range(A.shape[1]):
            at = row + np.nonzero(A[row:, col])[0]
            if len(at):
                A[[row, at[0]]] = A[[at[0], row]]
                A[row] = A[row] * pow(int(A[row, col]), -1, p) % p
                A[at[1:]] = (A[at[1:]] - np.outer(A[at[1:], col], A[row])) % p
                row += 1
            if col == len(hidden) - 1:
                first = row
        return row - (first if hidden else 0)

    def encaps(n, ek, m):
        ct, ss = flow(32, "ct", ek, m), flow(32, "ss", ek, m)
        n.kem[ek, ct] = ss
        n.rule((m,), ss); n.rule((n.sks[ek],), ss)
        return ct, ss

    def decaps(n, dk, ct): return n.kem.get((flow(32, "ek", dk), ct)) or n.F(dk, "reject", ct)

    def signer(n):
        if n.real:
            sk = mldsa.MLDSA87PrivateKey.generate()
            return sk.sign, sk.public_key().public_bytes_raw()
        sk = n.rng.bytes(32)
        n.sks[flow(32, "vk", sk)] = sk
        return (lambda m: flow(32, "sig", sk, m)), flow(32, "vk", sk)

    def valid(n, vk, m, sig):
        if not n.real:
            return vk in n.sks and sig == flow(32, "sig", n.sks[vk], m)
        try:
            mldsa.MLDSA87PublicKey.from_public_bytes(vk).verify(sig, m)
            return True
        except (InvalidSignature, TypeError, ValueError):
            return False
