"""A batch of the packed adder on transfers, with signers that take messages and make the tests of Tables A and B (proofs/nunatak-ot-engine.md).

Run:  python3 transfer_engine_toy.py          (under ten minutes)

Part 1 runs honest batches. Part 2 plays a lying coordinator with cheaters: each play must fail under all rules and work with the rules of its row dropped.
A play on truth works if an honest signer passes on a false output or on a false tagged value. A play on privacy works if the batch passes and the view fits the honest values
but not a twin that gives the same outputs. The equations for the twin follow the draws of the honest signer in this run, so a mask that a dropped rule sets to zero is zero in them too.
Three more moves work under all rules, in a batch that does not pass (section 8, limit 2). Transfers, tags on trees and channels are ideal. Part 3 counts, for real pasts on GF(16), the coins of the honest signers that give the past, under each tuple of values.
"""
import functools
import itertools
import sys
from functools import partial

import numpy as np

import _transfer_engine as E
from _inputs_kit import Net, controls

Q, bad, xor = E.Q, [], partial(functools.reduce, np.bitwise_xor)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def bit(name, i):
    f = lambda v, o: v[name] >> i & 1
    f.value = name
    return f


def small(T, n=140, w=3, order=None, appear=False, leak=False, shared=0, name="small", hide=False):
    """Two adders. X_j has w index bits above one low bit, and the top two bits g of the sum of indices open. V_j, plus g at signer 0, enters late, and the top two bits open under pads z_j.
    X_j, V_j, z_j and a free residue F_j have tags. leak opens an index bit of signer 0. shared adds gates that share one operand. hide puts pads on g."""
    p = E.Program(name, T, lambda j, g: dict(X=g.integers(0, 2 << w, n), V=g.integers(0, 1 << w, n), z=g.integers(0, 4, n), F=g.integers(0, Q, n), **(dict(a=g.integers(0, 4, n)) if hide else {})))
    order = order or range(T)
    x = {j: [p.input(j, n, bit("X", i + 1)) for i in range(w)] for j in range(T)}
    top = w - 2
    if leak:
        p.out("x", x[0][0])
    p.adders("g", order, x, top, appear=appear, pads={j: [p.input(j, n, bit("a", i)) for i in range(2)] for j in range(T)} if hide else None)
    gs = ["g%d" % i for i in range(w - top)][-2:]
    plus = lambda j: lambda o: (o[gs[0]] + 2 * o[gs[1]]) * (j == 0)
    z = {j: [p.input(j, n, bit("z", i)) for i in range(2)] for j in range(T)}
    y = {j: [p.input(j, n, (lambda i, j: lambda v, o: (v["V"] + plus(j)(o)) >> i & 1)(i, j), late=gs) for i in range(w)] for j in range(T)}
    p.adders("w", order, y, w - 2, pads=z)
    if shared:
        pad = {j: p.input(j, n, bit("F", 9)) for j in range(T)}
        p.out("s", functools.reduce(E.Wire.__xor__, [p.gate(x[0][0], p.input(T - 1, n, bit("F", k))) for k in range(shared)] + [pad[0]]))
    for j in range(T):
        p.extra[j] = [("low", n, True, bit("X", 0)), ("wrap", n, True, (lambda j: lambda v, o: (v["V"] + plus(j)(o)) >> w)(j)), ("F", n, False, lambda v, o: v["F"])] + [("V%d" % i, n, True, bit("V", i)) for i in range(w)]
        vs = [("V%d" % i, 1 << i) for i in range(w)]
        p.rel[j] = [([(y[j][i], 1 << i) for i in range(w)] + [("wrap", 1 << w)] + [(k, -c) for k, c in vs], n, plus(j))]
        one = lambda form, key: ([form], n, lambda v: v[key], None)
        p.tags[j][0] = [one([("low", 1)] + [(x[j][i], 2 << i) for i in range(w)], "X"), one(vs, "V"), one([(z[j][i], 1 << i) for i in range(2)], "z"), one([("F", 1)], "F")]
    return p


Y, TIGHT = E.Layout(), E.Layout(K=12, open=12, slack=0, M=120, k0=64, miss=2.0 ** -8)
SHORT, NARROW = E.Layout(K=12, open=12, slack=-4, M=120, k0=64, miss=2.0 ** -8), E.Layout(K=8, open=12, slack=0, M=120, k0=64, miss=2.0 ** -8)  # P is under the opened columns; K is under P - 1.
EDGE = E.Layout(K=8, open=9, slack=0, M=120, k0=64, miss=2.0 ** -7)  # K is P - 1.
P2, P3, P4, SHARED = small(2), small(3), small(4), small(2, shared=3)
ENTER, BARE, OLD, WIRED, ALL = (small(2, n=84, name=k, hide=k in ("enter", "wired", "all")) for k in ("enter", "bare", "old", "wired", "all"))
ENTER.entered, BARE.entered, OLD.old, WIRED.old, WIRED.wired, ALL.old = "X", "X", {3: "F"}, {0: "X"}, {"X"}, {0: "X", 1: "V"}
ALL.wired, ALL.tags = {"X", "V"}, [[t[0][:2]] for t in ALL.tags]
OLD.call = WIRED.call = ALL.call = 1, "small"
T2, T3, LEAK = small(2, n=84), small(3, n=84, order=[1, 0, 2]), small(2, n=84, leak=True, name="leak")
N2 = small(2, n=56)


class Play(E.Batch):
    """A batch with cheaters. They take the coins of the first honest signer, which follow from the view, and copy digests. A message that is refused as ahead of its step is sent again."""

    def __init__(b, net, p, good=(0,), y=Y, number=1, signers=None, profile=None, **more):
        if signers is None:
            ses = E.Session(net, p.T, [np.ones((3, 1))], [[8, 8, 8]])
            signers = [E.Signer(ses, j, profile or [p, ENTER, BARE, OLD, WIRED, ALL], y, corrupt=j not in good) for j in range(p.T)]
        b.signers, b.good, b.bad, b.hooks, b.sent, b.facts, b.wait = signers, list(good), [j for j in range(p.T) if j not in good], {}, {}, [], []
        super().__init__(signers, number, p, hook=b.change, **more)
        b.h, b.c = good[0], b.bad[-1] if b.bad else None
        if None not in b.r.values():
            b.y, b.f, b.C, b.tagged = b.r[b.h].y, b.r[b.h].y.f, b.r.get(b.c), {j: dict(r.vals) for j, r in b.r.items()}
            for c in b.bad:
                b.r[c].coin = b.coin
            for h in b.good:
                b.r[h].make = partial(lambda make, *a: b.again() or make(*a), b.r[h].make)
    def change(b, kind, i, j, x, more):
        x = b.hooks[kind](i, j, x, *more) if kind in b.hooks else x
        b.sent[kind, i, j, *more] = x
        return x
    def give(b, kind, i, j, x, *more):
        x = b.hook(kind, i, j, x, more)
        if x is not None:
            b.wait.append((j, kind, i, x, *more))
            b.again()
    def again(b):
        n = None
        while n != len(b.wait):
            n, b.wait = len(b.wait), [m for m in b.wait if not b.r[m[0]].take(*m[1:]) and b.signers[0].net.refused[-1][2] == "in order"]
    def coin(b, k):
        h = b.r[b.h]
        if ("coin", None, k) in h.box and "coin formed" in h.net.drop:
            return h.box["coin", None, k]
        return E.toss(h.bid, k, [(b.seen["piece", i, k] if i == b.h and "own from memory" not in h.net.drop else b.sent.get(("piece", i, b.h, k), b.seen.get(("piece", i, k))))[1] for i in b.r])
    def echo(b):
        for i in b.good:
            b.seen["echo", i] = x = b.r[i].make("echo")
            [b.give("echo", i, j, x[j]) for j in x or ()]
        for c, h in itertools.product(b.bad, b.good):
            if b.seen["echo", h]:
                b.give("echo", c, h, dict(digest=b.seen["echo", h][c]["digest"], tags=[b.r[c].combine(m, c, 0) for m in b.r[c].m[h]]))
    def run(b, until=None):
        try:
            if None in b.r.values():
                return False
            for name, step in b.steps():
                if name == until:
                    return None
                if not (name in b.at and b.at[name](b)):
                    step()
            b.out = {h: b.r[h].make("pass") for h in b.good}
            return all(b.out.values())
        except (TypeError, KeyError, AttributeError, E.Refused):  # A move that needs a message which an honest signer did not send.
            if not b.signers[0].net.refused:
                raise
            return False
    def false(b):
        """The batch passes, and an output is false for the values under the tags."""
        return bool(b.run()) and any((b.p.clear(b.tagged)[k] != b.out[h]["outputs"][k]).any() for k in b.p.outs for h in b.good)
    def keyed(b, h, vals):
        """The keys of h fit the tags of the cheater on these values."""
        c = b.C
        x = np.concatenate([t[2](vals) for t in b.p.tags[c.j][0]])
        return not ((c.m[h][0][:, :-b.y.r] - b.out[h]["keys"][c.j][0] - c.ses.digits[h][0][:, None] * x) % Q).any()
    def mistagged(b):
        """The batch passes on the outputs of the values that the cheater gave to the circuit, and the keys fit other values and not these."""
        if not b.run():
            return False
        true = b.p.clear({j: r.vals for j, r in b.r.items()})
        return all((true[k] == b.out[b.h]["outputs"][k]).all() for k in true) and b.keyed(b.h, b.tagged[b.c]) and not b.keyed(b.h, b.C.vals)
    def lie(b, key="X", by=8, c=None, add=0):
        """The cheater tags another value at slot 0 than it gives to the adder."""
        r = b.r[b.c if c is None else c]
        b.tagged[r.j][key] = x = r.vals[key].copy()
        x[0] = (x[0] ^ by) + add
        true = r.blocks
        def other(shape):
            keep, r.vals = r.vals, b.tagged[r.j]
            try:
                return true(shape)
            finally:
                r.vals = keep
        r.blocks, r.true = other, true
        return b
    def word(b, cols, secret=None):
        """A word of the row code that is zero on these columns and flips slot 0."""
        s = np.zeros((1, b.y.K + len(cols)), np.int32)
        s[0, 0] = b.f.phi[1] if secret is None else secret
        return b.f.dot(s, b.f.lagrange(np.concatenate([b.y.sec, b.y.col[cols]]), b.y.col))
    def bend(b, a, w):
        b.hooks["sum"] = lambda i, j, x, k: x ^ w[:, :x.shape[1]] if k == a else x
        return b


def last(p): return "g", len(p.gates) - 1
def gap(b):
    """What the linear test of the cheater misses, in each repetition."""
    _, q, _, rhs = b.C.three(b.C.a, b.c, b.C.m1, b.C.m2)
    c = b.y.coefs(q, 2 * b.y.k0 - 1)
    return (rhs * pow(b.y.k0, -1, Q) - c[:, 0] - c[:, b.y.k0]) % Q


def solve(f, A, rhs):
    """One solution of x A = rhs over the field, or None."""
    M = np.hstack([A.T, rhs[:, None]]).astype(np.int32)
    piv, r = [], 0
    for c in range(M.shape[1] - 1):
        nz = np.flatnonzero(M[r:, c])
        if len(nz):
            M[[r, r + nz[0]]] = M[[r + nz[0], r]]
            M[r] = f.mul(M[r], f.inv(M[r, c]))
            rows = np.flatnonzero(M[:, c])
            rows = rows[rows != r]
            M[rows] ^= f.mul(M[rows, c][:, None], M[r][None, :])
            piv.append(c)
            r += 1
            if r == len(M):
                break
    if M[r:, -1].any():
        return None
    x = np.zeros(A.shape[0], np.int32)
    x[piv] = M[:r, -1]
    return x


def bits_solve(A, rhs):
    """One solution over GF(2) of the sum of rows of A that equals rhs. Rows and rhs are integers."""
    basis = {}
    for i, v in enumerate(A):
        m = 1 << i
        while v:
            t = v.bit_length()
            if t not in basis:
                basis[t] = v, m
                break
            v, m = v ^ basis[t][0], m ^ basis[t][1]
    m = 0
    while rhs:
        if rhs.bit_length() not in basis:
            return None
        rhs, m = rhs ^ basis[rhs.bit_length()][0], m ^ basis[rhs.bit_length()][1]
    return m


def twin(b):
    """Other values of the honest signer that give the same outputs, slot by slot."""
    g, h, vals = np.random.default_rng(5), b.h, {j: r.vals for j, r in b.r.items()}
    want, best, found = b.p.clear(vals), {k: v.copy() for k, v in vals[h].items()}, np.zeros(len(vals[h]["X"]), bool)
    for _ in range(200):
        t = b.p.draw(h, g)
        got = b.p.clear({**vals, h: t})
        ok = ~found & (t["X"] >> 1 != vals[h]["X"] >> 1) & np.all([got[k] == want[k] for k in want], 0)
        for k in t:
            best[k][ok] = t[k][ok]
        found |= ok
    return best


def fits(b, vals):
    """True if some coins of the one honest signer give the view on these values. The layout has no more random symbols than opened columns, so secrets fix each row."""
    h, y, f, p, drop = b.r[b.h], b.y, b.f, b.p, b.r[b.h].net.drop
    a, opens = h.a, [(E.columns(y, c), o) for c, o in b.opens]
    J, sym = np.concatenate([c[0] for c, _ in opens]), np.hstack([o["rows"]["sym"] for _, o in opens])
    J, at = np.unique(J, return_index=True)
    sym, lift = sym[:, at], f.lagrange(np.concatenate([y.sec, y.col[J[:y.P]]]), y.col)
    rows, ok, every = np.zeros((a.rows, y.M), np.int32), True, np.arange(y.M)
    def put(sl, sec):
        nonlocal ok
        rows[sl] = f.dot(np.hstack([sec, sym[sl][:, :y.P]]), lift)
        ok &= bool((rows[sl][:, J] == sym[sl]).all())
    for i in a.own:
        put(a.at["in", i], h.spread(p.inputs[i][2](vals, h.outs) ^ h.hat.get(("in", i), 0)))
    par = b.seen["tie", b.h]["par"]
    put(a.at["par"], y.secrets(par) ^ y.secrets(f.dot(E.subsets(y, a, b.h, b.coin(1)), rows[:a.nin])[:, :y.n1]))
    ok &= "parity masks" not in drop or not rows[a.at["par"]].any()
    part, left, pi = {k: v for n in range(len(h.lay)) for k, v in b.seen["layer", b.h, n].items()}, {}, {}
    for l, (x, w, g) in sorted(enumerate(p.gates), key=lambda t: p.depth["g", t[0]]):
        if b.h in g:
            d = E.derive(y, p, a, rows, every)
            u, v = E.mask(y, x, d, y.M), E.mask(y, w, d, y.M)
            both = lambda z, own: xor([E.mask(y, z, b.r[c].d, y.M) for c in b.bad] + [own])
            pi[l] = xor([b.pi[c][l] for c in b.bad if c in g] + [f.mul(both(x, u), both(w, v))])
            for gate, side, S, scale, seen in b.facts:
                if gate == l:
                    pi[l][:, S] ^= seen * (side == 0)
                    ok &= bool((f.mul((u, v)[side % 2][:, S], scale) == seen).all())
            R = part["g", l] ^ pi[l] ^ f.mul(h.row(x), v) ^ f.mul(h.row(w), u)
            sl = a.at["g", l]
            put(slice(sl.start, sl.start + f.n), y.secrets(R[:, :y.n2])[0][None] >> np.arange(f.n)[:, None] & 1)
            left[l] = R ^ f.fold(rows[sl.start:sl.start + f.n].T[None])
    d = E.derive(y, p, a, rows, every)
    ok &= all((E.mask(y, w, d, y.M)[:, :y.n1] == part["out", k]).all() for k, w in p.outs.items() if ("out", k) in part)
    for seen, model in getattr(b, "also", ()):
        ok &= bool((seen == model(d)).all())
    free = [r for r in range(a.rows) if r >= a.nin + y.par and r not in set(a.bit)]  # Their secrets are the unknowns of a linear system.
    base, unit, eqs, rhs = f.dot(np.hstack([np.zeros((len(free), y.K), np.int32), sym[free][:, :y.P]]), lift), lift[:y.K], [], []
    def eq(terms, value):
        """The sum of coefficient times row equals value. A coefficient is a vector over the columns."""
        m, value = np.zeros((len(free) * y.K, y.M), np.int32), value.copy()
        for r, c in terms:
            i = free.index(r)
            m[i * y.K:(i + 1) * y.K] ^= f.mul(unit, c)
            value ^= f.mul(base[i], c)
        eqs.append(m[:, :y.n2]), rhs.append(value[:y.n2])
        return bool(y.inside(value[None], y.n2))
    one, t, c0 = np.ones(y.M, np.int32), b.seen["rows", b.h], b.coin(0)
    zero = lambda r: eq([(r, one)], 0 * one)
    for l in left:
        r = a.at["g", l].start + f.n
        ok &= eq([(r, y.z), (r + 1, y.zx)], left[l][0]) and ("two free rows" not in drop or zero(r + 1))
    for g in p.groups(b.h):
        r, known = a.at["w", g].start, xor([f.dot(w, pi[l]) for l, w in E.chi(y, p, g, c0).items()]) ^ t["prod"][g]
        r = a.at["w", p.groups(b.h)[0]].start if "wide masks apart" in drop else r
        ok &= all([eq([(r + 3 * k, one), (r + 3 * k + 1, y.z), (r + 3 * k + 2, y.zx)], known[k]) for k in range(y.e)])
        if r != a.at["w", g].start:
            [eq([(r + k, one), (a.at["w", g].start + k, one)], 0 * one) for k in range(3 * y.e)]
    (wp, wb), bits, fixed = E.weights(y, a, b.h, c0), rows[a.bit], [r for r in range(a.tested) if r not in free]
    for k in range(y.e):
        r, m = a.at["bit"].start + 2 * k, a.at["prox"].start + k
        ok &= eq([(r, y.z), (r + 1, y.zx)], (y.word(t["bit"]) ^ f.dot(wb, f.mul(bits, bits) ^ bits))[k]) and ("bit mask" not in drop or zero(r) and zero(r + 1))
        ok &= eq([(m, one)] + [(r, wp[k, r] * one) for r in free if r < a.tested], (y.word(t["prox"]) ^ f.dot(wp[:, fixed], rows[fixed]))[k]) and ("proximity mask" not in drop or zero(m))
    for c in range(y.P, len(J)):
        for i in range(len(free)):
            m = np.zeros((len(free) * y.K, 1), np.int32)
            m[i * y.K:(i + 1) * y.K, 0] = unit[:, J[c]]
            eqs.append(m), rhs.append(np.array([base[i, J[c]] ^ sym[free[i], c]]))
    ok = ok and solve(f, np.hstack(eqs), np.concatenate(rhs)) is not None
    return ok and fits_q(b, vals, y.secrets(rows[:a.nin + y.par, :y.n1]), opens)


def fits_q(b, vals, copies, opens):
    """The same for the matrices modulo q."""
    h, y, drop, tie, pol = b.r[b.h], b.y, b.r[b.h].net.drop, b.seen["tie", b.h], b.seen["polys", b.h]
    m = E.Run.__new__(E.Run)
    m.__dict__.update(h.__dict__, vals=vals, corrupt=True, sec=copies, coin=b.coin, masks=[0 * h.masks[0]])
    m.masks = [(tie["y"][0] - E.mmq(E.omega(y, b.p, b.h, 0, b.coin(1)), np.ascontiguousarray(m.blocks(0)[:, :-y.r].T))) % Q]
    ok, a, e1 = "mask blocks" not in drop or not m.masks[0].any(), h.a, m.entries()
    count = E.subsets(y, a, b.h, b.coin(1)) @ copies[:a.nin] + copies[a.nin:]
    e2 = (((count - y.secrets(tie["par"])) // 2)[..., None] >> np.arange(a.hbits) & 1).ravel()
    (_, cq), o = opens[0]
    unit = y.values(E.ntt(np.eye(y.k0, dtype=np.int64)[y.msg:], True))
    inv = np.array(modinv(unit[:, cq]), np.int64)
    def whole(e, sym):
        z = y.values(E.ntt(np.pad(y.grid(e), ((0, 0), (0, y.rand))), True))
        return (z + E.mmq(E.mmq((sym - z[:, cq]) % Q, inv), unit)) % Q
    m1, m2 = whole(e1, o["m1"]["sym"]), np.vstack([whole(e2, o["m2"]["sym"][:a.rows2]), np.zeros((3 * y.r, y.n0), np.int64)])
    ok &= all((m1[:, c[1]] == x["m1"]["sym"]).all() for c, x in opens)
    onh = lambda z: E.ntt(np.pad(z, ((0, 0), (0, -z.shape[1] % y.k0))).reshape(y.r, -1, y.k0)[:, :2].sum(1) % Q)
    for n, (rule, key, v) in enumerate(zip(("mask of P", "mask of Q", "mask of S"), "PQS", m.three(a, b.h, m1, m2))):
        need = (y.values(pol[key]) - v) % Q  # The mask that these values need: its degree, its opened symbols and its law.
        c, d = y.coefs(need, y.n0), y.k0 if key == "P" else 2 * y.k0 - 1
        ok &= not c[:, d:].any() and all((need[:, at[1]] == x["m2"]["sym"][a.rows2 + n * y.r:a.rows2 + (n + 1) * y.r]).all() for at, x in opens)
        ok &= key == "P" or not (onh(c[:, :d]).sum(1) % Q if key == "Q" else onh(c[:, :d])[:, :y.msg]).any()
        ok &= rule not in drop or bool((y.values(pol[key]) == v).all())
        ok &= "degree of masks" not in drop or key == "P" or bool((pol[key][:, y.k0:] == y.coefs(v, 2 * y.k0 - 1)[:, y.k0:]).all())
    if "salts" in drop:
        ok &= all(E.hsh(48, (h.names(("matrix", 1), b.h), 0, int(c) ^ 1), bytes(32), m1[:, c ^ 1]) == o["m1"]["path"][k][0] for k, c in enumerate(cq))
    return ok


def modinv(A):
    n = len(A)
    M = np.hstack([A, np.eye(n, dtype=np.int64)])
    for c in range(n):
        r = c + np.flatnonzero(M[c:, c])[0]
        M[[c, r]] = M[[r, c]]
        M[c] = M[c] * pow(int(M[c, c]), -1, Q) % Q
        for k in range(n):
            M[k] = M[k] if k == c else (M[k] - M[k, c] * M[c]) % Q
    return M[:, n:]


def shows(b):
    """The batch passes, and the view tells the honest values from a twin."""
    if not b.run():
        return False
    b.opens = [(b.coin(3), b.seen["open", b.h])] + getattr(b, "opens", [])
    b.pi = getattr(b, "pi", None) or {c: b.r[c].products() for c in b.bad}
    assert fits(b, b.r[b.h].vals), "the model of the view misses the true values"
    return not fits(b, twin(b))


def quiet(net, how):
    """Cheaters that follow the steps and only look, or ask twice."""
    b = Play(net, {"groups": T3, "request": LEAK, "narrow": N2, "edge": N2}.get(how, T2), y={"short": SHORT, "narrow": NARROW, "edge": EDGE}.get(how, TIGHT), profile=[T2] if how == "request" else None, layout=SHORT if how == "layout" else None)
    if how == "request":
        return bool(b.run()) and bool((b.C.outs["x"] == b.r[0].vals["X"] >> 1 & 1).all())
    if how == "columns":
        def again(b):
            h, c, coms = b.r[0], b.C, list(b.seen["coms", 1])
            coms[3] = E.hsh(48, c.names(("coin", 3), 1), c.salts[3], bytes(32))
            took = h.take("coms", 1, coms) and h.take("piece", 1, (c.salts[3], bytes(32)), 3)
            o = h.make("open")
            h.take("coms", 1, b.seen["coms", 1]), h.take("piece", 1, b.seen["piece", 1, 3], 3)
            b.cast("open")
            if b.seen["open", 0] is None:
                b.seen["open", 0] = o
                b.give("open", 0, 1, o)
            elif took:
                b.opens = [(E.toss(h.bid, 3, [b.seen["piece", 0, 3][1], bytes(32)]), o)]
            return True
        b.at["open"] = again
    if how == "layer":
        def again(b):
            h, key, w = b.r[0], ("sum", None, ("g", 0)), b.word(np.arange(0))
            b.parts(1)
            true, first = h.box[key], b.seen["layer", 0, 1]
            took = h.take("sum", None, true ^ w[:, :b.y.n2], ("g", 0))
            second = h.make("layer", 1)
            h.take("sum", None, true, ("g", 0))
            h.make("layer", 1)
            if second and took:
                x, v, _ = b.p.gates[1]
                e = b.y.public(np.eye(1, b.y.slots, dtype=np.int64)[0])
                b.also = [(first["g", 1] ^ second["g", 1], lambda d: b.f.mul(e, E.mask(b.y, x, d, b.y.M) ^ E.mask(b.y, v, d, b.y.M)))]
            return True
        b.at["parts", 1] = again
    if how == "transfers":
        def look(b):  # The sum of the flips of two gates counts as read only if it is the sum of the honest rows.
            fl, e = b.seen["flips", 0, 1].reshape(-1, b.y.M, b.f.n).astype(np.int32), b.p.edges(0, 1)
            seen, model = b.f.fold(fl[0] ^ fl[1]), lambda d: (E.mask(b.y, b.p.gates[e[0]][0], d, b.y.M) ^ E.mask(b.y, b.p.gates[e[1]][0], d, b.y.M))[0]
            b.also = [(seen, model)] if (seen == model(b.r[0].d)).all() else []
        b.at["corr"] = look
    return shows(b)


def read(b, total, S, d):
    clean = np.setdiff1d(np.arange(b.y.M), S)[:d]
    return total ^ b.f.dot(total[:, clean], b.f.lagrange(b.y.col[clean], b.y.col))


def rush(net, how):
    """A sender adds errors that copy symbols of the honest receiver, reads them from a row that shows, and takes them back."""
    b = Play(net, S2 if how == "shared" else T2, y=TIGHT)
    h, c, y, f, S = b.r[0], b.C, b.y, b.f, np.arange(100, 103 if how == "few" else 120)
    gates, scale = ([0], [1]) if how != "shared" else (list(range(len(b.p.gates) - 3, len(b.p.gates))), [0, 0, 0])
    def errors(i, j, x):
        x, e = x.reshape(-1, y.M, f.n).copy(), b.p.edges(0, 1)
        for l, k in zip(gates, scale) if i == 1 else ():
            x[e.index(l), S] ^= k
        return x.ravel()
    b.hooks["corr"] = errors
    def learn(l, k, err):
        b.pi = getattr(b, "pi", None) or {1: c.products()}
        c.pi[l] = c.pi[l] ^ err
        b.facts.append((l, 0, S, k, err[:, S]))
    def from_rows(mine):
        g = b.p.groups()[0]
        err = read(b, b.seen["rows", 0]["prod"][g] ^ mine["prod"][g], S, y.n2)
        learn(0, 1, f.mul(err[:1], f.inv(E.chi(y, b.p, g, b.coin(0))[0][0, 0])))
        return {**mine, "prod": {g: mine["prod"][g] ^ err}}, g
    def send(t):
        c.test = c.sent["rows",] = t
        b.give("com", 1, 0, E.hsh(48, c.names("test", 1), *c.flat(t)))
    def late(b):
        b.cast("com", who=[0]), c.make("com"), b.cast("rows", who=[0])
        send(from_rows(c.test)[0])
        b.give("rows", 1, 0, c.test)
        return True
    def swap(b):
        b.cast("rows", who=[0])
        t, g = from_rows(c.test)
        if how == "again":
            send(t)
        if how == "sum":
            h.take("prod", None, {g: b.seen["rows", 0]["prod"][g] ^ t["prod"][g]})
        b.give("rows", 1, 0, t if how in ("swap", "again") else c.test)
        return True
    def layer(b):
        b.cast("com", who=[0]), c.make("com"), b.parts(0)
        learn(0, 1, read(b, b.seen["layer", 0, 0]["g", 0] ^ b.seen["layer", 1, 0]["g", 0], S, y.n2))
        pi, c.products = c.pi, lambda: c.pi
        b.cast("com", who=[1])
        b.at["parts", 0] = lambda b: b.parts(0, [1]) or True
        return True
    def after(b):
        b.cast("piece", 0)
        w = E.chi(y, b.p, b.p.groups()[0], b.coin(0))
        A = np.array([w[l][:, 0] for l in gates])
        scale[:] = list(solve(f, A[:2], A[2])) + [1]
        b.pairs("corr", lambda i, j: i == 1)
        return True
    def back(b):
        b.parts(0)
        for l, k in zip(gates, scale):
            learn(l, k, read(b, b.seen["layer", 0, 0]["g", l] ^ b.seen["layer", 1, 0]["g", l], S, y.n2))
        b.parts(0, [1])
        return True
    if how == "late":
        b.at.update(com=late, rows=lambda b: True)
    elif how == "layer":
        b.at["com"] = layer
    elif how == "shared":
        b.at.update({"corr": lambda b: b.pairs("corr", lambda i, j: i == 0) or True, "coin0": after, ("parts", 0): back})
    else:
        b.at["rows"] = swap
    return shows(b)


S2, TURNED = small(2, n=84, shared=3), small(2, n=84, shared=3, name="turned")
TURNED.gates[-3:] = [(w, x, g) for x, w, g in TURNED.gates[-3:]]


def known(net, how):
    """The last coin is known ahead, and a false output is zero on its columns."""
    b = Play(net, P2)
    h, c = b.r[0], b.C
    b.bend(("out", "w1"), b.word(E.columns(b.y, E.toss(h.bid, 3, [bytes(32)]))[0]))
    same = lambda i, j, x, k: b.seen["piece", 0, 3] if (i, k) == (1, 3) else x
    if how == "copy":
        b.hooks.update(coms=lambda i, j, x: x[:3] + b.seen["coms", 0][3:] if i == 1 else x, piece=same)
    if how == "other":
        b.hooks["piece"] = same
    if how == "named":
        b.at["coin3"] = lambda b: h.take("coin", None, E.toss(h.bid, 3, [bytes(32)]), 3) and False
    if how == "own":
        b.at["open"] = lambda b: b.give("piece", 0, 0, (c.salts[3], c.pieces[3]), 3)
    if how == "again":
        def again(b):
            b.cast("piece", 3, who=[0])
            c.pieces[3] = b.seen["piece", 0, 3][1]
            b.cast("coms", who=[1]), b.cast("piece", 3, who=[1])
            return True
        b.at["coin3"] = again
    return b.false()


def lone(n=140):
    """One gate of signers 1 and 2, so that signer 0 has no product."""
    p = E.Program("lone", 3, lambda j, g: dict(X=g.integers(0, 2, n)))
    x = [p.input(j, n, bit("X", 0)) for j in range(3)]
    p.out("o", p.gate(x[1], x[2]))
    for j in range(3):
        p.tags[j][0] = [([[(x[j], 1)]], n, lambda v: v["X"], None)]
    return p


def no_bits(net, how, p=P2):
    """The secrets of a mask pair are no bits, so that its two parts do not match."""
    b = Play(net, p)
    h, c, y, f = b.r[0], b.C, b.y, b.f
    def craft(coin):
        at, n = c.a.at[last(b.p)].start, f.n
        wb = E.weights(y, c.a, c.j, coin)[1][:, [c.a.bit.index(at + t) for t in range(n)]] if coin else np.zeros((y.e, n), np.int32)
        image = lambda t, a: functools.reduce(lambda s, v: s << n | int(v), [*f.mul(wb[:, t], f.mul(a, a) ^ a), f.mul(f.phi[f.psi[1 << t]], a), f.mul(1 << t, a)], 0)
        m = bits_solve([image(t, np.int32(1 << i)) for t in range(n) for i in range(n)], int(f.phi[1]) << n)
        rows = c.rows.copy()
        for t in range(n):
            rows[at + t] ^= b.word(np.arange(0), m >> t * n & f.size - 1)[0]
        c.commit(rows)
    def root_late(b):
        b.cast("piece", 0), craft(b.coin(0)), b.cast("root", who=[c.j])
        return True
    def coms_late(b):
        b.cast("piece", 0, who=[0])
        c.pieces[0] = bytes(xor([np.frombuffer(x, np.uint8) for x in [b.seen["piece", 0, 0][1]] + [b.r[j].pieces[0] for j in b.bad[:-1]]]))
        b.cast("coms", who=b.bad), b.cast("piece", 0, who=b.bad)
        return True
    def zero(b):
        b.cast("com", who=[0]), c.make("com")
        c.test["bit"] = 0 * c.test["bit"]
        b.give("com", 1, 0, E.hsh(48, c.names("test", 1), *c.flat(c.test)))
        return True
    if how == "root":
        b.at.update(root=lambda b: b.cast("root", who=range(c.j)) or True, coin0=root_late)
    elif how == "coms":
        craft(E.toss(h.bid, 0, [bytes(32)]))
        b.at.update(coms=lambda b: b.cast("coms", who=[0]) or True, coin0=coms_late)
    else:
        craft(None)
        b.at.update({"com": zero} if how == "zero" else {})
    return b.false()


LONE = lone()


def far(net, how):
    """A committed row is far from the code, so that a false sum fits each column."""
    b = Play(net, P2)
    c, y, f = b.C, b.y, b.f
    rows = c.rows.copy()
    rows[c.a.at[last(b.p)].start + f.n] ^= f.mul(b.word(np.arange(0))[0], f.inv(y.z))
    c.commit(rows)
    def long(b):
        b.cast("com", who=[0]), c.make("com")
        c.test["prox"] = f.dot(E.weights(y, c.a, 1, b.coin(0))[0], rows[:c.a.tested]) ^ rows[c.a.at["prox"]]
        b.give("com", 1, 0, E.hsh(48, c.names("test", 1), *c.flat(c.test)))
        return True
    b.at.update({"com": long} if how == "long" else {})
    return b.false()


def tries(n):
    def mark(f): return lambda net, how: any(f(net, how) for _ in range(n))
    return mark


def sums(net, how):
    b = Play(net, P3 if how == "outsider" else P2)
    a = {"output": ("out", "w1"), "gate": last(b.p), "outsider": ("g", max(l for l, g in enumerate(b.p.gates) if g[2] == (1, 2) or how != "outsider"))}[how]
    return b.bend(a, b.word(np.arange(0))).false()


def long_sum(net, how):
    """A sum of degree below M + K has the true values on all columns and a false one at a secret point."""
    b = Play(net, P2)
    a, e = ("out", "w1") if how == "output" else last(b.p), b.f.phi[1] * (np.arange(b.y.K) == 0)
    b.hooks["sum"] = lambda i, j, x, k: np.hstack([b.y.word(x), b.y.secrets(x) ^ e]) if k == a else x
    return b.false()


def copies(net, how):
    """The matrix and the tags hold one index bit, and the adder another."""
    b = Play(net, P2, layout=E.Layout(parities=1) if how == "few" else None).lie()
    c, y, true = b.C, b.y, b.C.entries
    place = int(c.a.places(y, b.p, 5)[0])
    row, fix = place // y.K, []
    def entries():
        e = true()
        e[[place] + fix] ^= 1
        return e
    c.entries = entries
    def tie(b):
        real, c.rows = c.rows, c.rows.copy()
        c.rows[row] ^= b.word(np.arange(0), 1)[0]
        if how == "long":  # Parity rows of degree below M + K have the true values on all columns, and the secrets that the copies need.
            sub = E.subsets(y, c.a, 1, b.coin(1))
            whole = b.f.dot(sub, real[:c.a.nin]) ^ real[c.a.at["par"]]
            b.hooks["tie"] = lambda i, j, x: {**x, "par": np.hstack([whole, y.secrets(x["par"])])} if i == 1 else x
    def wide(b):
        c.a = c.plan[1] = E.Plan(y, b.p, 1, c.ses.shapes, 23)
        b.hooks["tie"] = lambda i, j, x: {**x, "hbits": 23} if i == 1 else x
    def late(b):
        b.cast("piece", 1)
        fix.extend((c.a.nin + np.flatnonzero(E.subsets(y, c.a, 1, b.coin(1))[:, row])) * y.K)
        b.cast("first", who=[1])
        return True
    b.at.update({"few": {}, "row": dict(tie=tie), "long": dict(tie=tie), "wide": dict(tie=wide), "late": dict(first=lambda b: b.cast("first", who=[0]) or True, coin1=late)}[how])
    return b.false()


def claim(net, how):
    """The tags hold another value than the matrix, and the combination follows the tags."""
    b = Play(net, P2).lie()
    c, y = b.C, b.y
    mq = slice(c.a.rows2 + y.r, c.a.rows2 + 2 * y.r)
    def polys(change): b.hooks["polys"] = lambda i, j, x: {**x, "Q": change(x["Q"].copy(), gap(b))} if i == 1 else x
    def shift(q, g):
        b.gap, q[:, 0] = g, (q[:, 0] + g) % Q
        return q
    def long(q, g):
        q, g = np.pad(q, ((0, 0), (0, y.n0 + 1 - q.shape[1]))), g * pow(1 - pow(10, -y.n0, Q), -1, Q) % Q  # It adds g (1 - (x / 10)^n0), which is zero on all columns.
        q[:, y.n0] = -g * pow(10, -y.n0, Q) % Q
        return shift(q, g)
    def vanish(q, g):
        z = np.ones(1, np.int64)
        for e in E.columns(y, b.coin(3))[1]:
            z = (np.append(0, z) - np.append(z, 0) * (10 * pow(10, (Q - 1) // y.n0 * int(e), Q) % Q)) % Q
        q[:, :len(z)] = (q[:, :len(z)] + (g * pow(int(z[0]), -1, Q) % Q)[:, None] * z) % Q
        return q
    def forged(i, j, x):
        if i == 1:
            c.m2[mq] = (c.m2[mq] + b.gap[:, None]) % Q
            t, at = c.grow(2, c.m2), E.columns(y, b.coin(3))[1]
            x = {**x, "m2": {**t.open(at), "root": t.root} if how == "root" else {**x["m2"], "sym": c.m2[:, at]}}
        return x
    def tie_late(b):
        b.cast("piece", 2)
        t = c.make("tie")
        c.m2[mq] = (c.m2[mq] + gap(b)[:, None]) % Q
        c.t2 = c.grow(2, c.m2)
        b.give("tie", 1, 0, {**t, "root": c.t2.root})
        return True
    if how in ("shift", "paths", "root"):
        polys(shift)
    if how in ("paths", "root"):
        b.hooks["open"] = forged
    if how == "long":
        polys(long)
    if how == "late":
        polys(vanish)
        b.at.update(polys=lambda b: b.cast("polys", who=[0]) or True, coin3=lambda b: b.cast("piece", 3) or b.cast("polys", who=[1]) or True)
    if how == "tie":
        b.at.update(tie=lambda b: b.cast("tie", who=[0]) or True, coin2=tie_late)
    return b.false()


def guess(b, digits):
    """The combination follows the matrix, and the tags are moved by a guess of the digits of the trees that hold the false value."""
    c, lie = b.C, b.C.blocks
    def tie(b): c.blocks = c.true
    def tags(i, j, x):
        if i == b.c:
            move = E.mmq(E.omega(b.y, b.p, i, 0, b.coin(1)), np.ascontiguousarray((c.true(0) - lie(0))[:, :-b.y.r].T % Q))
            x = {**x, "tags": [(x["tags"][0] + np.array(digits)[:, None] * move.T) % Q]}
        return x
    b.at["tie"], b.hooks["echo"] = tie, tags
    return b


def tags(net, how):
    if how == "plain":
        return guess(Play(net, P2).lie(), [1, 2, 3]).false()
    if how == "sum":
        return any(guess(Play(net, T2, y=TIGHT).lie(), [3, 4, 3 + k % 2]).mistagged() for k in range(24))
    if how == "late":
        b = Play(net, P2)
        c = b.C
        def late(b):
            b.cast("piece", 1)
            w, x = E.omega(b.y, b.p, 1, 0, b.coin(1))[:, -3:], c.blocks(0)
            x[0, -5:-2] = (x[0, -5:-2] + np.cross(w[0], w[1])) % Q
            c.m, b.tagged[1]["F"] = {0: [c.ses.tag(1, 0, c.bid, 0, np.repeat(x, 3, 0))]}, x[0, c.spans(1, 0)[3]]
            return True
        b.at.update(tags=lambda b: b.r[0].make("tags", 1), coin1=late)
        return b.mistagged()
    first, found, number = Play(net, T2, y=TIGHT), [], 1
    join = functools.cache(lambda k: Play(net, T2, y=TIGHT, signers=first.signers, number=k))
    [join(k) for k in [*range(2, 26), 99] if how == "joined"]  # All numbers join while the session lives.
    for t in range(3):
        for d in range(8):
            number += 1
            b = join(number)
            if b.r[0] is None:
                return False
            c = guess(b.lie(), [d * (k == t) for k in range(3)]).C
            def one(b):
                c.m = {0: [c.ses.tag(1, 0, c.bid, 0, np.vstack([c.blocks(0) if k == t else c.true(0) for k in range(3)]))]}
                return b.r[0].make("tags", 1)
            b.at["tags"] = one
            if b.run():
                found.append(d)
                break
    return len(found) == 3 and join(99).r[0] is not None and guess(join(99).lie(), found).mistagged()


def entries(net, how):
    """Entries that meet the equations with a value outside its range, or on other masked bits."""
    b = Play(net, P2)
    c, y, true = b.C, b.y, b.C.entries
    c.vals["V"][0] = b.tagged[1]["V"][0] = 1
    late = [i for i in c.a.own if b.p.inputs[i][3]]
    if how in ("low", "zeros"):
        b.lie("X", 0, add=4)
        c.entries = lambda: true() + 4 * (np.arange(c.a.n1) == c.a.ent["low"].start)
        def zeros(i, j, x):
            s = x["S"].copy()
            low = E.ntt((s[:, :y.k0] + np.pad(s[:, y.k0:], ((0, 0), (0, 1)))) % Q)
            low[:, y.msg:] = 0
            s[:, :y.k0] = (s[:, :y.k0] - E.ntt(low, True)) % Q
            return {**x, "S": s} if i == 1 else x
        b.hooks.update({"polys": zeros} if how == "zeros" else {})
        return b.mistagged()
    b.lie("V", 2 if how == "late" else 4)
    def other():
        keep, c.vals = c.vals, b.tagged[1]
        try:
            return true()
        finally:
            c.vals = keep
    c.entries = other
    if how == "late":
        c.vals["V"][0], b.tagged[1]["V"][0] = 0, 2
        c.sec[c.a.at["in", late[0]].start, 0] = 0
        c.commit()
        def two(b):
            b.seen["layer", 1, b.p.depth["in", late[0]]]["in", late[0]][0] = 2
        b.at["sums", b.p.depth["in", late[0]]] = two
        return b.mistagged()
    def hats(b):
        hat = {a[1]: x.copy() for a, x in c.hat.items() if a[0] == "in"}
        hat[late[2]][0] ^= 1
        c.make("tie")["hats"] = hat
        b.cast("tie", who=[0]), b.give("tie", 1, 0, c.sent["tie",])
        return True
    b.at["tie"] = hats
    return b.false()


def faces(net, how):
    """A cheater shows one tagged value to one honest signer and another to the other."""
    b = Play(net, P3, good=(0, 1))
    c, two = b.C, E.Run.__new__(E.Run)
    other = {**c.vals, "F": (c.vals["F"] + 1) % Q}
    def tag(b):
        [b.r[i].make("tags", j) for i in b.r for j in b.r if i != j and (i, j) != (2, 1)]
        keep, c.vals = c.vals, other
        c.make("tags", 1)
        c.vals = keep
        return True
    def split(b):
        c.absorb(len(c.lay))
        two.__dict__.update(c.__dict__, vals=other, sent=dict(c.sent))
        b.hooks.update({k: partial(lambda k, i, j, x: two.make(k) if (i, j) == (2, 1) else x, k) for k in ("first", "tie", "polys", "open")})
    b.at.update(tags=tag, first=split)
    return bool(b.run()) and b.keyed(0, c.vals) and b.keyed(1, other) and not b.keyed(0, other) and not b.keyed(1, c.vals)


def twice(net, how):
    """One number is joined twice, so all draws repeat."""
    b = Play(net, T2, y=TIGHT)
    b.run()
    return Play(net, T2, y=TIGHT, signers=b.signers).bend(("out", "w1"), b.word(E.columns(b.y, b.coin(3))[0])).false()


def resend(net, how):
    """New flips after coin 1, on three gates that share an operand of the honest sender. The errors cancel in the product test, and the receiver reads them from the first layer."""
    b = Play(net, TURNED, y=TIGHT)
    h, c, y, f, S, e = b.r[0], b.C, b.y, b.f, np.arange(100, 120), TURNED.edges(1, 0)
    gates, scale = list(range(len(TURNED.gates) - 3, len(TURNED.gates))), [0, 0, 0]
    def coin(b):
        b.cast("piece", 0)
        w = E.chi(y, TURNED, TURNED.groups()[0], b.coin(0))
        A, d = np.array([w[l][:, 0] for l in gates]), np.zeros((len(e), y.M, f.n), np.int8)
        scale[:] = list(solve(f, A[:2], A[2])) + [1]
        for l, k in zip(gates, scale):
            d[e.index(l), S] = int(k) >> np.arange(f.n) & 1
        took, again = h.take("flips", 1, b.seen["flips", 1, 0] ^ d.ravel()), h.make("corr", 1)
        if took and again is not None:
            known, true = f.fold(d * again.reshape(d.shape)), c.products
            c.products = lambda: {l: v ^ known[e.index(l)] if l in gates else v for l, v in true().items()}
            b.at["parts", 0] = back
        return True
    def back(b):
        b.parts(0)
        for l, k in zip(gates, scale):
            err = read(b, b.seen["layer", 0, 0]["g", l] ^ b.seen["layer", 1, 0]["g", l], S, y.n2)
            c.pi[l] = c.pi[l] ^ err
            b.facts.append((l, 1, S, k, err[:, S]))
        b.pi = {1: c.pi}
        b.parts(0, [1])
        return True
    b.at["coin0"] = coin
    return shows(b)


def solve_q(A, rhs):
    """One solution of A x = rhs modulo q, with free unknowns set to zero."""
    M, piv = np.hstack([A, rhs[:, None]]) % Q, []
    for c in range(A.shape[1]):
        r = len(piv)
        nz = np.flatnonzero(M[r:, c])
        if len(nz):
            M[[r, r + nz[0]]] = M[[r + nz[0], r]]
            M[r] = M[r] * pow(int(M[r, c]), -1, Q) % Q
            rows = np.flatnonzero(M[:, c])
            rows = rows[rows != r]
            M[rows] = (M[rows] - M[rows, c][:, None] * M[r]) % Q
            piv.append(c)
    x = np.zeros(A.shape[1], np.int64)
    x[piv] = M[:len(piv), -1]
    return x


def regrow(net, how):
    """The first root and the polynomials are asked for again. The symbols are new and the masks are not, so differences show the bits of the honest input, on which the output says nothing."""
    p, y, seen = E.Program("and", 2, lambda j, g: dict(X=g.integers(0, 2, 84) * (j == 0))), E.Layout(K=12, open=12, slack=0, M=120, k0=128, miss=2.0 ** -8), []
    x = [p.input(j, 84, bit("X", 0)) for j in range(2)]
    p.out("o", p.gate(*x))
    for j in range(2):
        p.tags[j][0] = [([[(x[j], 1)]], 84, lambda v: v["X"], None)]
    b = Play(net, p, y=y)
    h, c = b.r[0], b.C
    def polys(b):
        b.cast("polys")
        seen.extend([b.seen["polys", 0]] + [h.make("first") and h.make("polys") for _ in range(3)])
        return True
    b.at["polys"] = polys
    if not b.run() or None in seen:
        return False
    a, N, c1, (wp, wb) = c.plan[0], 2 * y.k0, c.claim(0)[0], E.weights_q(y, c.plan[0], 0, b.coin(2))
    unit = y.values(E.ntt(np.eye(y.k0, dtype=np.int64), True))[:, :N]
    less, A, rhs = lambda s, k: (y.values(s[k]) - y.values(seen[-1][k]))[:, :N], [], []
    B = np.vstack([np.vstack([w[i] * unit[y.msg:] % Q for i in range(a.rows1)]).T for r in range(y.r) for w in (wp[r], y.spread(c1[r])[:, :N])])
    for s in seen[:-1]:
        new = solve_q(B, np.concatenate([less(s, k)[r] for r in range(y.r) for k in "PQ"]))
        d = E.mmq(new.reshape(a.rows1, y.rand), np.ascontiguousarray(unit[y.msg:]))
        for r in range(y.r):
            A.append(np.vstack([2 * wb[r, i] * d[i] % Q * unit % Q for i in range(a.bitrows)]).T)
            rhs.append(less(s, "S")[r] - sum(wb[r, i] * (d[i] * (d[i] - 1) % Q) % Q for i in range(a.bitrows)))
    e = solve_q(np.vstack(A), np.concatenate(rhs)).reshape(a.bitrows, y.k0)[:, :y.msg].ravel()
    return bool((c.gather(e[:a.nin * y.K].reshape(-1, y.K), 84) == h.vals["X"]).all())


def late_sum(net, how):
    """The last sum comes after coin 4. In "own" the honest roots and polynomials come after it too."""
    b, key, held = Play(net, P2), ("out", "w1"), []
    b.hooks["sum"] = lambda i, j, x, k: held.append(x) if (j, k) == (0, key) else x
    def give(b):
        b.r[0].take("sum", None, held[0] ^ b.word(E.columns(b.y, b.coin(3))[0])[:, :b.y.n1], key)
        [b.cast(k, who=[0]) for k in ("first", "tie", "polys") if how == "own"]
    b.at["open"] = give
    b.at.update({k: partial(lambda k, b: b.cast(k, who=[1]) or True, k) for k in ("first", "tie", "polys") if how == "own"})
    return b.false()


def not_bits(net, how):
    """A copy with the value 2 for a bit 0, or copies that differ with an h' that is no number of bits."""
    if how == "h":
        b = Play(net, P2).lie()
        c = b.C
        place, true = int(c.a.places(b.y, b.p, 5)[0]), c.entries
        c.entries = lambda: true() ^ (np.arange(c.a.n1) == place)
        c.split = lambda h: (h[..., None] * (np.arange(c.a.hbits) == 0)).ravel() * (h.ravel() >> c.a.hbits > 0).repeat(c.a.hbits) + E.Run.split(c, h) * (h.ravel() >> c.a.hbits == 0).repeat(c.a.hbits)
        return b.false()
    b = Play(net, P2, values={1: dict(X=np.zeros(140, np.int64))}).lie("X", 0, add=4)
    c = b.C
    place, true = int(c.a.places(b.y, b.p, 3)[0]), c.entries
    c.entries = lambda: true() + 2 * (np.arange(c.a.n1) == place)
    return b.mistagged()


def through(net, how):
    """A gate (x_0 XOR x_1) AND y opens, where y is the cheater's. Its graph joins the honest signers through the cheater only."""
    p = E.Program("through", 3, lambda j, g: dict(X=g.integers(0, 2, 84) | (j == 2)))
    x = [p.input(j, 84, bit("X", 0)) for j in range(3)]
    p.out("g", p.gate(x[0] ^ x[1], x[2]))
    for j in range(3):
        p.tags[j][0] = [([[(x[j], 1)]], 84, lambda v: v["X"], None)]
    b = Play(net, p, good=(0, 1), y=TIGHT)
    if not b.run():
        return False
    y, f = b.y, b.f
    o = f.unpack(y.secrets((b.seen["layer", 0, 0]["g", 0] ^ b.C.sent["share", 0])[:, :y.n2])) ^ f.unpack(f.mul(y.secrets(b.seen["layer", 0, 1]["out", "g"]), f.phi[-1]))
    return bool((o.ravel() == b.r[0].vals["X"]).all())


def poles(b, scale=1):
    """Corrections on the first gate carry a pole at each secret point, and the batch stalls after the test rows. Gives the bits that the residues of their sum show."""
    y, f, g = b.y, b.f, b.p.groups()[0]
    a = xor([f.inv(y.col ^ s) for s in y.sec]) * scale
    b.hooks["corr"] = lambda i, j, m: m ^ np.pad(np.repeat(a, f.n), (0, len(m) - y.M * f.n)) * (i == 1)
    b.run(until=("parts", 0))
    total, d = f.mul(b.seen["rows", 0]["prod"][g] ^ b.seen["rows", 1]["prod"][g], y.z)[:1, :y.n2 + y.K], y.sec[:, None] ^ y.sec[None, :]
    np.fill_diagonal(d, 1)
    u = f.mul(f.dot(total, f.lagrange(y.col[:y.n2 + y.K], y.sec)), f.inv(f.mul(f.prod(d), E.chi(y, b.p, g, b.coin(0))[0][0, 0])))
    return f.unpack(f.mul(u, f.phi[-1])).ravel()


def stalled(net, how):
    """Moves under all rules in a padded batch that does not pass. how ends in "plain" for the same run with no error."""
    b = Play(net, ENTER, y=TIGHT)
    h, y, f, on = b.r[0], b.y, b.f, not how.endswith("plain")
    if how.startswith("poles"):
        return bool((poles(b, on) == h.vals["X"] >> 1 & 1).all()) and not net.refused
    if how.startswith("squares"):  # The share of the honest receiver takes the square of its row, which is a word of the product code.
        b.hooks["corr"] = lambda i, j, m: m ^ np.pad(np.tile(1 << np.arange(f.n), y.M), (0, len(m) - y.M * f.n)).astype(m.dtype) * (on and i == 1)
    else:
        b.bend(("g", 0), b.word(np.arange(0)) * on)
    true = b.p.clear(b.tagged)
    return not b.run() and ("open",) in h.sent and net.refused[0][2] == "gates fit" and any((true[k] != h.outs[k]).any() for k in true)


def entered(net, how):
    """A batch stalls after the test rows, which show a bit of an entered value in each slot, and a second batch takes this value. In "again" an earlier batch on this value is asked for its pass a second time."""
    b, p = Play(net, T2, y=TIGHT), WIRED if "old" in how else ENTER
    b.signers[0].lasting["X"] = x = b.r[0].vals["X"]
    if "old" in how:
        b.run(), b.C.keep()
    if "again" in how:
        first = Play(net, p, y=TIGHT, signers=b.signers, number=4)
        assert first.run()
    if how == "bare":  # Two batches pass, and outputs with no pad show the entered index.
        got = []
        for k in (0, 1):
            b = Play(net, BARE, y=TIGHT, signers=b.signers, number=2 + k, values={1: dict(X=np.full(84, 2 * k))})
            if not b.run():
                return False
            got.append(b.out[0]["outputs"]["g0"] + 2 * b.out[0]["outputs"]["g1"])
        return bool((2 * got[0] + (got[0] != got[1]) == x >> 1).all())
    b = Play(net, p, y=TIGHT, signers=b.signers, number=2)
    assert (poles(b) == x >> 1 & 1).all()
    if how == "session":
        ses = E.Session(net, 2, [np.ones((3, 1))], [[8, 8, 8]])
        b.signers = [E.Signer(ses, j, [p], TIGHT, corrupt=j == 1, before=b.signers[j]) for j in range(2)]
    if "again" in how:
        first.r[0].make("pass")
    b = Play(net, p, y=TIGHT, signers=b.signers, number=3)
    return bool(b.run()) and bool((b.out[0]["values"]["X"] == x).all())


def stored(net, how):
    """The request names other entries for an old block, and the tags show the stored ones."""
    b = Play(net, T2, y=TIGHT)
    b.run(), b.C.keep()
    x = b.r[0].vals["F"]
    b = Play(net, OLD, y=TIGHT, signers=b.signers, number=2, values={0: dict(F=0 * x)})
    passed, c = b.run(), b.C
    if how == "honest":
        o, v, d = b.out[0], c.vals, c.ses.digits
        tags = not ((c.m[0][0][:, :-b.y.r] - o["keys"][1][0] - d[0][0][:, None] * np.concatenate([t[2](v) for t in b.p.tags[1][0]])) % Q).any()
        return passed and (o["values"]["F"] == x).all() and tags and all((b.p.clear({0: o["values"], 1: v})[k] == o["outputs"][k]).all() for k in b.p.outs)
    d, w = c.ses.digits[1][0], E.omega(b.y, b.p, 0, 0, b.coin(1))[:, -84:]
    left = (b.seen["echo", 0][1]["tags"][0] - c.combine(c.keys(0, 0), 0, 0) - d[:, None] * b.seen["tie", 0]["y"][0].T) % Q
    return bool(d.any() and (left == d[:, None] * E.mmq(w, x[:, None]).T % Q).all())


def off(net, how):
    """Product rows that are false by a word of the code."""
    b = Play(net, T2, y=TIGHT)
    def com(b):
        b.cast("com", who=[0]), b.C.make("com")
        b.C.test["prod"] = {g: x ^ b.word(np.arange(0)) for g, x in b.C.test["prod"].items()}
        b.give("com", 1, 0, E.hsh(48, b.C.names("test", 1), *b.C.flat(b.C.test)))
        return True
    b.at["com"] = com
    return shows(b)


def zero_subset(v, k=18):
    """A subset of 4k columns of v, which has two rows, with the sum zero modulo q."""
    def sums(x):
        out = np.zeros((2, 1), np.int64)
        for c in x.T:
            out = np.hstack([out, (out + c[:, None]) % Q])
        return out
    def merge(a, b, t):
        o = np.argsort(b[0])
        lo, hi = (np.searchsorted(b[0][o], (t - a[0]) % Q, side) for side in ("left", "right"))
        i, j = np.repeat(np.arange(len(lo)), hi - lo), o[np.concatenate([np.arange(l, h) for l, h in zip(lo[hi > lo], hi[hi > lo])])]
        return i, j, (a[1][i] + b[1][j]) % Q
    L = [sums(v[:, i * k:(i + 1) * k]) for i in range(4)]
    for t in range(1, 9):
        (i1, j1, s1), (i2, j2, s2) = merge(L[0], L[1], t), merge(L[2], L[3], Q - t)
        both, n, m = np.intersect1d(-s1 % Q, s2, return_indices=True)
        if len(both):
            return np.array([z >> b & 1 for z in (i1[n[0]], j1[n[0]], i2[m[0]], j2[m[0]]) for b in range(k)])
    return np.zeros(4 * k, np.int64)


def early(net, how):
    """A message of the cheater comes ahead of its step or behind it, so that a coin opens before all that it tests."""
    if how == "masks":  # All blocks are old, and the column of the masks is entered after the weights.
        a = Play(net, T2, y=TIGHT)
        a.run(), a.C.keep()
        b = Play(net, ALL, y=TIGHT, signers=a.signers, number=2)
        c, y, old = b.C, b.y, b.C.blocks(0).copy()
        b.tagged = {j: {k: v.copy() for k, v in r.vals.items()} for j, r in b.r.items()}
        c.vals = {k: v.copy() for k, v in c.vals.items()}
        c.vals["X"][0] ^= 8
        for i in c.a.own:
            if not b.p.inputs[i][3]:
                c.sec[c.a.at["in", i]] = c.spread(b.p.inputs[i][2](c.vals, {}))
        c.commit()
        def coin(b):
            b.cast("piece", 1)
            mu = (c.masks[0].T + E.mmq(np.ascontiguousarray((c.blocks(0) - old)[:, :-y.r] % Q), np.ascontiguousarray(E.omega(y, b.p, 1, 0, b.coin(1)).T))) % Q
            c.m = {0: [c.join_old(1, 0, c.ses.tag(1, 0, c.bid, 0, np.repeat(mu, 3, 0)), 1, 0)]}
            return True
        b.at.update(tags=lambda b: b.r[0].make("tags", 1), coin1=coin)
        return b.false()
    b = Play(net, P2)
    c, y, f, p = b.C, b.y, b.f, P2
    if how == "bits":  # Masked bits that no gate reads are picked after coin 3.
        top, go = [i for i in c.a.own if p.inputs[i][3]][-1], []
        b.hooks["late"] = lambda i, j, x, k: x if go or (i, k) != (1, top) else None
        def polys(b):
            n, d = p.inputs[top][1], p.depth["in", top]
            pick = zero_subset(E.rng_of(("linear", 1), b.coin(2)).integers(0, Q, (y.r, n)) * (1 - 2 * p.inputs[top][2](c.vals, c.outs)) % Q)
            c.sent["layer", d]["in", top] = c.hat["in", top] = hat = c.sent["layer", d]["in", top] ^ np.pad(pick, (0, n - len(pick)))
            c.done = 0
            c.absorb(len(c.lay)), go.append(1)
            b.give("late", 1, 0, hat, top)
        b.at["polys"] = polys
        return b.false()
    width, zeros = sum(t[1] for t in p.tags[1][0]), lambda d: np.zeros((y.r, d), np.int64)
    if how == "tie":
        c.vals["X"][:] = c.vals["z"][:] = 0
    else:
        c.masks = [0 * m for m in c.masks]
    b.tagged[1] = {k: 0 * v for k, v in c.vals.items()}
    c.blocks = lambda shape: np.hstack([np.zeros((1, width), np.int64), c.masks[0].T])
    def send(kind, x):
        c.sent[kind,] = b.seen[kind, 1] = x
        b.give(kind, 1, 0, x)
    if how == "polys":  # Polynomials come before the first root, so the columns are known before the parity rows.
        for n, lay in enumerate(p.layers()):
            b.at["sums", n] = lambda b, n=n: [x.fill(0) for a, x in b.seen["layer", 1, n].items() if a[0] == "in"] and None
        def first(b):
            send("polys", dict(P=zeros(y.k0), Q=zeros(2 * y.k0 - 1), S=zeros(2 * y.k0 - 1)))
            b.cast("piece", 3)
            c.absorb(len(c.lay))
            c.m1 = np.zeros((c.a.rows1, y.n0), np.int64)
            c.t1 = c.grow(1, c.m1)
            send("first", c.t1.root)
            b.cast("first", who=[0])
            return True
        def tie(b):
            cols = E.columns(y, b.coin(3))[0]
            par = f.dot(E.subsets(y, c.a, 1, b.coin(1)), c.rows[:c.a.nin]) ^ c.rows[c.a.at["par"]]
            w = f.dot(np.hstack([np.zeros((y.par, y.K), np.int32), par[:, cols]]), f.lagrange(np.concatenate([y.sec, y.col[cols]]), y.col))
            c.m2 = np.zeros((c.a.rows2 + 3 * y.r, y.n0), np.int64)
            c.t2 = c.grow(2, c.m2)
            send("tie", dict(par=w[:, :y.n1], y=[0 * c.masks[0]], root=c.t2.root))
            b.cast("tie", who=[0])
            return True
        b.at.update(first=first, tie=tie, polys=lambda b: b.cast("polys", who=[0]) or True, coin3=lambda b: True)
        return b.false()
    rows = c.rows.copy()  # The second root comes before the first, so the weights of the linear test are known before the first matrix.
    rows[:c.a.nin] = c.sec[:c.a.nin] = 0
    c.commit(rows)
    def first(b):
        c.absorb(len(c.lay))
        par = c.rows[c.a.at["par"]][:, :y.n1]
        c.e2 = np.zeros(y.par * y.K * c.a.hbits, np.int64)
        c.m2 = np.vstack([y.matrix(c.e2, c.g)] + [y.values(m) for m in (c.g.integers(0, Q, (y.r, y.k0)), zeros(2 * y.k0 - 1), zeros(2 * y.k0 - 1))])
        c.t2 = c.grow(2, c.m2)
        send("tie", dict(par=par, y=[c.masks[0].copy()], root=c.t2.root))
        b.cast("piece", 2)
        e, at = np.zeros(c.a.n1, np.int64), c.a.ent["mask", 0]
        e[c.a.nin * y.K:(c.a.nin + y.par) * y.K], e[at] = y.secrets(par).ravel(), c.masks[0].ravel()
        c1, _, rhs = E.statement(y, p, c.a, 1, c.ses.shapes, {a[1]: x for a, x in c.hat.items() if a[0] == "in"}, c.outs, bytes(32), b.coin(2), y.secrets(par), [c.masks[0]])
        e[at] = (e[at] + E.mmq(np.array(modinv(c1[:, at].copy()), np.int64), ((rhs - E.mmq(c1, e[:, None])[:, 0]) % Q)[:, None])[:, 0]) % Q
        c.entries = lambda: e
        b.cast("first")
        return True
    b.at.update(first=first, tie=lambda b: b.cast("tie", who=[0]) or True, coin2=lambda b: True)
    return b.false()


def ahead(net, how):
    """Coins open before the honest signer has sent its own messages, on programs in which it has no late input."""
    p = LONE
    if how == "sums":
        p = E.Program(how, 2, lambda j, g: dict(X=g.integers(0, 8, 140)))
        x = {j: [p.input(j, 140, bit("X", i)) for i in range(3)] for j in range(2)}
        p.adders("g", range(2), x, 1)
        for j in range(2):
            p.tags[j][0] = [([[(w, 1 << i) for i, w in enumerate(x[j])]], 140, lambda v: v["X"], None)]
    b = Play(net, p, profile=[p])
    h, c, y, f = b.r[0], b.C, b.y, b.f
    def coins():  # In "rows" only the pieces of the honest signer leave early, and otherwise its first root too.
        for k, i in (("first", 1), ("tie", 2), ("polys", 3)):
            b.cast(k, who=b.bad if how == "rows" else None), b.cast("piece", i)
        cols = E.columns(y, b.coin(3))[0]
        return cols, f.lagrange(np.concatenate([y.sec, y.col[cols]]), y.col)
    def rows(b):  # The honest signer owns no gate. Test rows come after coin 4, and a row is far from the code.
        [b.r[j].make("com") for j in b.bad]
        for i in range(len(p.layers())):
            b.parts(i, b.bad)
            b.seen["layer", 0, i] = {}
            b.sums(i)
        cols, lift = coins()
        whole = f.dot(E.weights(y, c.a, c.j, b.coin(0))[0], c.rows[:c.a.tested]) ^ c.rows[c.a.at["prox"]]
        c.test["prox"] = f.dot(np.hstack([np.zeros((y.e, y.K), np.int32), whole[:, cols]]), lift)[:, :y.n1]
        b.cast("com", who=[0])
        for j in b.bad:
            r = b.r[j]
            r.sent["com",] = com = E.hsh(48, r.names("test", j), *r.flat(r.test))
            [b.give("com", j, i, com) for i in b.r if i != j]
        b.cast("rows")
        [b.parts(i, [0]) for i in range(len(p.layers()))]
        [b.cast(k, who=[0]) for k in ("first", "tie", "polys") if how == "rows"]
        b.cast("open")
    def sums(b):  # Zero sums come at the start, and the cheater fits its rows to them at the known columns.
        b.cast("coms"), b.cast("root", who=[0])
        for a in itertools.chain(*p.layers()):
            [b.give("sum", None, j, np.zeros((1, y.n1 if a[0] == "out" else y.n2), np.int32), a) for j in b.r]
        cols, lift = coins()
        b.cast("open", who=[0])
        d, own, a = E.derive(y, p, h.a, b.seen["open", 0]["rows"]["sym"], cols), c.rows.copy(), c.a
        def put(r, e): own[r] = f.dot(np.hstack([c.sec[r][None], (own[r, cols] ^ e)[None]]), lift)[0]
        mine = lambda: E.derive(y, p, a, own[:, cols], cols)
        tot = lambda w, dc: E.mask(y, w, d, y.open) ^ E.mask(y, w, dc, y.open)
        lam = f.phi[f.psi[1 << np.arange(f.n)]]
        i0 = int(np.flatnonzero(lam)[0])
        for w in p.outs.values():
            put(a.at["g", max(i for k, i in w.atoms if k == "g")].start + i0, f.mul(tot(w, mine())[0], f.inv(lam[i0])))
        for l, (u, w, g) in enumerate(p.gates):
            dc = mine()
            have = d["R", l] ^ dc["R", l] ^ f.mul(tot(u, dc), tot(w, dc)) ^ f.mul(h.row(u)[:, cols], tot(w, dc)) ^ f.mul(h.row(w)[:, cols], tot(u, dc))
            put(a.at["g", l].start + f.n, f.mul(have[0], f.inv(y.z[cols])))
        c.commit(own)
        b.cast("root", who=[1]), b.pairs("flips", p.edges), b.pairs("corr", lambda i, j: p.edges(j, i))
        b.cast("piece", 0), b.cast("com"), b.cast("rows"), b.cast("open", who=[1])
    if how != "sums":
        far = c.rows.copy()
        far[c.a.at["g", 0].start + f.n] ^= f.mul(b.word(np.arange(0))[0], f.inv(y.z))
        c.commit(far)
    names = [k for k, _ in b.steps()]
    start = names.index("root" if how == "sums" else "com")
    b.at.update({k: lambda b: True for k in names[start:-1]})
    b.at[names[start]] = lambda b: (sums if how == "sums" else rows)(b) or True
    return b.false()


def named(net, how):
    """Corrections come before the call of the honest receiver. Coin 1 opens, and only then the corrupt sender names its pairs."""
    b = Play(net, S2, y=TIGHT)
    h, c, y, f, S, e = b.r[0], b.C, b.y, b.f, np.arange(100, 120), S2.edges(0, 1)
    gates, scale, count, g = list(range(len(S2.gates) - 3, len(S2.gates))), [0, 0, 0], h.count(e), np.random.default_rng(1)
    tau, m0 = g.integers(0, f.size, (2, count), dtype=np.int32)
    def flips(b):
        b.give("flips", 1, 0, c.make("flips", 0)), b.give("corr", 0, 1, h.make("corr", 1)), b.give("corr", 1, 0, tau)
        return True
    def coin(b):
        b.cast("piece", 0)
        w = E.chi(y, S2, S2.groups()[0], b.coin(0))
        A, err = np.array([w[l][:, 0] for l in gates]), np.zeros((count // (y.M * f.n), y.M, f.n), np.int32)
        scale[:] = list(solve(f, A[:2], A[2])) + [1]
        for l, k in zip(gates, scale):
            err[e.index(l), S] ^= k
        c.ses.calls[(c.bid, 1, 0), count] = np.stack([m0, m0 ^ tau ^ np.repeat(c.side(e, 1).ravel(), f.n) ^ err.ravel()]), net.rng.integers(0, 2, count, dtype=np.int8)
        b.give("flips", 0, 1, h.make("flips", 1)), c.make("corr", 0)
        return True
    def back(b):
        b.parts(0)
        b.pi = {1: c.products()}
        for l, k in zip(gates, scale):
            err = read(b, b.seen["layer", 0, 0]["g", l] ^ b.seen["layer", 1, 0]["g", l], S, y.n2)
            c.pi[l] = c.pi[l] ^ err
            b.facts.append((l, 0, S, k, err[:, S]))
        b.parts(0, [1])
        return True
    b.at.update({"flips": flips, "corr": lambda b: True, "coin0": coin, ("parts", 0): back})
    return shows(b)


def beside(net, how):
    """A batch holds an old block. After its coin 2 another batch passes on a value in the kernel of the weights."""
    b = Play(net, T2, y=TIGHT)
    b.run(), b.C.keep()
    a = Play(net, OLD, y=TIGHT, signers=b.signers, number=2)
    c, new = a.C, a.C.vals["F"].copy()
    def tie(a):
        w = E.omega(a.y, OLD, 1, 0, a.coin(1))[:, -84:]
        new[:3] = (new[:3] + np.cross(w[0, :3], w[1, :3])) % Q
        other = Play(net, T2, y=TIGHT, signers=b.signers, number=3, values={1: dict(F=new)})
        other.run(), other.C.keep()
        c.m[0][0][:, c.spans(1, 0)[3]] = c.sg.kept[3][1][0]
    a.at["tie"] = tie
    return bool(a.run()) and a.keyed(0, {**c.vals, "F": new}) and not a.keyed(0, c.vals)


def newer(net, how):
    """Another batch passes on another value of the cheater before the join. In "number" it takes the number of the named batch, on another request."""
    a = Play(net, T2, y=TIGHT)
    a.run(), a.C.keep()
    x = a.C.vals["X"]
    z = Play(net, ENTER if how == "number" else T2, y=TIGHT, signers=a.signers, number=1 if how == "number" else 2, values={1: dict(X=x ^ 2)})
    if z.run():
        z.C.keep()
    b = Play(net, WIRED, y=TIGHT, signers=a.signers, number=3)
    b.tagged[1]["X"] = x
    return b.false()


def tiny(T, w, top, order=None, appear=False, pad=None):
    """One slot. pad is None, "xor", "index" (a late input with the pad added on its top places) or "none" (the same with no pad)."""
    top_pad = (1 << w - top) if pad in ("xor", "index") else 1
    p = E.Program("tiny", T, lambda j, g: dict(X=g.integers(0, 1 << w, 1), z=g.integers(0, top_pad, 1)), shapes=0)
    late = lambda i: lambda v, o: (v["X"] + (v["z"] << top)) >> i & 1
    x = {j: [p.input(j, 1, late(i), late=[]) if pad in ("index", "none") else p.input(j, 1, bit("X", i)) for i in range(w)] for j in range(T)}
    p.adders("g", order or range(T), x, top, appear=appear, pads={j: [p.input(j, 1, bit("z", i)) for i in range(w - top)] for j in range(T)} if pad == "xor" else None)
    p.all = [dict(X=a, z=z) for a in range(1 << w) for z in range(top_pad)]
    return p


def apart():
    """One gate, x_0 AND (x_1 XOR x_2), whose graph does not join signers 1 and 2."""
    p = E.Program("apart", 3, lambda j, g: dict(X=g.integers(0, 2, 1) | (j == 0)), shapes=0)
    x = [p.input(j, 1, bit("X", 0)) for j in range(3)]
    p.out("g", p.gate(x[0], x[1] ^ x[2]))
    p.all = [dict(X=0), dict(X=1)]
    return p


def counts(seed, p, good, y, tested=None, given=True, bend=(), drop=()):
    """A real past, and for each tuple of honest values the number of choices of all other honest coins over the binary field that give it, up to one factor."""
    def start():
        ses = E.Session(Net(seed, drop), p.T)
        return Play(ses.net, p, good, signers=[E.Signer(ses, j, [p], y, corrupt=j not in good) for j in range(p.T)])
    b = start()
    f, M, h0, err = y.f, y.M, good[0], {}
    if tested is not None:  # A sender copies one symbol of the first honest signer into its share, and we follow the pasts in which its guess is right.
        c = next(c for c in b.bad if p.edges(h0, c))
        l0, true = p.edges(h0, c)[0], b.r[c].products
        err[h0, l0] = np.arange(M) == tested
        b.hooks["corr"] = lambda i, j, x: x ^ np.repeat((np.arange(len(x) // f.n) == tested), f.n) if (i, j) == (c, h0) else x
        b.r[c].products = lambda: {l: v ^ (E.mask(y, p.gates[l][0], b.r[h0].d, M) * err[h0, l0] if l == l0 else 0) for l, v in true().items()}
    b.hooks["sum"] = lambda i, j, x, k: x ^ b.word(np.arange(0))[:, :x.shape[1]] if (k, j) in bend else x
    passed = b.run()
    if bend:
        plain = start()
        plain.run()
        assert any((v != plain.seen[k][a]).any() for k, x in b.seen.items() if k[0] == "layer" and k[1] in good for a, v in x.items()), "the false sum changes no part of an honest signer"
    tuples, lam = list(itertools.product(p.all, repeat=len(good))), [(h, l) for h in good for l, g in enumerate(p.gates) if h in g[2]]
    J = {h: list(E.columns(y, b.r[h].coin(3))[0]) + ([tested] if tested is not None and given else []) for h in good}
    J = {h: (list(dict.fromkeys(J[h])) + [c for c in range(M) if c not in J[h] and c != tested])[:y.P] for h in good}
    lift = {h: f.lagrange(np.concatenate([y.sec, y.col[J[h]]]), y.col) for h in good}
    base = {h: f.dot(np.hstack([np.zeros((b.r[h].a.rows, 1), np.int32), b.r[h].rows[:, J[h]]]), lift[h]) for h in good}
    fixed = {h: set(range(b.r[h].a.nin)) | {b.r[h].a.at["g", l].start for g, l in lam if g == h} for h in good}
    free = [("row", h, r, t) for h in good for r in range(b.r[h].a.rows) if r not in fixed[h] for t in range(1 if r in b.r[h].a.bit else f.n)]
    free += [("pad", i, j, l, c, t) for i in good for j in good if i != j for l in p.edges(i, j) for c in range(M) for t in range(f.n)]
    share = {}
    for h, c in itertools.product(good, b.bad):
        r = b.r[c]
        share.update({(h, c, l, 0): r.sent["share", h][k] for k, l in enumerate(p.edges(h, c))})
        if p.edges(c, h):
            x = f.fold((r.got[h][0] ^ r.got[h][1] * r.box["corr", h]).reshape(-1, M, f.n))
            share.update({(h, c, l, 1): x[k] for k, l in enumerate(p.edges(c, h))})

    def gaps(vals, bits, u):
        """Messages less those of the past, for a list of choices: values, new mask bits and all else."""
        n = len(bits)
        tile, rows, d, pads, out = lambda x: np.tile(x, n), {}, {}, {}, []
        for k, h in enumerate(good):
            r, sec = b.r[h], np.zeros((b.r[h].a.rows, n), np.int32)
            for i in r.a.own:
                sec[r.a.at["in", i].start] = p.inputs[i][2](vals[k], r.outs) ^ r.hat.get(("in", i), 0)
            for t, (g, l) in enumerate(lam):
                if g == h:
                    sec[r.a.at["g", l].start] ^= bits[:, t]
            for t, v in enumerate(free):
                if v[:2] == ("row", h):
                    sec[v[2]] ^= u[:, t] << v[3]
            rows[h] = tile(base[h]) ^ f.mul(np.repeat(sec, M, 1), tile(lift[h][0]))
            d[h] = E.derive(y, p, r.a, rows[h], tile(np.arange(M)))
        for t, v in enumerate(free):
            if v[0] == "pad":
                pads.setdefault(v[1:4], np.zeros((n, M), np.int32))[:, v[4]] ^= u[:, t] << v[5]
        side = lambda j, w: E.mask(y, w, d[j], n * M)[0] if j in d else tile(E.mask(y, w, b.r[j].d, M)[0])
        for h in good:
            r, a, pi = b.r[h], b.r[h].a, {}
            part = {k: v for i in range(len(r.lay)) for k, v in r.sent["layer", i].items()}
            for l, (x, w, g) in enumerate(p.gates):
                if h in g:
                    pi[l] = f.mul(side(h, x), side(h, w)) ^ side(h, x) * tile(err.get((h, l), np.zeros(M, bool)))
                    for j in range(p.T):
                        if j != h and l in p.edges(h, j):
                            pi[l] ^= f.mul(side(h, x), side(j, w)) ^ (pads[h, j, l].ravel() if j in d else tile(share[h, j, l, 0]))
                        if j != h and l in p.edges(j, h):
                            pi[l] ^= pads[j, h, l].ravel() if j in d else f.mul(side(j, x), side(h, w)) ^ tile(share[h, j, l, 1])
                    out.append(pi[l] ^ f.mul(tile(r.row(x)[0]), side(h, w)) ^ f.mul(tile(r.row(w)[0]), side(h, x)) ^ d[h]["R", l][0] ^ tile(part["g", l][0]))
            out += [side(h, w) ^ tile(y.word(part["out", k])[0]) for k, w in p.outs.items() if ("out", k) in part]
            c0, t, bt = r.coin(0), r.sent["rows",], rows[h][a.bit]
            out += [xor([f.mul(w[0, 0], pi[l]) for l, w in E.chi(y, p, g, c0).items()]) ^ d[h]["w", g][0] ^ tile(t["prod"][g][0]) for g in p.groups(h)]
            wp, wb = E.weights(y, a, h, c0)
            out.append((f.dot(wp, rows[h][:a.tested]) ^ rows[h][a.at["prox"]])[0] ^ tile(y.word(t["prox"])[0]))
            out.append((f.dot(wb, f.mul(bt, bt) ^ bt) ^ d[h]["bit"])[0] ^ tile(y.word(t["bit"])[0]))
            out.append((f.dot(E.subsets(y, a, h, r.coin(1)), rows[h][:a.nin]) ^ rows[h][a.at["par"]])[0] ^ tile(y.word(r.sent["tie",]["par"])[0]))
            out += [rows[h][a.at["prox"].start]] * ("proximity mask" in drop)
            if "two free rows" in drop:
                out += [rows[h][a.at["g", l].start + f.n + 1] for g, l in lam if g == h]
        x = np.stack(out).reshape(len(out), n, M).transpose(1, 0, 2).reshape(n, -1)
        return (x[..., None] >> np.arange(f.n) & 1).reshape(n, -1).astype(np.uint8)

    at = lambda t, n: [{k: np.full(n, v) for k, v in s.items()} for s in t]
    eye = np.eye(len(free) + 1, len(free), -1, np.int32)
    maps = [gaps(at(t, len(eye)), np.full((len(eye), len(lam)), k, np.int32), eye) for k, t in enumerate(tuples[::len(tuples) - 1])]
    A = maps[0][1:] ^ maps[0][0]
    assert (A == maps[1][1:] ^ maps[1][0]).all()  # All but the new mask bits enter by one linear map.
    piv = []
    for c in range(A.shape[1]):
        nz = np.flatnonzero(A[len(piv):, c])
        if len(nz):
            k = len(piv)
            A[[k, k + nz[0]]] = A[[k + nz[0], k]]
            A[(A[:, c] == 1) & (np.arange(len(A)) != k)] ^= A[k]
            piv.append(c)
    every, got = np.array(list(itertools.product((0, 1), repeat=len(lam))), np.int32), []
    for t in tuples:
        x = gaps(at(t, len(every)), every, np.zeros((len(every), len(free)), np.int32))
        got.append(int((~((x[:, piv].astype(np.float32) @ A[:len(piv)].astype(np.float32)).astype(np.int64) & 1 ^ x).any(1)).sum()))
    vals = {j: r.vals for j, r in b.r.items()}
    true = [all((v == b.r[h0].outs[k]).all() for k, v in p.clear({**vals, **dict(zip(good, at(t, 1)))}).items()) for t in tuples]
    return passed, tuples, got, true


def even(*a, **k):
    """Part (b): the count is one number on the tuples that give the outputs, and zero on the others."""
    passed, _, got, true = counts(*a, **k)
    assert passed and sum(true) > 1 and any(got)
    return len({g for g, t in zip(got, true) if t}) == 1 and not any(g for g, t in zip(got, true) if not t)


def blind(*a, **k):
    """Parts (c) and (e): on a path that fails, the count over all pads is one number for all entered values."""
    passed, tuples, got, _ = counts(*a, **k)
    total = {}
    for t, g in zip(tuples, got):
        key = tuple(s["X"] for s in t)
        total[key] = total.get(key, 0) + g
    assert not passed and any(got)
    return len(set(total.values())) == 1


Z = partial(E.Layout, n=4, K=1, open=1, e=1, parities=1, k0=8, cols=2, r=1, miss=1.0)
Z2, Z3 = Z(slack=1, M=8), Z(slack=2, M=10)


def on(f, *hows, n=2): return [partial(f, how=h) for h in hows for _ in range(n)]


ROWS = (
    ("request", "A, the request comes from the profile: hidden bits open", on(quiet, "request")), ("sound", "A, the layout is sound (P under the opened columns, or K under P - 1): the values show", on(quiet, "short", "narrow")),
    ("layout, sound", "A, the layout is formed, with its soundness: the same", on(quiet, "layout")), ("layout", "A, the layout is formed: a false output", on(tries(12)(copies), "few")), ("condition O", "A, programs meet (O) inside H: an input shows", on(through, "")),
    ("lock", "A, an entered value is locked until the pass: a value that has shown serves", on(entered, "")),
    ("lock lasts", "A, the lock outlasts the session: the same", on(entered, "session")), ("lock on old", "A, a stored value on a wire is locked too: the same", on(entered, "old")),
    ("pass once", "B, a batch passes once: the same", on(entered, "again", "again, old")),
    ("padded", "A, programs with entered values are padded: the value shows in batches that pass", on(entered, "bare")), ("stored values", "A, old blocks hold the stored values: sums on them show", on(stored, "")),
    ("call named", "A, old blocks come from the call that the request names: a false output", on(newer, "")),
    ("join ended, session ended", "A, B, no join and no step after the end: digits are found, and a false value passes", on(tags, "digits", n=3)),
    ("mask blocks", "A, mask blocks: the values show", on(quiet, "plain")), ("wide masks apart", "A, wide masks for each group: the same", on(quiet, "groups")),
    *((k, "A, %s: the same" % k, on(quiet, "plain")) for k in ("two free rows", "parity masks", "proximity mask", "bit mask")),
    ("roots first, all roots first, in order", "A, roots before products and before piece 1, at a signer with products: a false output", on(no_bits, "root")), ("roots first, commitments first, in order", "A, commitments before products and pieces, at a signer with products: the same", on(no_bits, "coms")),
    ("all roots first", "A, roots before piece 1, at a signer with no product: the same", on(partial(no_bits, p=LONE), "root")),
    ("commitments first", "A, commitments before pieces, at a signer with no product: the same", on(partial(no_bits, p=LONE), "coms")),
    ("answer once, first copy", "A, flips are answered once: the values show", on(resend, "")),
    ("one use of a transfer", "A, a transfer serves once: the same", on(quiet, "transfers")),
    ("piece opens", "A, a piece opens its commitment: a false output", on(known, "other")), ("owner in names", "A, the owner in each name: the same", on(known, "copy")),
    ("own from memory", "A, the own piece from memory: the same", on(known, "own")), ("coin formed", "A, the coin is formed: the same", on(known, "named")),
    ("first copy", "A, the first copy is final: a false output, or the values show", on(known, "again") + on(rush, "again")),
    ("products first", "A, products before coin 1: the values show", on(rush, "shared")), ("test commitments first", "A, all commitments before test rows: the same", on(rush, "late")),
    ("rows open", "A, test rows open their commitment: the same", on(rush, "swap")), ("adds product rows", "A, it adds product rows: the same", on(rush, "sum")),
    ("product degree", "A, the degree of product sums: the same", on(rush, "few", n=4)),
    ("degree of test rows", "A, the degree of test rows: a false output", on(far, "long")), ("bit row zero", "A, the bit row is zero at the secret points: the same", on(no_bits, "plain")),
    ("late bits", "B, masked bits are bits: a false tagged value", on(entries, "late")), ("degree of sums", "B, the degree of sums: a false output", on(long_sum, "output", "gate")),
    ("tests first", "B, step 4 before the layers: the values show", on(rush, "layer")), ("answer once, first copy", "B, a layer is answered once: the same", on(quiet, "layer")),
    ("answer once, masks once", "B, the first root and the polynomials leave once, with one list on a draw of the masks: the same", on(regrow, "")),
    ("copies first", "B, first roots before coin 2: a false output", on(copies, "late")), ("keys first", "B, keys before coin 2: a false tagged value", on(tags, "late")),
    ("tie first", "B, second roots before coin 3: a false output", on(claim, "tie")), ("polynomials first", "B, polynomials before coin 4: the same", on(claim, "late")),
    ("sums first, all sums first, in order", "B, sums before pieces and before the first root: the same", on(late_sum, "")), ("sums first, own first, in order", "A, B, sums and own messages before pieces: the same", on(late_sum, "own")),
    ("own first, in order", "A, own messages before each piece: the same", on(early, "polys", "tie") + on(ahead, "rows")),
    ("own first, layers first, in order", "A, B, own messages before each piece, and the first root after test rows and layers: the same", on(ahead, "sums", "root")),
    ("own first, in order", "A, own flips before piece 1, with pairs that the cheater names: the values show", on(named, "")),
    ("keys as they came, call named", "A, B, keys on old blocks as they first came, from the call that the request names: a false tagged value", on(beside, "")),
    ("masked bits first, all bits first, in order", "B, masked bits before the first root and before piece 2: a false output", on(early, "bits")),
    ("keys on masks", "B, keys on mask blocks before coin 2: the same", on(early, "masks")),
    ("degree of parity rows", "B, the degree of parity rows: the same", on(copies, "long")), ("bits of h", "B, the bits of h' are formed: the same", on(copies, "wide")),
    ("degree of polynomials", "B, the degree of polynomials: the same", on(claim, "long")),
    *((k, "B, %s: the values show" % k, on(quiet, "plain")) for k in ("mask of P", "mask of Q", "mask of S")), ("degree of masks", "B, masks of degree below 2 k0 - 1: the same", on(quiet, "plain")),
    ("salts", "B, salts of the matrices: the same", on(quiet, "plain")),
    ("bit test on copies", "B, the bit test covers copies: a false tagged value", on(not_bits, "copy")), ("bit test on h", "B, it covers the bits of h': a false output", on(not_bits, "h")),
    ("one set, first copy", "B, one set of columns: the values show", on(quiet, "columns")),
    ("paths", "B, paths: a false output", on(claim, "paths")), ("roots from memory", "B, roots from memory: the same", on(claim, "root")),
    ("gates fit", "B, sums of gates fit: the same", on(sums, "gate")), ("outsiders test", "B, also for other groups: the same", on(sums, "outsider")), ("outputs fit", "B, sums of outputs fit: the same", on(sums, "output")),
    ("proximity fits", "B, proximity rows fit: the same", on(far, "plain")), ("bit row fits", "B, bit rows fit: the same", on(no_bits, "zero")), ("parities fit", "B, parity rows fit: the same", on(copies, "row")),
    ("statement formed", "B, the statement is formed: the same", on(entries, "hats")), ("sum of Q", "B, the sum of the linear test: the same", on(claim, "plain")), ("Q fits", "B, the linear test fits: the same", on(claim, "shift")),
    ("zeros of S", "B, the zeros of the test on bits: a false tagged value", on(entries, "low")), ("S fits", "B, this test fits: the same", on(entries, "zeros")),
    ("digest", "B, digests: two honest signers pass on two values", on(faces, "")), ("tags", "B, tags: a false output", on(tags, "plain")),
    ("tree by tree", "B, each tree apart: a false tagged value, on a guess of a sum in 24 sessions", on(tags, "sum")), ("failure ends", "B, a failure ends the session: digits are found, and a false value passes", on(tags, "digits", n=3)),
    ("session ended", "B, no step of an open batch after the end: the same", on(tags, "joined", n=3)),
)
AHEAD = [r for r in ROWS if r[0].endswith(", in order")]
ROWS = tuple((k, text.replace(":", ", with the order of messages:") if k.endswith(", in order") else text, plays) for k, text, plays in ROWS)
IDLE = (
    ("number", "a fresh number (links and tags refuse the label of the same request, and the named call stands against another)", on(twice, "") + on(newer, "number")), ("join ended", "the bar on a join after the end alone", on(tags, "digits", n=3)),
    ("keys as they came", "keys as they first came alone (the named call is written once)", on(beside, "")),
    *((k + ", in order", text + " and the order of messages", plays) for k, text, plays in (
        ("roots first", "roots and commitments before products", on(no_bits, "root", "coms")), ("layers first", "the first root after test rows and layers", on(ahead, "sums", "root")),
        ("masked bits first", "masked bits before the first root", on(early, "bits")), ("all bits first", "masked bits before piece 2", on(early, "bits")),
        ("all sums first", "sums before the first root", on(late_sum, "")), ("sums first", "sums before a piece", on(late_sum, "", "own")))),
    ("in order", "the order of messages alone", [p for _, _, plays in AHEAD for p in plays[::2]]),
    *((k[:-len(", in order")], text.split(": ")[0].lstrip("AB, ") + ", while the order of messages holds", plays) for k, text, plays in AHEAD),
    ("answer once", "one answer to a step before the pass alone", on(quiet, "layer") + on(resend, "") + on(regrow, "")),
    ("masks once", "one list of polynomials on a draw of the masks alone (one answer refuses a second list)", on(regrow, "")),
    ("one set", "one set of columns alone", on(quiet, "columns")),
    ("products fit", "the fit of product sums", on(off, "")), ("parities are bits", "the test that parities are bits (the move aims at their fit)", on(copies, "row")), ("P fits", "the fit of the proximity test modulo q (the moves aim at the linear test)", on(claim, "plain", "shift")),
)


def coded(T):
    """A second shape of tags: blocks of two values on a code of length three."""
    p = small(T)
    for j in range(T):
        a, b = p.tags[j][0][0], p.tags[j][0][3]
        p.tags[j].append([(a[0] + b[0], a[1], lambda v: np.array([v["X"], v["F"]]), None)])
    return p


def keys(T, slots=280, n=100, w=20):
    """The program of key generation: a test on four shared bits, late bits on kept slots, a tree over the integers, and gates with a public operand."""
    p = E.Program("keys", T, lambda j, g: dict(v=g.integers(0, 16, slots), S=g.integers(0, 1 << w, n), mu=g.integers(0, Q, 7)))
    one, total = lambda m: p.const(m, lambda o: np.ones(m, np.int64)), partial(functools.reduce, E.Wire.__xor__)
    v = [[p.input(j, slots, bit("v", i)) for j in range(T)] for i in range(4)]
    b = [total(x) for x in v]
    p.out("keep", b[3] ^ p.gate(p.gate(b[3], b[2] ^ one(slots)), p.gate(b[1] ^ one(slots), b[0] ^ one(slots))) ^ one(slots))
    kept = lambda o: np.flatnonzero(o["keep"])[:n]
    p.stop = lambda o: "keep" in o and o["keep"].sum() < n
    late = [[p.input(j, n, (lambda i: lambda x, o: x["v"][kept(o)] >> i & 1)(i), late=["keep"]) for j in range(T)] for i in range(4)]
    s = [[p.input(j, n, bit("S", i)) for i in range(w)] for j in range(T)]
    def add(g):
        if len(g) == 1:
            return s[g[0]]
        x, y, c, z = add(g[:len(g) // 2]), add(g[len(g) // 2:]), E.Wire(n), []
        width = (len(g) * ((1 << w) - 1)).bit_length()
        for i in range(width):
            a, e = (u[i] if i < len(u) else E.Wire(n) for u in (x, y))
            z.append(a ^ e ^ c)
            c = c ^ p.gate(a ^ c, e ^ c, g) if i + 1 < width else c
        return z
    x, c, width = add(list(range(T))), E.Wire(n), (T * ((1 << w) - 1) + 15).bit_length()
    for i in range(width):
        a, e = x[i] if i < len(x) else E.Wire(n), total(late[i]) ^ one(n) if i < 4 else E.Wire(n)
        p.out("g%d" % i, a ^ e ^ c)
        if i + 1 < width:
            c = c ^ p.gate(a ^ c, e ^ c, range(T)) if i < 4 else p.gate(c, p.const(n, (lambda k: lambda o: o[k] ^ 1)("g%d" % i), ["g%d" % i]), range(T))
    def again(i, j, o):
        def back(u):
            out = np.zeros((len(u), slots), np.int64)
            out[:, kept(o)] = -u
            return out
        return [(late[i][j], 1), (v[i][j], back)]
    for j in range(T):
        p.extra[j], p.rel[j] = [("mu", 7, False, lambda x, o: x["mu"])], [(partial(again, i, j), n, lambda o: np.zeros(n, np.int64)) for i in range(4)]
        p.tags[j][0] = [([[(s[j][i], 1 << i) for i in range(w)]], n, lambda x: x["S"], None), ([[("mu", 1)]], 7, lambda x: x["mu"], None)]
    return p, lambda vals, o: (sum(o["g%d" % i] << i for i in range(width)) == sum(x["S"] for x in vals) + 15 - xor([x["v"] for x in vals])[kept(o)]).all()


def made(seed, T):
    (p, true), net = keys(T), Net(seed, ["condition O"])
    ses = E.Session(net, T, [np.ones((3, 1))], [[8, 8, 8]])
    out = E.Batch([E.Signer(ses, j, [p], Y) for j in range(T)], 1, p).run()
    x = {j: np.concatenate([t[2](o["values"]) for t in p.tags[j][0]]) for j, o in out.items()}
    tagged = all(((out[j]["tags"][h][0] - out[h]["keys"][j][0] - ses.digits[h][0][:, None] * x[j]) % Q == 0).all() for j in out for h in out if h != j)
    return not p.meets() and tagged and all(true([x["values"] for x in out.values()], o["outputs"]) for o in out.values())


def honest(net, p, y=Y, trees=(8, 8, 8)):
    more = len(p.tags[0]) - 1
    ses = E.Session(net, p.T, [np.ones((len(trees), 1))] + [[[1, 0], [0, 1], [1, 1]]] * more, [trees] * (1 + more))
    out = E.Batch([E.Signer(ses, j, [p], y) for j in range(p.T)], 1, p).run()
    true = p.clear({j: o["values"] for j, o in out.items()})
    x = {j: np.concatenate([b[2](o["values"]) for b in p.tags[j][0]]) for j, o in out.items()}
    tagged = all(((out[j]["tags"][h][0] - out[h]["keys"][j][0] - ses.digits[h][0][:, None] * x[j]) % Q == 0).all() for j in out for h in out if h != j)
    code = lambda v: np.array([v["X"], v["F"], v["X"] + v["F"]])
    tagged &= all(((out[j]["tags"][h][1] - out[h]["keys"][j][1] - ses.digits[h][1][:, None] * code(out[j]["values"])) % Q == 0).all() for j in out for h in out if h != j and more)
    return tagged and all((true[k] == o["outputs"][k]).all() for k in true for o in out.values())


def part3():
    top, low = [(("g", 0), 0), (("g", 0), 1)], [(("g", 2), 0)]
    cases = (
        ("(b) one member", even, tiny(2, 3, 1), (0,), Z2, {}), ("(b) one member, one tested position", even, tiny(2, 3, 1), (0,), Z2, dict(tested=6)),
        ("(b) two members in both halves of the root", even, tiny(3, 3, 1), (0, 1), Z2, {}), ("(b) two members in one half", even, tiny(3, 3, 1), (1, 2), Z2, {}),
        ("(b) both halves, outputs open as they appear", even, tiny(3, 3, 1, appear=True), (0, 2), Z2, {}), ("(b) one half, outputs open as they appear", even, tiny(3, 3, 1, appear=True), (1, 2), Z2, {}),
        ("(b) two members, one tested position", even, tiny(3, 3, 1), (1, 0), Z2, dict(tested=6)),
        ("(b) three members of four", even, tiny(4, 2, 1), (0, 1, 2), Z2, {}), ("(b) three other members", even, tiny(4, 2, 1), (0, 2, 3), Z2, {}),
        ("(b) padded index", even, tiny(3, 2, 1, appear=True, pad="index"), (0, 1), Z2, {}), ("(b) pads by XOR", even, tiny(3, 2, 1, pad="xor"), (1, 2), Z2, {}),
        ("(c), (e) false sum, padded index", blind, tiny(2, 3, 1, appear=True, pad="index"), (0,), Z2, dict(bend=top)), ("(c), (e) false sum, pads by XOR", blind, tiny(2, 3, 1, pad="xor"), (0,), Z2, dict(bend=top)),
        ("(e) split sums, padded index", blind, tiny(3, 3, 1, appear=True, pad="index"), (0, 1), Z2, dict(bend=low)), ("(e) split sums, pads by XOR", blind, tiny(3, 3, 1, pad="xor"), (1, 2), Z2, dict(bend=[(("g", 0), 1)])))
    fails = (
        ("an output at place 0 has no gate", even, tiny(3, 2, 0), (1, 2), Z2, dict(drop=["condition O"])), ("the gate joins the members only through a cheater", even, apart(), (1, 2), Z2, dict(drop=["condition O"])),
        ("a tested position is not given", even, tiny(2, 3, 1), (0,), Z2, dict(tested=6, given=False)), ("K is under P - 1", even, tiny(2, 3, 1), (0,), Z3, dict(drop=["sound"])),
        ("the mask of the proximity row has weight zero", even, tiny(2, 3, 1), (0,), Z2, dict(drop=["proximity mask"])),
        ("one free row", even, tiny(2, 3, 1), (0,), Z2, dict(drop=["two free rows"])), ("no pad, false sum", blind, tiny(2, 3, 1, appear=True, pad="none"), (0,), Z2, dict(bend=top)),
        ("no pad, split sums", blind, tiny(3, 3, 1, appear=True, pad="none"), (0, 1), Z2, dict(bend=low)))
    for name, f, p, good, y, more in cases:
        n = sum(f(s, p, good, y, **more) for s in range(3))
        check("%s: equal counts in %d pasts of 3" % (name, n), n == 3)
    for name, f, p, good, y, more in fails:
        n = sum(not f(s, p, good, y, **more) for s in range(3))
        check("control, %s: unequal counts in %d pasts of 3" % (name, n), n > 0)


if __name__ == "__main__":
    check("the layouts of the plays are sound at their own bound, and three short ones are not", Y.sound() and TIGHT.sound() and not SHORT.sound() and not NARROW.sound() and not E.Layout(K=12, open=8, slack=0, M=120, miss=2.0 ** -8).sound())
    big = E.Layout(K=220, M=720, k0=1024, parities=128, r=7, e=9, miss=2.0 ** -9)
    check("an honest batch of three on 1,536 slots, adders of 22 bits, 18 trees, 128 parities", honest(Net(7), small(3, n=1536, w=22), big, (256, 256, 127) * 6))
    check("the program of key generation among 2, 3 and 5, with the test of (O) off since it fails there for two members, gives true sums and tags", all(made(T, T) for T in (2, 3, 5)))
    runs = [partial(honest, p=p) for p in (P2, P3, P4, SHARED, small(5), small(3, appear=True), small(4, appear=True, order=[2, 0, 3, 1]), small(3, n=300), coded(3))]
    looks = [lambda net, how=how: not quiet(net, how) and not net.refused for how in ("plain", "groups") * 3 + ("edge",) * 2]
    controls(check, ROWS, IDLE, runs + looks + on(stored, "honest"))
    check("the play on a number under another request works once the named call falls too", all(newer(Net(i, ["number", "call named"]), "number") for i in range(2)))
    for how, text in (("poles", "corrections with poles show a mask in the test rows, with no guess"), ("squares", "corrections on squares pass step 4 and move outputs until step 7"), ("sums", "a false sum moves outputs until step 7")):
        won, plain = (sum(stalled(Net(i), how + more) for i in range(3)) for more in ("", ", plain"))
        check("under all rules, in a padded batch that does not pass, %s: %d of 3, and %d with no error" % (text, won, plain), won == 3 and plain == 0)
    part3()
    sys.exit(bool(bad))
