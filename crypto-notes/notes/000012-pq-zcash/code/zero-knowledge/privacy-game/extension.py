"""Extension layer over game.py and sym.py.
Adds: (1) further clauses (functions of books and public data, tested after the engine's allowed()); (2) more moves in A's head;
(3) exact enumeration of small visible coins (choose) with weighted worlds, compared class by class; (4) one more test for A on
xor masks (F('mask', x, mask)): a mask used twice.  None touches a query of the challenger: (1) only refuses more, (2), (4) only help A."""

import sys, os, pickle, itertools, random
from fractions import Fraction as Fr
from collections import Counter
import sym, game
from sym import *
from game import World, Coins, ins, outs, text, cells, ep, FAIL

TAPE = None
RND = random.Random(1)


def choose(coin, w, label=''):
    """A small honest coin: index into weights w (int k = uniform).  A's own coins do not branch."""
    w = [1] * w if isinstance(w, int) else list(w)
    live = [i for i, x in enumerate(w) if x]
    if len(live) == 1 or coin.adv:
        return live[0]
    if TAPE is None:
        return RND.choices(range(len(w)), w)[0]
    k = len(TAPE['got'])
    i = TAPE['pre'][k] if k < len(TAPE['pre']) else live[0]
    TAPE['got'].append((i, w))
    return i


def mask(x, m):
    return F('mask', x, m)


# honest unmasking; junk if the mask is wrong
def unmask(t, m):
    k = TAB[t]
    return k[2][0] if k[0] == 'f' and k[1] == 'mask' and k[2][1] == m else F('junk', t, m)


class XView(View):
    def __init__(s, frame):
        View.__init__(s, frame)
        for _ in range(3):
            by = {}
            for t, g in s.G.items():
                k = TAB[t]
                if k[0] == 'f' and k[1] == 'mask' and not g[1]:
                    by.setdefault(k[2][1], []).append(k[2][0])

            def ded(t):
                k = TAB[t]
                return t in s.G or k[0] in 'ca' or k[0] in 'ftse' and all(map(ded, k[2]))

            add = [
                m if any(map(ded, l)) else T(C('xor'), *[F('xor', S(p)) for p in itertools.combinations(l, 2)])
                for m, l in by.items()
                if len(l) > 1
            ]
            add = [a for a in add if a not in s.G]
            if not add:
                break
            frame = list(frame) + [S(add)]
            View.__init__(s, frame)


def win(e):
    return frozenset({('g', e), ('g', e + 1)})


# engine's trails() with general windows; sess: u -> (P0, P1, {window})
def wtrails(sess, asks, d, j3=True, lab=lambda h: ()):
    use = {}
    out = Counter()
    for u, y in sess.items():
        for h in ins(y[d]):
            for W in y[2]:
                use.setdefault(h, []).append(((u, tuple(sorted(W))), W, u))
    for i, x in enumerate(asks):
        use.setdefault(x[1 + d], []).append((i, x[0], None))
    near = lambda x, y: (j3 or bool(x[1] & y[1])) if x[2] is not None and x[2] == y[2] else bool(x[1] & y[1])
    for h, left in use.items():
        while left:
            comp = [left.pop()]
            for x in comp:
                for y in [y for y in left if near(x, y)]:
                    left.remove(y)
                    comp.append(y)
            if len(comp) > 1:
                out[tuple(sorted(repr(x[0]) for x in comp)), lab(h)] += 1
    return out


class XWorld(World):
    """P.CL: name -> (kind, fn).  'W': fn(w, d, u, q, r, f) holds for each Pay / Redo of side d, seen or not.
    'P': fn(w, d, u, q, hist, how) is equal on both sides for each version seen (how 'seen') or named in a Build (how = its kind);
    hist = [(r, f, tip height)] of side d's versions of u up to this one.  'J': fn(w, d, u, q, hist) = set of the design's dates
    shown; it is matched like P and J2, J3 hold for the union of the game's window and these dates.  'G': fn(w, move).
    """

    def __init__(s, P, b, extra=(), weak=False, **k):
        World.__init__(s, P, b, **k)
        s.weak = weak
        s.srv = ({}, {})
        s.extra = tuple(extra)
        s.wt = Fr(1)
        s.when = ({}, {})
        s.wsess = {}
        s.mem = {}

    # whether this version meets the W clauses; with weak=True, those outside P.STRICT need only fail alike on both
    # sides
    def served(s, d, u, q, r, f):
        return s.srv[d].get(u, [True])[0] and all(
            s.P.CL[c][1](s, d, u, q, r, f) for c in s.extra if s.P.CL[c][0] == 'W'
        )

    def book(s, d, u, q, r, f):
        s.srv[d][u] = s.srv[d].get(u, []) + [s.served(d, u, q, r, f)]
        World.book(s, d, u, q, r, f)
        s.when[d].setdefault(u, []).append(s.P.height(s.L))

    def hist(s, d, u, k=None):
        h = [x + (t,) for x, t in zip(s.vers[d].get(u, []), s.when[d].get(u, []))]
        return h if k is None else h[: k + 1]

    # runs [(d,u,q,r,f)], shown ([(u,q,hist)] per side), how
    def parts(s, m):
        k = m[0]
        t = s.P.height(s.L)
        U = 'U' in s.level
        if k == 'block' and not U:
            m = s.lists(m)
            k = 'build'
        if k == 'pay':
            R = [(d, s.nu, m[1 + d], m[1 + d][4], m[1 + d][3]) for d in (0, 1)]
        elif k == 'redo':
            R = [(d, m[1], s.plan[d][m[1]], m[2], m[3]) for d in (0, 1)]
        elif k == 'qpay':
            return [(m[1], m[2], m[3], m[3][4], m[3][3])], None, None
        elif k == 'qredo':
            return [(m[1], m[2], s.plan[m[1]][m[2]], m[3], m[4])], None, None
        elif k == 'build':
            return (
                [],
                [[(x[0], s.plan[d][x[0]], s.hist(d, *x)) for x in m[2 + d] if not isinstance(x, int)] for d in (0, 1)],
                'block' if m[1] == 'mine' else m[1],
            )
        else:
            return [], None, None
        return R, U and [[(u, q, s.hist(d, u) + [(r, f, t)])] for d, u, q, r, f in R] or None, 'seen'

    def wnew(s, sh, how):
        J = [s.P.CL[c][1] for c in s.extra if s.P.CL[c][0] == 'J']
        sess = dict(s.wsess)
        for u, q, h in sh[0]:
            W = (
                set()
                if how == 'none'
                else {win(ep(h[-1][0])).union(*[{('d', x) for x in fn(s, 0, u, q, h)} for fn in J])}
            )
            sess[u] = (q, [y[1] for y in sh[1] if y[0] == u][0], sess.get(u, (0, 0, set()))[2] | W)
        return sess

    def wasks(s, l):
        return [(frozenset((c, e) for e in x[0] for c in 'gd'),) + tuple(x[1:]) for x in l]

    def allowed(s, m):
        if m[0] == 'x':
            return 'U' in s.level or m[1] in getattr(s.P, 'XFREE', ())
        if not World.allowed(s, m):
            return False
        if not s.extra:
            return True
        R, sh, how = s.parts(m)
        CL = [s.P.CL[c] for c in s.extra]
        J = any(k in 'JN' for k, _ in CL)
        for c, (k, fn) in zip(s.extra, CL):
            if (
                k == 'W'
                and (not s.weak or c in s.P.STRICT)
                and not all(fn(s, *x) for x in R)
                or k == 'G'
                and not fn(s, m)
            ):
                return False
        # one side names an unserved version iff the other does
        if sh and s.weak:
            ok = [s.served(*R[d]) if R else all(s.srv[d][u][len(h) - 1] for u, q, h in sh[d]) for d in (0, 1)]
            if not all(ok):
                return ok[0] == ok[1]
        if sh:
            key = lambda d, u, q, h: (u, how != 'none' and (ep(h[-1][0]), h[-1][1])) + tuple(
                fn(s, d, u, q, h, how) if k == 'P' else how != 'none' and frozenset(fn(s, d, u, q, h))
                for k, fn in CL
                if k in 'PJ'
            )
            if Counter(key(0, *x) for x in sh[0]) != Counter(key(1, *x) for x in sh[1]):
                return False
        if J and (sh or m[0] == 'ask' and 'D' in s.level):
            se = s.wnew(sh, how) if sh else s.wsess
            a = s.wasks(s.asks + ([] if sh else [(set(m[1][1]), m[1][0], m[2][0])]))
            # 'N': notes shown twice in meeting windows agree in fn
            lab = lambda d: lambda h: tuple(fn(s, d, h) for k, fn in CL if k == 'N')
            return wtrails(se, a, 0, s.on('J3'), lab(0)) == wtrails(se, a, 1, s.on('J3'), lab(1))
        return True

    def shown(s, u, e, *fs):
        World.shown(s, u, e, *fs)
        s.wsess = s.pend

    def one(s, m):
        sh, how = s.parts(m)[1:] if s.allowed(m) else (None, None)
        s.pend = s.wnew(sh, how) if sh else s.wsess
        wt = s.wt
        out = World.do(s, m)
        for w in out:
            w.wt = wt / len(out)
        return out

    def do(s, m):
        global TAPE
        if not getattr(s.P, 'branch', False) or m[0] not in (
            'pay', 'qpay', 'redo', 'qredo', 'addr', 'qaddr', 'build', 'block', 'wake', 'qwake', 'ask', 'qask',
        ):
            return s.one(m)
        P = s.P
        s.P = None
        blob = pickle.dumps(s, -1)
        s.P = P
        todo, out = [[]], []
        while todo:
            pre = todo.pop()
            w = s if not pre else pickle.loads(blob)
            w.P = P
            TAPE = {'pre': pre, 'got': []}
            try:
                res = w.one(m)
                got = TAPE['got']
            finally:
                TAPE = None
            p = Fr(1)
            for i, x in got:
                p *= Fr(x[i], sum(x))
            for y in res:
                y.wt *= p
            out += res
            for k in range(len(pre), len(got)):
                todo += [[g[0] for g in got[:k]] + [j] for j, x in enumerate(got[k][1]) if x and j > got[k][0]]
        return out

    # ---- A's head
    def q_wait(s, coin, k):
        for _ in range(k):
            s.block(coin, T())

    def q_x(s, coin, name, *a):
        return getattr(s.P, 'x_' + name)(s, Coins(s.step, True), *a)

    # own payment of v to 'to', with a funding id and the least fee; over = ((coin label, source), ..) fixes coins
    def q_own(s, coin, spend, to, v, over, memo=0, info=None):
        ov = {l: (s.owncoins[x].get(l, C(0)) if isinstance(x, int) else s.ref(x)) for l, x in over}
        c = Coins(s.step, True, ov)
        I = []
        for k in spend:
            for a in s.aaddr:
                s.anotes[k] = s.anotes.get(k) or s.P.take(s.aw, a, s.L, s.opens[k])
            if not s.anotes[k]:
                return s.show(None)
            I.append(s.anotes[k])
        f = s.P.F0
        r = s.P.pay(
            [s.aw],
            s.L,
            I + [(s.ref(to), v, 0)],
            sum(n['v'] for n in I) - v - f,
            f,
            s.P.height(s.L),
            C(100 + s.step) if info is None else s.ref(info),
            s.ref(memo),
            c,
            2 if s.inband and not memo else None,
        )
        if not (r and r[0]) or isinstance(r[0], list):
            return s.show(None)
        s.show(r[0])
        s.pool.append(r[0])
        s.opens.append(r[2 if s.inband and r[2] and getattr(s.P, 'give_cell', False) else 1][len(I)])
        s.owncoins.append(c.log)


class XGame:
    """cls: list of classes (worlds of b = 0, worlds of b = 1) with equivalent views and equal weight."""

    def __init__(s, P, **k):
        s.cls = [([XWorld(P, 0, **k)], [XWorld(P, 1, **k)])]
        s.log = []

    def clone(s, i=None):
        g = XGame.__new__(XGame)
        g.cls = [tuple([x.clone() for x in l] for l in c) for c in (s.cls if i is None else [s.cls[i]])]
        g.log = list(s.log)
        return g

    w0 = property(lambda s: s.cls[0][0][0])
    size = property(lambda s: sum(len(c[0]) + len(c[1]) for c in s.cls))

    def do(s, m):
        def gate(x):
            try:
                return int(bool(x.allowed(m)))
            except (IndexError, KeyError):
                return 2

        def step(x):
            try:
                return x.do(m)
            except (IndexError, KeyError):
                return [None]

        s.log.append(m)
        new = []
        for c in s.cls:
            if len({gate(x) for l in c for x in l}) > 1:
                return 'HIDDEN BIT'
            n0 = len(c[0][0].view)
            W = [[y for x in l for y in step(x)] for l in c]
            cl = []
            void = {y is None for l in W for y in l}
            if len(void) > 1:
                return 'HIDDEN BIT'
            if True in void:
                raise IndexError
            # nothing shown
            if all(len(y.view) == n0 for l in W for y in l):
                new.append(tuple(W))
                continue
            for d in (0, 1):
                for y in W[d]:
                    v = XView(y.view)
                    for z in cl:
                        if same(z[0], v):
                            z[1 + d].append(y)
                            break
                    else:
                        if d:
                            s.cls = [tuple(W)]
                            return 'won'
                        cl.append((v, [y], []))
            for z in cl:
                if sum(y.wt for y in z[1]) != sum(y.wt for y in z[2]):
                    s.cls = [tuple(W)]
                    return 'won'
                if (
                    len(
                        {
                            repr(
                                (
                                    x.K,
                                    x.owner,
                                    x.qowner,
                                    x.plan,
                                    x.vers,
                                    x.sess,
                                    x.asks,
                                    x.meta,
                                    sorted(map(repr, x.form)),
                                )
                            )
                            for x in z[1] + z[2]
                        }
                    )
                    > 1
                ):
                    return 'HIDDEN BIT'
                new.append((z[1], z[2]))
        s.cls = new
        return 'same'


def S2(w, q, late=0):
    """S2 on a copy of world w: plan q is built, valid, found and taken; else the plug-in's reason for the refusal."""
    w = w.clone()
    P, c = w.P, Coins('s2')
    W = w.wal(q[0])
    P.why = ''
    if any(h not in w.notes for h in ins(q)):
        return 'a booked note is not held'
    r = P.pay(
        [W] + [w.W[w.K[w.b][h][0]] for h in ins(q)],
        w.L,
        [w.notes[x[1]] if x[0] == 'in' else (w.ref(x[1]), x[2], 0) for x in q[1]],
        q[2],
        q[3],
        q[4],
        w.ref(q[5]),
        C('memo'),
        c,
        3 if w.inband else None,
    )
    if not (r and r[0]):
        return 'Pay fails: ' + P.why
    B = P.build(w.L, 'block', [r[0]], c)
    L = B and P.valid(w.L, B)
    if not L or not P.has(B, r[0]):
        return 'not valid or not found: ' + P.why
    if not all(
        game.occurs(x, B) for x in ([r[2][j] for j, y in enumerate(q[1]) if y[0] == 'sl'] if w.inband else [C('memo')])
    ):
        return 'memo not carried'
    h = P.height(L)
    O = r[2 if w.inband else 1]
    for _ in range(late):
        L = P.valid(L, T())
    for j, x in enumerate(q[1]):
        if x[0] == 'sl':
            n = P.take(w.W[w.owner[w.b][x[1][1]]], w.ref(x[1]), L, O[j])
            if not n or (n['v'], n['born']) != (x[2], h):
                return 'Take wrong: ' + P.why
    n = P.take(W, O['rest'][0], L, O['rest'][1])
    rest = sum(w.K[w.b][x][1] for x in ins(q)) - sum(o[2] for o in outs(q)) - q[2] - q[3]
    return None if n and (n['v'], n['born']) == (rest, h) else 'Take of the rest wrong: ' + P.why
