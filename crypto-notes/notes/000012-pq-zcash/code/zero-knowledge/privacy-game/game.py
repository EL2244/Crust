"""The challenger of the privacy game.  One World = one real run with bit b, plus the two books."""

import pickle, itertools
from collections import Counter
from sym import *

E, VMAX = 3, 9  # the game's parameters


def ep(t):
    return t // E


class Coins:
    """Fresh names.  The adversary's coins are its own names and may be fixed label by label."""

    def __init__(s, tag, adv=False, over=None):
        s.tag, s.adv, s.over, s.n, s.log = tag, adv, over or {}, 0, {}

    def __call__(s, label, sort='F'):
        s.n += 1
        first = label not in s.log
        t = s.over[label] if first and label in s.over else (A if s.adv else N)((label, s.tag, s.n), sort)
        s.log.setdefault(label, t)
        return t


FAIL, REFUSED = C('fail'), C('refused')
# A plan side is (payer, slots, v, f, r, info, memo); a slot is ('in', h), ('sl', address ref, value) or ('op', ref,
# value).
ins = lambda q: [x[1] for x in q[1] if x[0] == 'in']
outs = lambda q: [x for x in q[1] if x[0] != 'in']
text = lambda x: x[3] if len(x) > 3 else 0  # in band: the private text of an output
# in band the memo field is the cell count k (0 reads as 2)
cells = lambda q: q[6] if q[6] in (1, 3) else 2


def occurs(t, x):
    return t == x or TAB[x][0] in 'ts' and any(occurs(t, y) for y in TAB[x][2])


def J_literal(sess, asks, ref):
    """J read literally: search for one bijection of slots per payment.  sess: u -> (P0, P1, set of epochs)."""
    us = list(sess)
    if any(len(sess[u][0][1]) != len(sess[u][1][1]) for u in us):
        return False

    def cand(u):
        a, b, es = sess[u]
        for p in itertools.permutations(range(len(a[1]))):
            z = [(x, b[1][j]) for x, j in zip(a[1], p)]
            # J1
            if any(
                (x[0] == 'op') != (y[0] == 'op')
                or x[0] == 'op'
                and (ref(x[1]), x[2], text(x)) != (ref(y[1]), y[2], text(y))
                for x, y in z
            ):
                continue
            # J3
            if len(es) > 1 and any((x[0] == 'in') != (y[0] == 'in') for x, y in z):
                continue
            yield [
                ({e, e + 1}, x[1] if x[0] == 'in' else ('slot', u, j), y[1] if y[0] == 'in' else ('slot', u, j))
                for j, (x, y) in enumerate(z)
                for e in es
            ]

    # J2
    ok = lambda l, m: all(not x[0] & y[0] or (x[1] == y[1]) == (x[2] == y[2]) for x in l for y in m)

    def go(i, sh):
        return i == len(us) or any(ok(c, c) and ok(c, sh) and go(i + 1, sh + c) for c in cand(us[i]))

    return ok(asks, asks) and go(0, list(asks))


def trails(sess, asks, d, off):
    """Fast form of J2 + J3: the uses of one note, split into components under 'windows meet, or same payment'."""
    use = {}
    for u, y in sess.items():
        for h in ins(y[d]):
            for e in y[2]:
                use.setdefault(h, []).append(((u, e), {e, e + 1}, u))
    for s, x in enumerate(asks):
        use.setdefault(x[1 + d], []).append((s, x[0], None))

    def near(x, y):
        if x[2] is not None and x[2] == y[2]:
            return x[0] == y[0] or 'J3' not in off
        return (
            bool(x[1] & y[1])
            and ('J2askask', 'J2askpay', 'J2paypay')[(x[2] is not None) + (y[2] is not None)] not in off
        )

    out = Counter()
    for left in use.values():
        while left:
            comp = [left.pop()]
            for x in comp:
                for y in [y for y in left if near(x, y)]:
                    left.remove(y)
                    comp.append(y)
            if len(comp) > 1:
                out[tuple(sorted(repr(x[0]) for x in comp))] += 1
    return out


class World:
    def __init__(s, P, b, level='UDN', off=(), inband=None, check=False):
        s.P, s.b, s.level, s.off, s.inband, s.check = P, b, level, frozenset(off), inband, check
        s.L = P.setup(Coins('pp', True))
        s.step = 0
        s.view = []
        s.W, s.notes, s.addrs, s.qaddrs, s.pays, s.reqs = {}, {}, [], {}, {}, []  # the one real world
        # handle -> [owner, value, born, spent]
        s.K = ({}, {})
        s.owner = ([], [])
        s.sess, s.asks, s.ngive = {}, [], 0
        # per side: u -> plan, [(r, f)]
        s.plan, s.vers, s.qowner, s.landed, s.nu, s.form = ({}, {}), ({}, {}), ([], []), set(), 0, set()
        s.aw = P.new(Coins('aw', True))
        s.aaddr = [P.addr(s.aw, Coins('aa', True)) for _ in range(2)]
        # the adversary's own tables
        s.pool, s.opens, s.picked, s.owncoins, s.anotes, s.meta, s.built = [], [], [], [], {}, {}, []

    def clone(s):
        P = s.P
        s.P = None
        t = pickle.loads(pickle.dumps(s, -1))
        s.P = t.P = P
        return t

    def show(s, t, sw=''):
        if sw in s.level:
            s.view.append(FAIL if t is None else t)

    def wal(s, w):  # made unseen when side b first names it
        if w not in s.W:
            s.W[w] = s.P.new(Coins(('w', w)))
        return s.W[w]

    # a recipe for a string: constant, address or seen term
    def ref(s, r):
        if not isinstance(r, tuple):
            return C(r)
        return {'h': s.addrs, 'q': s.qaddrs, 'a': s.aaddr, 'k': s.picked, 'o': s.opens, 'u': s.pool}[r[0]][r[1]] or C(0)

    def holder(s, d, a):
        return {'h': s.owner, 'q': s.qowner}[a[0]][d][a[1]]

    # off deletes Pn (equal n), J3 or an arm of J2 (J2paypay, J2askpay, J2askask)
    def on(s, c):
        return c not in s.off

    # ---------------- functions of the books, the queries and public strings; b is never read
    def well(s, d, q, r, f):  # forms, W1, W2
        K = s.K[d]
        I, O = ins(q), outs(q)
        if any(h not in K for h in I):
            return False  # 'in Kd'
        if not 0 <= r <= s.P.height(s.L):
            return False
        if any(type(x) is not int for x in [q[2], f, r] + [o[2] for o in O]):
            return False
        if len(set(I)) < len(I):
            return False
        if any(K[h][3] for h in I):
            return False
        if any(K[h][2] > r for h in I):
            return False
        rest = sum(K[h][1] for h in I) - sum(o[2] for o in O) - q[2] - f
        if any(o[2] < 0 for o in O if o[0] == 'sl') or rest < 0:
            return False
        if any(o[2] > VMAX for o in O if o[0] == 'sl') or rest + f > VMAX:
            return False
        if f < 0 or any(
            o[1][0] == 'q' and (o[0] == 'op' or o[1][1] >= len(s.qowner[d])) for o in O if isinstance(o[1], tuple)
        ):
            return False
        if any(o[0] == 'sl' and o[1][0] not in 'hq' for o in O):
            return False
        if 'N' not in s.level and any(o[0] == 'op' for o in O):
            return False
        return not s.inband or len(O) <= cells(q)

    def J(s, sess, asks):
        op = lambda q: Counter((s.ref(o[1]), o[2], text(o)) for o in q[1] if o[0] == 'op')
        r = all(op(y[0]) == op(y[1]) for y in sess.values()) and trails(sess, asks, 0, s.off) == trails(
            sess, asks, 1, s.off
        )
        if s.check:
            assert r == J_literal(sess, asks, s.ref), ('J differs', sess, asks)
        return r

    # P on the plans and J, for new = [(u, P0, P1, epoch)]
    def showing(s, new):
        sess = dict(s.sess)
        for u, q0, q1, e in new:
            if any(q0[j] != q1[j] for j in (2, 5, 6)):
                return False
            if s.on('Pn') and len(q0[1]) != len(q1[1]):
                return False
            sess[u] = (q0, q1, sess.get(u, (0, 0, set()))[2] | {e} - {None})
        return s.J(sess, s.asks)

    def lists(s, m):  # Block(names) is Build followed by Block
        flat = lambda g: [g] if isinstance(g, int) else [z for y in g if y != '/' for z in flat(y)]
        return ('build', 'mine') + tuple(
            tuple(s.meta[j][d] if s.pool[j] is None else j for j in flat(m[1])) for d in (0, 1)
        )

    def forms(s, kind, X):
        return [(x[0], None if kind == 'none' else ep(s.vers[0][x[0]][x[1]][0])) for x in X if not isinstance(x, int)]

    def allowed(s, m):
        k = m[0]
        U = 'U' in s.level
        span = lambda x: x and list(x) == list(range(x[0], x[-1] + 1))
        if k == 'ask' and not (span(m[1][1]) and span(m[2][1])) or k == 'qask' and not span(m[3]):
            return False
        inbook = lambda d, h: h[0] == 'd' or h in s.K[d]
        if (m[1] if k == 'build' else k.lstrip('q')) in getattr(s.P, 'absent', ()):
            return False
        if k == 'pay':
            q0, q1 = m[1:]
            if not (s.well(0, q0, q0[4], q0[3]) and s.well(1, q1, q1[4], q1[3])):
                return False
            return not U or q0[3:5] == q1[3:5] and s.showing([(s.nu, q0, q1, ep(q0[4]))])
        if k == 'redo':
            _, u, r, f = m
            if not all(u in s.plan[d] and s.well(d, s.plan[d][u], r, f) for d in (0, 1)):
                return False
            return not U or s.showing([(u, s.plan[0][u], s.plan[1][u], ep(r))])
        if k == 'ask':
            if not (inbook(0, m[1][0]) and inbook(1, m[2][0])):
                return False
            return 'D' not in s.level or m[1][1] == m[2][1] and s.J(s.sess, s.asks + [(set(m[1][1]), m[1][0], m[2][0])])
        if k == 'qpay':
            _, d, u, q = m
            return u <= s.nu and u not in s.plan[d] and s.well(d, q, q[4], q[3])
        if k == 'qredo':
            _, d, u, r, f = m
            return u in s.plan[d] and s.well(d, s.plan[d][u], r, f)
        if k == 'qask':
            return inbook(m[1], m[2])
        if k == 'block' and not U:
            return s.allowed(s.lists(m))
        if k == 'build':
            _, kind, X0, X1 = m
            full = kind != 'none'
            if (
                any(not isinstance(x, int) and x[0] not in s.plan[d] for d in (0, 1) for x in X0 + X1)
                or kind == 'merge'
                and not U
            ):
                return False
            if any(not isinstance(x, int) and x[1] >= len(s.vers[d][x[0]]) for d in (0, 1) for x in (X0, X1)[d]):
                return False
            key = lambda d, x: (
                ('s', s.pool[x])
                if isinstance(x, int)
                else (x[0], full and ep(s.vers[d][x[0]][x[1]][0]), full and s.vers[d][x[0]][x[1]][1])
            )
            if Counter(key(0, x) for x in X0) != Counter(key(1, x) for x in X1):
                return False
            return s.showing([(u, s.plan[0][u], s.plan[1][u], e) for u, e in s.forms(kind, X0)])
        if k == 'hear' and not isinstance(m[1], int) and all(z[0][0] != m[1][1] for z in s.meta.values()):
            return False
        return {'give': 'N', 'hear': 'D' if k == 'hear' and isinstance(m[1], int) else 'U', 'maul': 'U'}.get(
            k, ''
        ) in s.level

    # ---------------- the queries
    def do(s, m):
        """Runs one move; returns the equally likely successor worlds (more than one only where an order is random)."""
        s.step += 1
        if not s.allowed(m):
            s.view.append(REFUSED)
            return [s]
        if m[0] == 'block' and 'U' not in s.level:
            m = s.lists(m)
        return getattr(s, 'q_' + m[0])(Coins(str(s.step)), *m[1:]) or [s]

    def q_addr(s, coin, w0, w1):
        a = s.P.addr(s.wal((w0, w1)[s.b]), coin)
        s.show(a)
        if a is None:
            return
        s.addrs.append(a)
        s.owner[0].append(w0)
        s.owner[1].append(w1)

    def q_qaddr(s, coin, d, w):
        if d == s.b:
            s.qaddrs[len(s.qowner[d])] = s.P.addr(s.wal(w), coin)
        s.qowner[d].append(w)

    def run(s, coin, u, q, r, f, new=False):  # the real Pay (new u) or Redo; None is fail
        # payer, then owners
        ws = [s.wal(w) for w in [q[0]] + [s.K[s.b][h][0] for h in ins(q) if h in s.notes]]
        if not new:
            st = s.pays.get(u, {}).get('st')
            x = st and s.P.redo(ws, s.L, st, r, f, coin)
            return x and x + (st,)
        if any(x[1][0] == 'q' and x[1][1] not in s.qaddrs for x in outs(q) if isinstance(x[1], tuple)):
            return None
        if any(h not in s.notes for h in ins(q)):
            return None  # a note that Take refused unseen
        # no open / sealed mark
        plan = [s.notes[x[1]] if x[0] == 'in' else (s.ref(x[1]), x[2], text(x)) for x in q[1]]
        return s.P.pay(ws, s.L, plan, q[2], f, r, s.ref(q[5]), s.ref(q[6]), coin, cells(q) if s.inband else None)

    def book(s, d, u, q, r, f):
        s.plan[d][u] = q
        s.vers[d].setdefault(u, []).append((r, f))
        s.nu = max(s.nu, u + 1)

    # store the real version; requests may come first
    def keep(s, coin, u, q, x, seen):
        ver = {'up': None, 'O': x and x[1], 'cells': x and x[2], 'seen': seen}
        y = s.pays.setdefault(u, {'st': None, 'ver': []})
        y['ver'].append(ver)
        # a failed Pay may keep its plan: (None, None, None, state)
        if x:
            y['st'] = x[3]
        if x and x[0]:
            s.deliver(q[0], ver, x[0], coin)
        return ver

    def deliver(s, w, ver, up, coin):
        if isinstance(up, list):
            for req, st in up:
                s.request(w, req, st, ver, coin, 'D' in s.level)
        else:
            ver['up'] = up
            ver.setdefault('made', s.step)
            if ver['seen']:
                s.show(up)
                s.meta[len(s.pool)] = ver['seen']
                s.pool.append(up)

    def request(s, w, req, st, ver, coin, seen):
        if seen:
            s.show(req)
            s.reqs.append((w, st, req, ver))
        else:
            s.hear(w, st, s.P.serve(s.L, req, coin), ver, coin, False)

    def hear(s, w, st, y, ver, coin, seen=True):
        msg, up = s.P.hear(s.W[w], s.L, st, y or C(0), coin)
        if seen:
            s.show(msg)
        if not (up and ver):
            return
        # late outputs, alike
        ver['O'], ver['cells'] = up[1:3]
        s.deliver(w, ver, up[0], coin)
        return seen and ver['seen'] and s.openings([(ver['seen'][0][0], ver)])

    def shown(s, u, e, *fs):
        s.form |= {(u, e, f) for f in fs}
        s.sess[u] = (s.plan[0][u], s.plan[1][u], s.sess.get(u, (0, 0, set()))[2] | {e} - {None})

    # open openings of (u, version) in l, ties at random
    def openings(s, l):
        op = []
        for u, ver in [x for x in l if x[1]['O']]:
            q = s.plan[s.b][u]
            rank = [(s.ref(x[1]), x[2]) for x in s.plan[0][u][1] + q[1] if x[0] == 'op']
            op += [((u, rank.index((s.ref(x[1]), x[2]))), ver['O'][j]) for j, x in enumerate(q[1]) if x[0] == 'op']
        old = [x for x in op if x[1] in s.opens]
        op = sorted(set(op) - set(old))
        res = []
        if old:
            s.show(S(T(C(k), o) for k, o in old))
        orders = [p for p in itertools.permutations(op) if [x[0] for x in p] == [x[0] for x in op]]
        for p in orders:
            w = s.clone() if len(orders) > 1 else s
            res.append(w)
            for _, o in p:
                w.show(o)
                w.opens.append(o)
        return res

    def pair(s, coin, u, Q, RF):  # a two-sided Pay or Redo
        x = s.run(coin, u, Q[s.b], *RF[s.b], u == s.nu)
        U = 'U' in s.level
        if not (x and x[0]) and U:
            return s.show(None)
        for d in (0, 1):
            s.book(d, u, Q[d], *RF[d])
        name = tuple((u, len(s.vers[d][u]) - 1) for d in (0, 1))
        ver = s.keep(coin, u, Q[s.b], x, U and name)
        if not U:
            s.meta[len(s.pool)] = name
            s.pool.append(None)
            return
        s.shown(u, ep(RF[0][0]), RF[0][1])
        return s.openings([(u, ver)])

    def q_pay(s, coin, q0, q1):
        return s.pair(coin, s.nu, (q0, q1), ((q0[4], q0[3]), (q1[4], q1[3])))

    def q_redo(s, coin, u, r, f):
        return s.pair(coin, u, (s.plan[0][u], s.plan[1][u]), ((r, f), (r, f)))

    def q_qpay(s, coin, d, u, q):
        s.q_qredo(coin, d, u, q[4], q[3], q)  # one side

    def q_qredo(s, coin, d, u, r, f, q=None):
        new = bool(q)
        q = q or s.plan[d][u]
        if d == s.b:
            s.keep(coin, u, q, s.run(coin, u, q, r, f, new), None)
        s.book(d, u, q, r, f)

    # kinds merge, block, none; 'mine' = block, then Block
    def q_build(s, coin, kind, X0, X1):
        X = (X0, X1)[s.b]
        V = [(x[0], s.pays[x[0]]['ver'][x[1]]) for x in X if not isinstance(x, int)]
        ups = [s.pool[x] if isinstance(x, int) else s.pays[x[0]]['ver'][x[1]]['up'] for x in X]
        if kind == 'none':
            B = None if any(v['O'] is None for _, v in V) else C('none')
        else:
            B = None if None in ups else s.P.build(s.L, kind, ups, coin)
        if B is None:
            return s.show(None)
        for (u, e), x in zip(s.forms(kind, X0), [x for x in X0 if not isinstance(x, int)]):
            s.shown(u, e, s.vers[0][u][x[1]][1])
        s.show(B)
        if kind == 'merge':
            s.pool.append(B)
        # A may take it apart
        if kind == 'block':
            s.built.append(B)
            s.pool += un(B, 't')
        if kind == 'mine':
            s.block(coin, B)
        return s.openings(V)

    def ask(s, coin, h, S_, seen):  # a decoy is ('d', wallet, name)
        if h[0] != 'd' and h not in s.notes:
            return None
        w = h[1] if h[0] == 'd' else s.K[s.b][h][0]
        r = s.P.ask(s.wal(w), s.L, h[2] if h[0] == 'd' else s.notes[h], S_, coin)
        return r and not s.request(w, r[0], r[1], None, coin, seen)

    def q_ask(s, coin, x0, x1):
        if not s.ask(coin, *(x0, x1)[s.b], 'D' in s.level):
            return s.show(None, 'D')
        if 'D' in s.level:
            s.asks.append((set(x0[1]), x0[0], x1[0]))

    def q_qask(s, coin, d, h, S_):
        if d == s.b:
            s.ask(coin, h, S_, False)

    # x: the honest answer to request x, or a seen term
    def q_hear(s, coin, q, x):
        # Ask or Pay session
        w, st, _, ver = s.reqs[q] if isinstance(q, int) else (s.sess[q[1]][s.b][0], s.pays[q[1]]['st'], 0, None)
        y = s.P.serve(s.L, s.reqs[x][2], Coins(s.step, True)) if isinstance(x, int) else s.ref(x)
        s.show(y)
        return s.hear(w, st, y, ver, coin)

    def take(s, w, a, x):  # C hands a wallet every string it took
        n = s.P.take(s.W[w], a, s.L, x)
        if n:
            s.W[w].setdefault('took', []).append((a, x))
        return n

    def q_give(s, coin, a, x):
        n = s.take(s.owner[s.b][a], s.addrs[a], s.ref(x))
        if n is None:
            return s.show(None)
        s.show(T(C(n['v']), C(n['born'])))
        g = ('g', s.ngive)
        s.ngive += 1
        s.notes[g] = n
        for d in (0, 1):
            s.K[d][g] = [s.owner[d][a], n['v'], n['born'], False]

    def q_block(s, coin, groups):
        def merge(g):  # U on: the adversary merges as it likes
            if isinstance(g, int):
                return s.pool[g]
            if g[0] == '/':
                x, y = merge(g[1]), merge(g[2])
                return x and y and s.P.unmerge(s.L, x, y, mc)
            x = [merge(y) for y in g]
            return None if None in x else s.P.merge(s.L, x, mc)

        mc = Coins(s.step, True)
        B = [merge(g) for g in groups]
        s.block(coin, None if None in B else T(*B))

    def q_mine(s, coin, j):
        s.block(coin, s.built[j])

    def block(s, coin, B):
        L = None if B is None else s.P.valid(s.L, B)
        if L is None:
            return s.show(C('invalid'))
        s.L = L
        s.show(C('valid'))
        now = s.P.height(L)
        for u in [u for u in sorted(s.pays) if u not in s.landed]:  # in order of u
            # of shown form only
            y = s.pays[u]
            k = [
                k
                for k, (v, (r, f)) in enumerate(zip(y['ver'], s.vers[s.b][u]))
                if v['up'] and (u, ep(r), f) in s.form and s.P.has(B, v['up'])
            ]
            if not k:
                continue
            k.sort(key=lambda k: y['ver'][k]['made'])  # the first made
            s.landed.add(u)
            f = s.vers[s.b][u][k[0]][1]
            O = y['ver'][k[0]]['cells' if s.inband else 'O']
            s.show(C((u, f)))
            for d in [d for d in (0, 1) if u in s.plan[d]]:
                q, K = s.plan[d][u], s.K[d]
                K[(u, 0)] = [q[0], sum(K[h][1] for h in ins(q)) - sum(o[2] for o in outs(q)) - q[2] - f, now, False]
                for j, x in enumerate(q[1]):
                    if x[0] == 'in':
                        K[x[1]][3] = True
                    if x[0] == 'sl' and x[1][0] in 'hq':
                        K[(u, j + 1)] = [s.holder(d, x[1]), x[2], now, False]
            q = s.plan[s.b][u]
            got = {(u, 0): s.take(q[0], *O['rest'])}  # nothing is shown
            for j, x in enumerate(q[1]):
                # a place on L
                if x[0] == 'sl' and x[1][0] in 'hq':
                    got[(u, j + 1)] = s.take(
                        s.holder(s.b, x[1]), s.ref(x[1]), O[j] if not s.inband or occurs(O[j], B) else C(0)
                    )
            s.notes.update({h: n for h, n in got.items() if n})

    def q_wake(s, coin, w0, w1, seen=True):  # each output opens a session
        w = (w0, w1)[s.b]
        out = s.P.wake(s.wal(w), s.L, coin)
        for sw, m, st in out:
            if sw == 'D':
                s.request(w, m, st, None, coin, seen and 'D' in s.level)
            elif seen:
                s.show(m, 'U')
                s.pool.append(m)
        # an empty Wake is a session too
        if seen and not out and 'D' in s.level:
            s.reqs.append((w, None, C(0), None))
        if seen:
            s.show(C('woken'))

    def q_qwake(s, coin, d, w):
        if d == s.b:
            s.q_wake(coin, w, w, False)

    # empty blocks up to the first height of the next epoch
    def q_tick(s, coin):
        e = ep(s.P.height(s.L))
        while ep(s.P.height(s.L)) == e:
            s.block(coin, T())

    # ---------------- what the adversary does in its head; the results join the view, so they count as tests
    # all subterms at path; a multiset step branches
    def walk(s, t, path):
        if not path:
            return [t]
        k = TAB[t]
        if k[0] == 's' and k[2]:
            return [y for x in k[2] for y in s.walk(x, path[1:])]
        return s.walk(k[2][path[0]], path[1:]) if k[0] in 'tp' and path[0] < len(k[2]) else [C('none')]

    def q_pick(s, coin, j, path):
        xs = s.walk(s.view[j], path)
        out = []
        for x in xs:
            w = s.clone() if len(xs) > 1 else s
            w.picked.append(x)
            w.view.append(x)
            out.append(w)
        return out

    # replace one seen term by another, outside proofs
    def q_maul(s, coin, where, j, old, new):
        a, b = s.ref(old), s.ref(new)

        def sub(t):
            k = TAB[t]
            return b if t == a else T(*map(sub, k[2])) if k[0] == 't' else S(map(sub, k[2])) if k[0] == 's' else t

        l = s.pool if where == 'up' else s.opens
        l.append(sub(l[j]))
