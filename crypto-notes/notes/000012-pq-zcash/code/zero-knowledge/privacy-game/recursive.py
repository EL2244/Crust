"""Recursive design as plug-ins: Recursive = opaque memos, RecursiveMemos (recursive_memos.py) = memos in band.
Height r of the game = chain length l = r + 1.  Wire places: a cell is a multiset of (place name, first word, second word); the place name is a fresh name kept
across versions (= a uniform order inside the cell).  cells='exact': the split into cells is enumerated; 'flat': one list (split unseen)."""

from extension import *
from moves import H, AD, K, O, IN, SL, OP, A_, B_, R_, Y_, both

INF = 10**6


class Recursive:
    VMAX, F0, XV, W, why, STRICT = 9, 0, 0, False, '', ('age',)

    def __init__(
        s, plant=None, C=4, E=3, lag=1, K=3, exp='info', cells='exact', once=True, cut=1, svc=False, off=1, sh=0
    ):
        # fmt: off
        s.x, s.C, s.E, s.lag, s.K, s.exp, s.cells, s.once, s.cut, s.sync = (
            plant, C, E, lag, K, exp, cells, once, cut, svc,
        )
        # fmt: on
        s.off = lag * off
        s.sh = int(sh)
        s.branch = cells == 'exact' and C < 4
        s.START = [
            ('addr', 0, 0),
            ('addr', 0, 0),
            ('addr', 1, 1),
            both((0, (SL(H(0), 2), SL(H(1), 1)), -5, 0, 0, 11, 0)),
            ('block', (0,)),
            ('tick',),
            both((1, (SL(H(2), 2),), -2, 0, E, 12, 0)),
            ('block', (1,)),
        ]
        # the C largest ages
        gap = lambda w, d, q, r: sum(sorted(max(0, s.epl(r + 1) - (w.K[d][h][2] + s.off) // E) for h in ins(q))[-C:])
        s.CL = {
            'ground': ('W', lambda w, d, u, q, r, f: bool(ins(q)) or q[5] not in (0, 1)),
            'acct': ('W', lambda w, d, u, q, r, f: len({w.K[d][h][0] for h in ins(q)}) < 2),
            'lag': ('J', lambda w, d, u, q, h: {s.epl(h[-1][0] + 1), s.epl(h[-1][0] + 1) + 1}),
            'age': ('W', lambda w, d, u, q, r, f: gap(w, d, q, r) <= K),
            'emax': (
                'W',
                lambda w, d, u, q, r, f: not s.long(q[5])
                or s.epl(r + 1) <= ((w.when[d].get(u) or [INF])[0] + s.off) // E + 2,
            ),
            'base': ('P', lambda w, d, u, q, h, how: how != 'none' and h[0][0]),
            'cut': ('P', lambda w, d, u, q, h, how: how in ('block', 'merge') and h[-1][0] + 1 <= s.top(w.L)),
        }
        s.ALL = (
            ['ground', 'acct', 'age']
            + ['lag'] * (not off)
            + {'far': [], 'short': ['base']}.get(exp, ['emax'])
            + ['cut'] * (cut > 1)
        )

    def no(s, why):
        s.why = why
        return None

    def epl(s, l):
        return max(l + s.off - 1 - s.lag, 0) // s.E

    # off = lag: game height t is the design's block t + lag
    def end(s, e):
        return (e + 2) * s.E - 1 - s.off

    # sh = 1: the grid counts game heights
    def top(s, L):
        return s.cut * ((L['h'] + 1 - s.sh) // s.cut) + s.sh

    # ---- keyless
    def setup(s, coin):
        return {'h': 0, 'leaf': {}, 'F': frozenset(), 'first': frozenset(), 'ids': frozenset(), 'bodies': ()}

    def height(s, L):
        return L['h']

    def parse(s, b):  # body -> dict with its items
        eff, e, cl, fee, chg = un(b, 't', 5)
        n, v, ex, id_, A, memo = un(eff, 't', 6)
        id_ = un(id_, 't', 2)[0]
        A = un(A, 't')
        cl = un(cl, 't')
        c = len(A)
        P = [[un(x, 't', 3) for x in un(y, 't' if s.x == 'plan_order' else 's')] for y in cl]
        flat = s.cells == 'flat'
        if not all(isinstance(val(z), int) for z in (n, v, ex, e, fee)):
            raise Bad()
        if val(n) < 1 or c != -(-val(n) // s.C) or sum(map(len, P)) != val(n) or len(cl) != (1 if flat else c):
            raise Bad()
        tx = F('txid', n, v, id_, T(*A)) if s.x == 'sig_no_memo' else F('txid', eff)
        z = C(0)
        it = []
        for j in range(c):
            it.append(
                F(
                    'V',
                    C(j == 0),
                    C(j == c - 1),
                    v if j == 0 else z,
                    fee if j == c - 1 else z,
                    A[j - 1],
                    A[j],
                    id_,
                    chg if j == c - 1 else z,
                    e,
                    cl[0 if flat else j],
                )
            )
            it.append(F('S', A[j], z if s.x == 'sig_no_txid' else tx, C(j), A[j - 1]))
        return dict(
            tx=tx,
            it=it,
            prs=[x for y in P for x in y],
            v=val(v),
            ex=val(ex),
            id=id_,
            A=A,
            memo=memo,
            e=val(e),
            fee=val(fee),
            chg=chg,
        )

    def stamp(s, L, up):
        bs, l, pf, aux = un(up, 't', 4)
        B = [s.parse(b) for b in un(bs, 's')]
        if (
            not B
            or not isinstance(val(l), int)
            or not verify(pf, T(S(i for b in B for i in b['it']), l))
            or len({b['tx'] for b in B}) < len(B)
        ):
            raise Bad()
        return B, val(l)

    def mk_stamp(s, bodies, l, coin, aux=None):
        return T(
            S(bodies),
            C(l),
            prove(T(S(i for b in bodies for i in s.parse(b)['it']), C(l)), True, coin('pf')),
            aux or C(0),
        )

    # lift to l, sorted union, one fresh masked step
    def merge(s, L, ups, coin, l=None):
        try:
            P = [s.stamp(L, u) for u in ups]
        except Bad:
            return s.no('bad stamp')
        l = L['h'] + 1 if l is None else l
        aux = None
        if s.x == 'no_lift':
            l = max(p[1] for p in P)
        if s.x == 'wrap_names':
            aux = S(F('h', un(u, 't')[2]) for u in ups)
        if any(p[1] > l for p in P):
            return s.no('form above the cut waits')
        if len({b['tx'] for p in P for b in p[0]}) < sum(len(p[0]) for p in P):
            return s.no('txid twice')
        return s.mk_stamp([b for u in ups for b in un(un(u, 't')[0], 's')], l, coin, aux)

    def unmerge(s, L, x, y, coin):  # sublist
        try:
            l = s.stamp(L, x)[1]
            s.stamp(L, y)
            keep = [b for b in un(un(x, 't')[0], 's') if b not in un(un(y, 't')[0], 's')]
        except Bad:
            return None
        return s.mk_stamp(keep, l, coin) if keep else None

    def build(s, L, kind, ups, coin):
        mints = [u for u in ups if kind != 'merge' and TAB[u][:2] == ('t', 3)]
        ups = [u for u in ups if u not in mints]
        # a template that takes, in pool order, what passes
        if s.x == 'first_rival':
            keep = []
            for u in ups:
                keep += [u] * bool(s.valid(L, T(*keep, u)))
            ups = keep
        try:
            B = [b for u in ups for b in s.stamp(L, u)[0]]
        except Bad:
            return s.no('bad stamp')
        k = [t for b in B for t in {y for p in b['prs'] for y in p[1:]}] + [b['id'] for b in B if b['id'] != C(0)]
        if len(set(k)) < len(k) or any(0 < b['ex'] <= L['h'] or s.end(b['e']) <= L['h'] for b in B):
            return s.no('rivals or dead')
        m = s.merge(L, ups, coin, s.top(L)) if ups else None
        if kind == 'merge' or ups and not m:
            return m
        # the miner tests its block
        B = T(*[m] * bool(ups), *sorted(mints))
        return B if s.valid(L, B) else None

    def valid(s, L, blk):
        h = L['h'] + 1
        y = (h + s.off) // s.E
        leaf, Fs, t0, ids, bod = dict(L['leaf']), set(L['F']), set(L['first']), set(L['ids']), list(L['bodies'])

        def once(i):
            if i in ids:
                raise Bad()
            ids.add(i)

        try:
            for up in un(blk, 't'):
                if TAB[up][:2] == ('t', 3):  # a mint (id, kappa, v), in clear
                    i, k, v = un(up, 't')
                    once(i)
                    if not isinstance(val(v), int) or not 0 < val(v) <= s.VMAX:
                        return None
                    leaf.setdefault(F('cm', k, F('mint', i), v), h)
                    continue
                B, l = s.stamp(L, up)
                if l > h or s.end(s.epl(l)) < h:
                    return s.no('anchor not held')
                for b, t in zip(B, un(un(up, 't')[0], 's')):
                    e = b['e']
                    k = [z for p in b['prs'] for z in p[1:]] + [b['chg']]
                    if len(set(k)) < len(k) or abs(b['v']) > s.VMAX or 0 < b['ex'] < h or h > s.end(e) or e > s.epl(l):
                        return s.no('rule')
                    for _, a, c in b['prs']:
                        if (e, a) in Fs or (e + 1, c) in Fs:
                            return s.no('filed')
                        Fs.add((y, a if y == e else c))
                        leaf.setdefault(a, h)
                        t0.add((e, a))
                    leaf.setdefault(b['chg'], h)
                    bod.append(t)
                    if b['id'] != C(0):
                        once(b['id'])
                    elif b['v'] < 0:
                        return s.no('unfunded')
        except Bad:
            return s.no('bad')
        return {
            'h': h,
            'leaf': leaf,
            'F': frozenset(Fs),
            'first': frozenset(t0),
            'ids': frozenset(ids),
            'bodies': tuple(bod),
        }

    def has(s, blk, up):
        b = un(un(up, 't')[0], 's')[0]
        return any(b in un(un(x, 't')[0], 's') for x in un(blk, 't') if TAB[x][1] == 4)

    def serve(s, L, req, coin):
        try:
            l = [un(x, 't', 2) for x in un(req, 't')]
            return prove(
                T(C('absent'), req),
                all(val(e) < s.epl(L['h'] + 1) and (val(e), x) not in L['F'] for e, x in l),
                coin('serve'),
            )
        except Bad:
            return None

    # ---- keys and notes
    def new(s, coin):
        sk = coin('sk')
        return {'avk': F('avk', sk), 'vr': F('key', sk, C(4)), 'keys': {}}

    def key(s, w, j):
        be = F('key', w['vr'], C(1), j)
        nk = F('key', w['vr'], C(2), j)
        ak = F('ak', w['avk'], be)
        return dict(be=be, nk=nk, ak=ak, pk=F('pk', ak, F('hnk', nk)), avk=w['avk'])

    def addr(s, w, coin):
        j = coin('j')
        a = s.key(w, j)['pk']
        w['keys'][a] = j
        return a

    def nf(s, n, e):
        x = s.x
        mk = F('mk', n['nk'], n['ak'], n['rcm'], n['psi'])
        if x == 'mk_no_key':
            mk = F('mk', n['pk'], n['rcm'], n['psi'])
        if x in ('mk_no_nk', 'mk_no_rcm', 'mk_no_ak', 'mk_no_psi'):
            mk = F('mk', *[n[k] for k in ('nk', 'ak', 'rcm', 'psi') if x != 'mk_no_' + k])
        if x == 'mk_no_note':
            mk = F('mk', n['nk'], n['ak'])
        return F('nf', mk, C(e % 2 if x == 'nf_no_epoch' else e))

    def spent(s, L, n):
        return any((e, s.nf(n, e)) in L['first'] for e in range(L['h'] // s.E + 2))

    def accept(s, w, j, L, v, psi, rcm, took):
        n = s.key(w, j)
        n.update(
            v=v, psi=psi, rcm=rcm, cm=F('cm', F('own', C(0) if s.x == 'kappa_no_rcm' else rcm, n['pk']), psi, C(v))
        )
        if n['cm'] not in L['leaf']:
            return s.no('not a leaf')
        if s.spent(L, n) or s.once and n['cm'] in took:
            return s.no('spent or taken')
        n['born'] = L['leaf'][n['cm']]
        took.add(n['cm'])
        w.setdefault('held', []).append(n)
        return n

    # 'cms' = the commitments of the strings C hands back
    def take(s, w, a, L, o):
        try:
            pk, v, psi, rcm = un(o, 't', 6 if s.x == 'open_rho' and TAB[o][1] == 6 else 4)[:4]
            v = val(v)
            if a is not None and s.x == 'take_any_addr' and pk in w['keys']:
                a = pk
            if a is not None and (pk != a or a not in w['keys']):
                return s.no('other address')
            # the rest names its j
            return s.accept(w, w['keys'][a] if a is not None else pk, L, v, psi, rcm, w.setdefault('cms', set()))
        except Bad:
            return s.no('parse')

    def ask(s, w, L, n, rng, coin):
        if s.sync is not True:
            return s.no('not offered')
        if not isinstance(n, dict):
            k = F('decoy', w['vr'], C(n))
            n = dict(nk=k, ak=k, rcm=k, psi=k, pk=k)
        l = T(*[T(C(e), s.nf(n, e)) for e in rng])
        return l, (l,)

    def hear(s, w, L, st, y, coin):
        return T(C('-'), C(int(isinstance(st, tuple) and verify(y, T(C('absent'), st[0]))))), None

    # svc='roster': the optional session of the sync service (toy: 2, 4, .. lists; G = 1)
    def wake(s, w, L, coin):
        t = s.epl(L['h'] + 1) - 1
        N_ = [n for n in w.get('held', ()) if not s.spent(L, n)]
        z = w.get('z', min([(n['born'] + s.off) // s.E for n in N_] + [t - 1]))
        if s.sync != 'roster' or not 0 <= z < t:
            return []
        k = 2
        w['z'] = t
        while k < len(N_):
            k *= 2
        l = T(
            C((z, t)),
            S(
                [T(*[s.nf(n, e) for e in range(z, t)]) for n in N_]
                + [T(*[F('dec', w['vr'], C((i, e))) for e in range(z, t)]) for i in range(k - len(N_))]
            ),
        )
        return [('D', l, (l,))]

    # ---- Plan, Prove, A's own moves
    # info 0: none; 1: a section with no input; else its first input id
    def input_id(s, info):
        k = TAB[info]
        return C(0) if k[0] == 'c' and k[1] in (0, 1) else info

    # expiry 0 and a hidden last epoch
    def long(s, i):
        return s.exp == 'long' or s.exp == 'info' and isinstance(i, int) and i % 2 == 0

    # an expiry that info names
    def pubx(s, info):
        i = TAB[info][1]
        return i % 20 + 6 if isinstance(i, int) and 50 <= i < 100 and i % 3 == 0 else INF

    def layout(s, ws, L, I, U, v, wv, jc, r, info, ex, coin, c, co):
        """I notes, U outputs (pk, value, seed); returns the plan.  Device tests kept: one account, whole range, balance."""
        x = s.x
        id_ = s.input_id(info)
        n = len(I) + len(U)
        nc = -(-n // s.C)
        if n < 1:
            return s.no('n = 0')
        if not I and id_ == C(0):
            return s.no('no ground')
        if v and info == C(0):
            return s.no('v != 0 needs a section')
        if len({m['avk'] for m in I}) > 1:
            return s.no('two accounts')
        if len({m['cm'] for m in I}) < len(I) or any(s.spent(L, m) for m in I):
            return s.no('equal or spent')
        if any(not 0 <= o[1] <= s.VMAX for o in U) or not 0 <= wv <= s.VMAX or abs(v) > s.VMAX:
            return s.no('range')
        avk = I[0]['avk'] if I else F('avk', co('tmp'))
        free = [min(s.C, n - s.C * j) for j in range(nc)]
        A = []
        g = F('ground', id_) if id_ != C(0) else I[0]['cm']
        rho = F('rho', C(0) if x in ('pad_no_coin', 'tau_0') else co('tau'), g)
        acts = []
        for i, m in enumerate(I + U):
            if (
                s.cells == 'exact'
                and x not in ('inputs_first', 'plan_order')
                and not (i >= len(I) and m[0] == C(0) and s.W)
            ):
                j = choose(coin, free)
            # flat: the split is not shown; voids take what is left
            else:
                j = [k for k in range(nc) if free[k]][0]
            free[j] -= 1
            th = C(0) if x in ('bare_cell', 'theta_0') else co('theta', i)
            a = dict(cell=j, pos=coin('pos'), note=None)
            if i < len(I):
                a.update(note=m, al=F('sp', th, m['cm']), ak=m['ak'])
            else:
                psi = co('psi', i) if x == 'pad_raw' else F('pad', rho, C(i) if x in ('pad_no_coin', 's_0') else co('s', i))
                rcm = F('rcm', m[2], psi)
                if coin.adv and not s.W:
                    rcm = coin('rcm')
                k = F('own', C(0) if x == 'kappa_no_rcm' else rcm, m[0])
                k = coin('kappa') if 'kappa' in coin.over and 'kappa' not in coin.log else k
                coin.log.setdefault('kappa', k)
                cm = F('cm', k, psi, C(m[1]))
                a.update(cm=cm, psi=psi, rcm=rcm, al=F('out', th, cm), ak=F('ak', avk, co('beta', i)))
            acts.append(a)
        rc = F('rc', ws[0]['vr']) if x == 'fee_fixed' else co('rcf')
        kc = F('own', C(0) if x == 'kappa_no_rcm' else rc, coin.over.get('pkc') or s.key(ws[0], jc)['pk'])
        em = (L['h'] + s.off) // s.E + 2 if ex == 0 else INF
        for j in range(nc):
            m = [a for a in acts if a['cell'] == j]
            B = F('acts', S(T(a['pos'], a['al']) for a in m), F('fee', kc, C(wv)) if j == nc - 1 else C(0))
            A.append(
                F(
                    'cell',
                    F('hrk', C(0) if x == 'gamma_0' else co('gamma', j), S(a['ak'] for a in m)),
                    F('link', B, rho, co('sigma', j), C(em)),
                )
            )
            if x in ('bare_cell', 'cell_acts'):
                A[-1] = F('cell', S(a['al'] for a in m))
            if x == 'cell_rk':
                A[-1] = F('cell', un(A[-1], 'f')[0])
            if x == 'rk_shown':
                A[-1] = T(F('hrk', avk), A[-1])
        return dict(acts=acts, A=A, kc=kc, rc=rc, jc=jc, w=wv, em=em, head=(C(n), C(v), C(ex), T(id_, info)), last=None)

    def coins(s, w, coin, view):
        ck = F('ck', F('key', w['vr'], C(3)), C(0) if s.x == 'no_fresh' else coin('z'), view)
        return lambda l, i=0: coin(l) if coin.adv else F('co', ck, C((l, i)))

    def pay(s, ws, L, plan, v, f, r, info, memo, coin, k=None):
        I = [y for y in plan if isinstance(y, dict)]
        pos = [j for j, y in enumerate(plan) if not isinstance(y, dict)]
        if any(sort(plan[j][0]) not in ('F', 'c') for j in pos):
            return s.no('address is no word')
        if r < ws[0].setdefault('bd', max(0, L['h'] - 1) // s.E * s.E) and s.x == 'birthday':
            return s.no('anchor below the birthday')
        co = s.coins(
            ws[-1], coin, T(*[m['cm'] for m in I], *[T(plan[j][0], C(plan[j][1])) for j in pos], C((v, f)), info, memo)
        )
        i_ = TAB[info][1]
        ex = r + s.E - 1 if s.exp == 'short' else 0 if s.long(i_) else s.pubx(info)
        U = [(plan[j][0], plan[j][1], co('seed', j)) for j in pos]
        jc = F('jc', ws[0]['vr']) if s.x == 'fee_fixed' else co('jc')
        st = s.layout(
            ws, L, I, U, v, sum(m['v'] for m in I) - sum(o[1] for o in U) - v, jc, r, info, ex, coin, None, co
        )
        if not st:
            return None
        if s.x == 'plan_order':
            i_, o_ = iter(st['acts'][: len(I)]), iter(st['acts'][len(I) :])
            st['wire'] = [next(i_ if isinstance(y, dict) else o_) for y in plan]
        st['memo'] = memo
        st['O'] = {j: T(o[0], C(o[1]), a['psi'], a['rcm']) for j, o, a in zip(pos, U, st['acts'][len(I) :])}
        if s.x == 'open_rho':
            st['O'] = {j: T(*un(o, 't'), co('tau'), co('s', len(I) + pos.index(j))) for j, o in st['O'].items()}
        y = s.redo(ws, L, st, r, f, coin)
        return y and y + (st,)

    def prove_(s, L, st, l, f, coin):  # Prove at chain length l
        e = s.epl(l)
        I = [a for a in st['acts'] if a['note']]
        x = s.x
        if e > st['em']:
            return s.no('past the hidden last epoch')
        if not 0 <= f <= st['w']:
            return s.no('fee over feemax')
        for a in I:
            m = a['note']
            b = (m['born'] + s.off) // s.E
            if m['born'] >= l:
                return s.no('input above the anchor')
            if s.spent(L, m) or any((y, s.nf(m, y)) in L['F'] for y in range(b, e)):
                return s.no('spent')
        gap = lambda l_: sum(max(0, e - (a['note']['born'] + s.off) // s.E) for a in l_)
        if any(gap([a for a in I if s.W and not s.pl or a['cell'] == j]) > s.K for j in range(len(st['A']))):
            return s.no('ages over K')
        pr = lambda a: T(
            a['pos'],
            *(
                (s.nf(a['note'], e), s.nf(a['note'], e + 1))
                if a['note']
                else (a['cm'], coin('pad') if x == 'pad_redraw' else a['psi'])
            ),
        )
        mkc = (lambda y: T(*y)) if x == 'plan_order' else S
        W = st.get('wire', st['acts'])
        cl = (
            [mkc([pr(a) for a in W])]
            if s.cells == 'flat'
            else [mkc([pr(a) for a in W if a['cell'] == j]) for j in range(len(st['A']))]
        )
        chg = F('cm', st['kc'], C(0) if x == 'fee_fixed' else st['A'][-1], C(st['w'] - f))
        body = T(T(*st['head'], T(*st['A']), st['memo']), C(e), T(*cl), C(f), chg)
        return s.mk_stamp([body], l, coin, C(gap(I)) if x == 'age_class' else None)

    def redo(s, ws, L, st, r, f, coin):
        up = s.prove_(L, st, r + 1, f, coin)
        return up and (
            up,
            {
                **st['O'],
                'rest': (None, T(st['jc'], C(st['w'] - f), C(0) if s.x == 'fee_fixed' else st['A'][-1], st['rc'])),
            },
            None,
        )

    # ---- A: the box (keep, join, cut to single items, lift to any later anchor, re-prove), mints, crafted bodies
    def box(s, w, bodies, l, coin):
        got = {}
        for u in w.pool:
            if u and TAB[u][:2] == ('t', 4) and TAB[un(u, 't')[2]][0] == 'p':
                it, a = un(TAB[un(u, 't')[2]][2][0], 't')
                for i in un(it, 's'):
                    got[i] = min(got.get(i, INF), 0 if TAB[i][1] == 'S' else val(a))
        try:
            ok = all(got.get(i, INF) <= l for b in bodies for i in s.parse(b)['it'])
        except Bad:
            ok = False
        u = s.mk_stamp(bodies, l, coin) if ok else None
        w.show(u)
        w.pool.append(u or C(0))

    def body(s, w, j):
        try:
            b = un(un(w.pool[j], 't', 4)[0], 's', 1)[0]
            s.parse(b)
            return b
        except Bad:
            raise IndexError

    def x_lift(s, w, coin, j, r):
        s.box(w, [s.body(w, j)], r + 1, coin)

    # fields e, pairs, fee, change from upload j where bit set; bit 4: one cell; bit 5: memo
    def x_mix(s, w, coin, i, j, m):
        a, b = list(un(s.body(w, i), 't')), un(s.body(w, j), 't')
        for k in range(4):
            if m >> k & 1:
                a[k + 1] = b[k + 1]
        if m & 16:
            a[2] = T(un(b[2], 't')[0], *un(a[2], 't')[1:])
        if m & 32:
            a[0] = T(*un(a[0], 't')[:5], C(7) if i == j else un(b[0], 't')[5])
        s.box(w, [T(*a)], w.L['h'] + 1, coin)

    def x_mint(s, w, coin, to, v, same):  # same: the rcm of A's last mint again
        pk = w.ref(to)
        pk = un(pk, 't')[2] if s.W else pk
        rc = w.mem['rc'] if same else coin('rcm')
        w.mem['rc'] = rc
        i = coin('id')
        w.pool.append(T(i, F('own', rc, pk), C(v)))
        w.opens.append(T(pk, C(v), F('mint', i), rc))
        w.show(w.pool[-1])

    # A's bundle whose fee note goes to a seen address, proved at fees 0 and 1; input id i
    def x_fee(s, w, coin, to, i):
        coin.over = {'pkc': w.ref(to)}
        y = s.pay([w.aw], w.L, [(w.aaddr[0], 0, 0)], -2, 0, w.L['h'], C(i), C(0), coin)
        z = s.redo([w.aw], w.L, y[3], w.L['h'], 1, coin)
        for t in (y, z):
            w.pool.append(t[0])
            w.show(t[0])
            w.opens.append(T(w.ref(to), *un(t[1]['rest'][1], 't')[1:]))

    # alterations that the searches do not catch; searched in slack.out
    SLACK = 'mk_no_nk mk_no_rcm mk_no_ak theta_0 gamma_0 tau_0'.split()
    XFREE = ('mint', 'fee')
    PATHS = [(0, 0, 2, 0, 0, 1), (0, 0, 2, 0, 0, 2), (0, 0, 4), (0, 0, 0, 4, 0)]
    OPATH = [(2,), (3,)]
    LABELS = ['s', 'tau', 'rcm', 'kappa', 'psi']

    def rs(s, w):
        h = w.L['h']
        e = ep(h) * s.E
        return [h] + [x for x in (e, e - 1, e + s.lag) if 0 <= x < h]

    def adv(s, w):
        n, o, h = len(w.pool), len(w.opens), w.L['h']
        U = 'U' in w.level
        M = [
            [('x', 'mint', H(0), 2, x), ('block', (n,)), ('give', 0, O(o))]
            for x in range(1 + ('rc' in w.mem))
            if 'N' in w.level and not s.W
        ]
        if 'N' in w.level and not s.W:
            M += [
                [
                    ('x', 'fee', H(0), 200 + w.step),
                    ('block', (n + 1,)),
                    ('give', 0, O(o + 1)),
                    ('block', (n,)),
                    ('give', 0, O(o)),
                ],
                [('own', (), H(0), 1, (), 0, 5), ('block', (n,))],
            ]
        if n > 2 and U:
            M += [[('x', 'lift', n - 1, h), ('block', (n,))], [('x', 'mix', n - 1, n - 1, 32), ('block', (n,))]]
        if n > 3 and U:
            M += [[('x', 'mix', n - 1, n - 2, m), ('block', (n,))] for m in (3, 12, 16, 32)]
        return M

    def radv(s, w, R):
        n = len(w.pool)
        p = lambda: max(0, n - 1 - int(R.expovariate(0.7)))
        return R.choice(s.adv(w) + [[('x', 'mix', p(), p(), R.randrange(64))], [('x', 'lift', p(), R.choice(s.rs(w)))]])

    absent = property(lambda s: () if s.sync is True else ('ask',))

    # few moves, deep: twin gifts, drops, theft of a shown word, a changed memo, long waits
    def m_deep(w):
        from moves import pairs

        P = w.P
        h = P.rs(w)[0]
        n, o, c, k = len(w.pool), len(w.opens), len(w.owncoins), len(w.picked)
        age = getattr(P, 'AGE', [])
        N_ = 'N' in w.level
        U = 'U' in w.level
        M = [
            [
                ('own', (), H(0), 2 - c, tuple((l, 0) for l in ('psi', 'r' if P.W else 'rcm')) * (c > 0)),
                ('block', (n,)),
                ('give', 0, O(o)),
            ]
            + age
        ] * (c < 2 and N_) + [[('give', 0, O(o - 1))]] * (o > 0 and N_)
        Q = (
            [
                m
                for m in pairs(w, (A_, B_), [(1, 0)], [], [(0, 0, h, 0, 0)])
                if m[1][1] >= m[2][1] or m[1][1] == (IN(A_),)
            ]
            if not any(x[0] == 'g' for x in w.K[0])
            else pairs(w, (A_,), [(1, 0)], [], [(0, 0, h, 0, 0)])
        )
        M += (
            [[m] for m in Q]
            + [[m, ('block', (n,))] + age for m in Q[:4]]
            + U * [[m, ('x', 'mix', n, n, 32), ('block', (n + 1,))] for m in Q[:2]]
        )
        M += U * [
            [m, ('pick', -1, P.PATHS[1]), ('own', (), AD(0), 1, (('psi', K(k)),)), ('tick',), ('block', (n + 1,))]
            for m in Q[:1]
        ]
        R = [m for m in [('redo', w.nu - 1, h, 1)] if w.nu > 2 and w.allowed(m)]
        return (
            M
            + [[m] for m in R]
            + [[('wait', P.E)], [('wait', 2 * P.E)]]
            + [
                [m, ('own', (), H(0), 2, ()), ('block', (n,)), ('give', 3, O(o))]
                for m in (('addr', 0, 0), ('addr', 0, 1))
                if len(w.addrs) == 3 and N_ and w.allowed(m)
            ]
        )

    MENUS = {'deep': m_deep}
    PLANTS = '''mk_no_key mk_no_psi mk_no_note nf_no_epoch plan_order no_fresh pad_raw pad_no_coin kappa_no_rcm pad_redraw sig_no_txid sig_no_memo
    bare_cell rk_shown fee_fixed age_class open_rho wrap_names no_lift take_any_addr'''.split()
    HINT = dict(
        mk_no_key='sender',
        mk_no_psi='deep',
        pad_raw='deep',
        nf_no_epoch='deep',
        wrap_names='quiet',
        no_lift='quiet',
        sig_no_txid='deep',
        sig_no_memo='deep',
        take_any_addr='sender',
        lag='link',
        age='link',
        emax='quiet',
        base='quiet',
        cut='quiet',
        no_fresh='deep',
        pad_redraw='link',
        mk_no_note='link',
        rk_shown='link',
        fee_fixed='link',
    )

    def cases():
        P = lambda r, x, y, w=(0, 0), v=0, f=0, i=0: (
            'pay',
            (w[0], tuple(x), v, f, r, i, 0),
            (w[1], tuple(y), v, f, r, i, 0),
        )
        t = ('tick',)
        A, B, R, Y = map(IN, (A_, B_, R_, Y_))
        U = lambda d, u, r, x, i=0: ('qpay', d, u, (0, tuple(x), 0, 0, r, i, 0))
        Z = SL(H(0), 0)
        g = IN(('g', 0))
        gift = [('own', (), H(0), 1, ()), ('block', (2,)), ('give', 0, O(0))]
        L = [
            ('ground', {}, [P(4, [A], [Z])]),
            ('acct', {}, [P(4, [A, R], [A, Y])]),
            ('age', {}, [t, t, t, P(12, [A], [Y], (0, 1))]),
            ('age', {'C': 2}, [t, P(6, [A, R, Z], [A, Z, Z])]),
            ('emax', {'K': 9}, [U(0, 2, 4, [A]), t, U(1, 2, 6, [A]), t, t, ('redo', 2, 12, 0)]),
            ('lag', {'off': 0}, [P(4, [A], [A]), t, t, P(9, [A], [R])]),
            ('lag', {'off': 0}, [U(0, 2, 3, [A]), U(1, 2, 4, [A]), ('build', 'merge', ((2, 0),), ((2, 0),))]),
            ('lag', {'off': 0}, [P(3, [A, R], [A, Z]), ('redo', 2, 4, 0)]),
            ('lag', {'off': 0, 'svc': True}, [('ask', (A_, (0,)), (A_, (0,))), P(3, [A], [R])]),
            ('cut', {'cut': 2}, [U(0, 2, 3, [A]), U(1, 2, 4, [A]), ('build', 'block', ((2, 0),), ((2, 0),))]),
            ('base', {'exp': 'short'}, [U(0, 2, 3, [A]), U(1, 2, 4, [A]), ('redo', 2, 4, 0)]),
        ]
        out = [
            x
            for c, p, m in L
            for x in (
                (c, {'p': p, 'extra': 'all', 'minus': (c,)}, m, 'won'),
                (c + ' on', {'p': p, 'extra': 'all'}, m, 'refused'),
            )
        ]
        al = lambda n, p, m, r: (n, {'p': p, 'extra': 'all'}, m, r)
        twice = gift + [P(5, [g], [A]), ('block', (3,)), ('give', 0, O(0))]
        burn = [
            P(4, [A], [A]),
            ('pick', -1, (0, 0, 2, 0, 0, 2)),
            ('own', (), AD(0), 1, (('psi', K(0)),)),
            t,
            ('block', (3,)),
            t,
            P(9, [A], [R]),
        ]
        twin = gift + [
            P(5, [g], [A]),
            ('block', (3,)),
            ('own', (), H(0), 2, (('psi', 0), ('rcm', 0))),
            t,
            t,
            ('own', (), H(0), 2, (('psi', 0), ('rcm', 0))),
            ('block', (5,)),
            ('give', 0, O(2)),
        ]
        return out + [
            al('Accept as a bare predicate, Give twice', {'once': False}, twice, 'won'),
            al('Accept once a note', {}, twice, 'same'),
            al('burn by a stolen word', {}, burn, 'same'),
            al('plant pad_raw, burn', {'plant': 'pad_raw'}, burn, 'won'),
            al('twin coin', {}, twin, 'same'),
            al(
                'plant inputs_first, groups of 2',
                {'C': 2, 'plant': 'inputs_first'},
                [P(4, [A, R, OP(AD(0), 1)], [A, OP(AD(0), 1), Z])],
                'won',
            ),
            al('the same, shuffled', {'C': 2}, [P(4, [A, R, OP(AD(0), 1)], [A, OP(AD(0), 1), Z])], 'same'),
            al('roster: start names the oldest birth', {'svc': 'roster'}, [t, t, ('wake', 0, 1)], 'won'),
            al('roster: size', {'svc': 'roster'}, [t, t, ('qwake', 0, 0), ('qwake', 1, 1), t, ('wake', 0, 1)], 'won'),
            al('roster: woken before | not', {'svc': 'roster'}, [t, t, ('qwake', 0, 0), ('wake', 0, 0)], 'won'),
            al(
                'miner takes the first rival',
                {'plant': 'first_rival'},
                [P(4, [A], [A]), P(4, [A], [A]), ('build', 'block', ((2, 0), (3, 0)), ((3, 0), (2, 0)))],
                'won',
            ),
            al('birthday', {'plant': 'birthday'}, [t, ('wait', 1), P(5, [Z], [Z], (0, 2), -1, 0, 77)], 'won'),
            al('no birthday', {}, [t, ('wait', 1), P(5, [Z], [Z], (0, 2), -1, 0, 77)], 'same'),
            al(
                'payer is not the owner',
                {},
                [P(4, [A], [A], (0, 1)), ('block', (2,)), P(5, [IN((2, 0))], [IN((2, 0))])],
                'same',
            ),
            al(
                'one stamp over two epochs',
                {},
                [
                    P(4, [A], [R]),
                    t,
                    P(6, [B], [Y], (0, 1)),
                    ('build', 'block', ((2, 0), (3, 0)), ((3, 0), (2, 0))),
                    ('mine', 0),
                ],
                'same',
            ),
        ]

    CASES = cases()
