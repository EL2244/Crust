"""Recursive design with in-band memos, as a wallet plug-in.  KEM abstract: ct = ideal key-private
ciphertext of K = F(ek, coin).  Toy dials (full size in brackets): E 8, lag 1, grid 2 (8), base 3 deep (10), expiry b + 6 (56), margin 1 (6), closers' grid 4 (16),
2 keys (8), feemax = c (4mu), 2 input notes (64), 2 cells (22), wait 2 blocks (10).
rmap 'anchor': r names the anchor, only r + 1 = b(tip) is served; 'tip': r names the chain held, the anchor is b(r)."""

from recursive import *


class RecursiveMemos(Recursive):
    VMAX, XV, W, inband, give_cell = 12, 1, True, True, True
    G, D1, X, MAR, MI, MC, WT = 2, 3, 6, 1, 2, 2, 2
    WAITS = (2, 4)
    AGE = [('wait', 4)]

    def __init__(
        s,
        plant=None,
        C=4,
        K=2,
        cells='flat',
        rmap='anchor',
        cap='min',
        wait=True,
        keys=2,
        off=1,
        MI=2,
        MC=2,
        resend=True,
        owed=False,
        plain=False,
        exact=False,
        dust=False,
        svc=False,
        ladder=False,
    ):
        # exact: strict fee cap, grids on game heights, one plan at a time, openings that show their place
        s.exact = exact
        s.dust = dust
        s.ladder = ladder
        cap = 'strict' if exact else cap
        Recursive.__init__(s, plant, C, 4 if plain else 8, 1, K, 'short', cells, True, 4, svc, off, exact)
        age = s.CL['age']
        s.rmap, s.cap, s.wait, s.g, s.MI, s.MC, s.branch = rmap, cap, wait, keys, MI, MC, True
        s.resend, s.owed = resend, owed
        s.STRICT = ()
        s.pl = plain  # the plain wallet
        if plain:
            s.STRICT = ('age',)
            s.MI = s.MC = INF
            s.wait = s.resend = False
            s.cut = 1
            s.E = 4
            s.cap = 'min'
        r = lambda t: s.b(t + 1) - 1 if rmap == 'anchor' and not plain else t
        s.START = [
            ('addr', 0, 0),
            ('addr', 0, 0),
            ('addr', 1, 1),
            ('wait', 4 + exact),
            both((0, (SL(H(0), 2), SL(H(1), 1)), -6, 0, r(4 + exact), 11, 3)),
            ('block', (0,)),
            ('tick',),
            both((1, (SL(H(2), 2),), -3, 0, r(8), 13, 3)),
            ('block', (1,)),
            ('wait', 4),
        ]

        # notes of value behind a handle: the rest is return note and fee note
        def parts(w, d, h):
            v = w.K[d][h][1]
            if h[0] == 'g' or h[1]:
                return int(v > 0)
            q = w.plan[d][h[0]]
            tot = total(w, d, q)
            wv = min(nc(w, d, q), tot)
            return (tot > wv) + (v - (tot - wv) > 0)

        total = lambda w, d, q: sum(w.K[d][h][1] for h in ins(q)) - sum(o[2] for o in outs(q)) - q[2]
        ni = lambda w, d, q: sum(parts(w, d, h) for h in ins(q))
        nc = lambda w, d, q: max(len(outs(q)), -(-(ni(w, d, q) + len(outs(q)) + 1) // C))
        base = lambda h: h[0][0] + 1 if rmap == 'anchor' else s.b(h[0][0] + 1)
        b_ = lambda w, d, u, r: base(w.hist(d, u) or [(r,)])
        held = lambda w, r: (w.L['h'] if rmap == 'anchor' else r) + 1

        def time(w, d, u, q, r, f):
            b = b_(w, d, u, r)
            first = u not in w.plan[d]
            return (
                0 < b <= held(w, r)
                and held(w, r) + s.MAR <= min(b + s.X, s.end(s.epl(b)))
                and u not in w.landed
                and s.input_id(w.ref(q[5])) not in w.L['ids']
                and (rmap != 'anchor' or r + 1 == (s.b(w.L['h'] + 1) if first else b))
            )

        live = lambda w, d, y: sorted(
            u
            for u, q in w.plan[d].items()
            if q[0] == y
            and w.srv[d][u][0]
            and time(w, d, u, q, w.vers[d][u][0][0] if rmap == 'anchor' else w.L['h'], 0)
        )

        def waits(w, d, u, q, r, f):
            if u in w.plan[d]:
                return True
            K_, P = w.K[d], {x: y for x, y in w.plan[d].items() if w.srv[d][x][0]}
            new = [x for x in P if (x, 0) in K_ and K_[(x, 0)][2] > w.L['h'] - s.WT]
            to = lambda p: {w.ref(o[1]) if o[0] == 'op' or o[1][0] == 'h' else o[1] for o in outs(p)}
            return not any(
                P[x][0] == q[0]
                and to(P[x]) & to(q)
                or any(P[y][0] == q[0] and (y, 0) not in K_ and set(ins(P[y])) & set(ins(P[x])) for y in P)
                for x in new
            )

        s.CL.update(
            {
                'payer': ('W', lambda w, d, u, q, r, f: all(w.K[d][h][0] == q[0] for h in ins(q))),
                'keys': ('G', lambda w, m: m[0] != 'addr' or all((a == m[1]) == (b == m[2]) for a, b in zip(*w.owner))),
                'pos': ('W', lambda w, d, u, q, r, f: all(w.K[d][h][1] > 0 for h in ins(q))),
                'maxin': ('W', lambda w, d, u, q, r, f: ni(w, d, q) <= s.MI and nc(w, d, q) <= s.MC),
                'age': (
                    'W',
                    lambda w, d, u, q, r, f: sum(
                        parts(w, d, h) * max(0, s.epl(b_(w, d, u, r)) - (w.K[d][h][2] + s.off) // s.E) for h in ins(q)
                    )
                    <= K,
                ),
                'cells': ('P', lambda w, d, u, q, h, how: (exact or how != 'none') and nc(w, d, q)),
                'one': (
                    'W',
                    lambda w, d, u, q, r, f: u in w.plan[d]
                    or all(
                        w.K[d][(x, 0)][2] <= w.L['h'] - s.WT if (x, 0) in w.K[d] else y[4] + s.X + 5 < w.L['h']
                        for x, y in w.plan[d].items()
                        if y[0] == q[0]
                    ),
                ),
                'fee': (
                    'W',
                    lambda w, d, u, q, r, f: f <= nc(w, d, q) and (cap == 'min' or total(w, d, q) >= nc(w, d, q)),
                ),
                'resend': (
                    'G',
                    lambda w, m: m[0] != 'wake'
                    or (
                        live(w, 0, m[1]) == live(w, 1, m[2])
                        if resend == 'same'
                        else not live(w, 0, m[1]) + live(w, 1, m[2])
                    ),
                ),
                'parts': ('N', lambda w, d, h: h[0] == 'd' or parts(w, d, h)),
                'time': ('W', time),
                'wait': ('W', waits),
                'base': ('P', lambda w, d, u, q, h, how: (exact or how != 'none') and base(h)),
                'deep': ('W', lambda w, d, u, q, r, f: all(w.K[d][h][2] < b_(w, d, u, r) for h in ins(q))),
                'lag': ('J', lambda w, d, u, q, h: {s.epl(base(h)), s.epl(base(h)) + 1}),
            }
        )
        s.ALL = (
            'ground payer keys pos maxin age cells parts fee time base'.split()
            + ['wait'] * wait
            + ['resend'] * bool(resend)
            + ['deep'] * (rmap == 'tip')
            + ['lag'] * (rmap == 'tip' or not off)
        )
        if exact:
            s.ALL[s.ALL.index('wait')] = 'one'
        if plain:
            s.ALL = ['ground', 'payer', 'keys', 'age']
            s.CL['age'] = age
            s.AGE = []
            s.WAITS = ()

    def b(s, l):
        return s.G * ((l - s.exact - s.D1) // s.G) + s.exact

    def rs(s, w):
        h = w.L['h']
        return (
            Recursive.rs(s, w)
            if s.pl
            else [s.b(h + 1) - 1, s.b(h + 1) - 3, h] if s.rmap == 'anchor' else [h, h - 2, h - 1]
        )

    def mka(s, j, pk, tau, ek):
        return T(j, F('tag', F('fp', j, pk, F('hr', ek, pk, tau))), pk, tau, ek)

    def addr(s, w, coin):
        ik = F('k', w['vr'], C(0))
        j = F('jpub', ik, coin('z'))
        pk = s.key(w, j)['pk']
        dk = F('dk', ik, C(choose(coin, s.g)) if s.g else j)
        a = s.mka(j, pk, F('tau', ik, j, pk), F('pub', dk))
        w['keys'][a] = (j, dk)
        return a

    def entry(s, a, v, tx, r, act, ovk, coin):
        j, _, pk, tau, ek = un(a, 't')
        hr = F('hr', ek, pk, tau)
        cm, p = act['cm'], act['pos']
        x = s.x
        kc = F('coin', ovk, F('fp', j, pk, hr), C(0) if x == 'kem_coin_no_cm' else T(cm, p))
        kc = coin('kem') if coin.adv else kc
        # premise off: a crafted key with a constant ct
        if x == 'ct_repeats' and TAB[TAB[ek][2][0]][0] == 'a':
            kc = C(0)
        K_ = F('K', ek, kc)
        ct = enc(ek, K_, kc, 1)
        ct = coin.over.get('ct', ct)
        coin.log.setdefault('ct', ct)
        h = F('hct', ct)
        k = F('kk', K_, ek, h)
        E_ = [
            mask(T(j, p), F('pad_place', k)),
            mask(r, F('pad_coin', k, cm)),
            mask(k, F('pad_out', ovk, C(0) if x == 'out_pad_no_h' else h)),
            mask(pk, F('pad_pk', cm if x == 'pk_pad_no_k' else k, cm)),
            mask(hr, F('pad_hr', ovk, h, cm)),
            mask(T(C(v), j, p), F('pad_value', r, h)),
            mask(C(tx), F('pad_text', h if x == 'text_pad_no_r' else r, h)),
            ct,
        ]
        return T(*E_, F('tag', ek) if x == 'enc_names_key' else C(0)), T(r, pk, hr, kc)

    def pay(s, ws, L, plan, v, f, r, info, memo, coin, k=None):
        w = ws[0]
        I = [m for y in plan if isinstance(y, dict) for m in y.get('parts', [y])]
        pos = [j for j, y in enumerate(plan) if not isinstance(y, dict)]
        x = s.x
        try:
            ad = [un(plan[j][0], 't', 5) for j in pos]
        except Bad:
            return s.no('bad address')
        if any(s.mka(a[0], *a[2:]) != plan[j][0] or TAB[a[4]][1] != 'pub' or a[2] == C(0) for j, a in zip(pos, ad)):
            return s.no('bad address')
        m = len(pos)
        c = max(m, -(-(len(I) + m + 1) // s.C))
        tot = sum(n['v'] for n in I) - sum(plan[j][1] for j in pos) - v
        wv = min(c, tot)
        l = L['h'] + 1
        if s.pl:
            c = max(k or 0, c)
            wv = tot
        if s.dust and I and not coin.adv:  # notes up to the fee cap fill void places
            D = [
                n
                for n in w['held']
                if 0 < n['v'] <= c and n['born'] <= r and not s.spent(L, n) and all(n['cm'] != y['cm'] for y in I)
            ][-1:]
            I += D
            tot += sum(n['v'] for n in D)
        b = l if coin.adv else r + 1 if s.rmap == 'anchor' else s.b(r + 1)
        fps = {plan[j][0] for j in pos}
        if not coin.adv:
            if any(n['avk'] != w['avk'] for n in I):
                return s.no('an input of another account')
            if len(I) > s.MI or c > s.MC:
                return s.no('too many inputs or cells')
            if tot < c and s.cap != 'min':
                return s.no('rest below feemax')
            if s.rmap == 'anchor' and b != s.b(l) and not s.pl:
                return s.no('r is not the default anchor')
            mined = {un(un(un(y, 't')[0], 't')[4], 't')[-1]: L['leaf'][un(y, 't')[4]] for y in L['bodies']}
            new = lambda t: t > L['h'] - s.WT
            if s.wait and any(
                (
                    new(mined[A]) and fps & t
                    if A in mined
                    else any(new(L['leaf'].get(s.nf(n, e), -9)) for n in N_ for e in range(l // s.E + 2))
                )
                for A, t, N_ in w.get('kept', ())
            ):
                return s.no('order waits')
            # no waiver
            if s.owed and any(
                A not in mined
                and (fps & t or l + s.MAR > bk + s.X)
                and l <= bk + s.X + 4
                and not {n['cm'] for n in N_} & {n['cm'] for n in I}
                for (A, t, N_), bk in zip(w.get('kept', ()), w.get('kb', ()))
            ):
                return s.no('an owed plan is not met')
        co = s.coins(w, coin, T(*[n['cm'] for n in I], *[T(plan[j][0], C(plan[j][1:])) for j in pos], C(v), info, C(b)))
        jc = co('jc')
        chg = F('k', w['vr'], C(2))
        ovk = F('k', w['vr'], C(1))
        R = [co('r', j) for j in pos]
        U = [(s.key(w, jc)['pk'], tot - wv, F('cseed', chg, jc, C(tot - wv)))]
        U += [
            (
                a[2],
                plan[j][1],
                F(
                    'seed',
                    y,
                    F('fp', a[0], a[2], F('hr', a[4], a[2], a[3])),
                    C(plan[j][1]),
                    C(plan[j][2]),
                    F('hr', a[4], a[2], a[3]),
                ),
            )
            for j, a, y in zip(pos, ad, R)
        ]
        U += [(C(0), 0, C(0) if x == 'void_seed_0' else co('void', i)) for i in range(s.C * c - len(I) - len(U))]
        st = s.layout(ws, L, I, U, v, wv, jc, r, info, s.pubx(info) if s.pl else b + s.X, coin, c, co)
        if not st:
            return None
        A = st['A'][-1]
        En = [
            s.entry(plan[j][0], plan[j][1], plan[j][2], y, a, ovk, coin)
            for j, y, a in zip(pos, R, st['acts'][len(I) + 1 :])
        ]
        fl = lambda a, i: C(0) if x == 'filler_0' else F('fill', co('f', (a, i)), A)
        pad = lambda i: F('pad_record', chg, C(i), C(0) if x == 'record_pad_no_A' else A)
        fill = [
            T(
                *[fl(a, i) for i in range(7)],
                enc(F('pub', fl(a, 7)), fl(a, 8), fl(a, 9), 1),
                F('tag', fl(a, 10)) if x == 'enc_names_key' else C(0),
            )
            for a in range(c - m)
        ]
        ent = [y[0] for y in En] + fill
        ent = [coin.over['entry']] + ent[1:] if 'entry' in coin.over else ent
        st.update(
            memo=T(
                mask(st['rc'], pad(0)),
                mask(T(C(wv), jc, C(tot - wv)), pad(1)),
                T(*ent) if x == 'cell_order' else S(ent),
            ),
            b=b,
            id=s.input_id(info),
            O={
                j: (
                    T(*un(y[1], 't')[:3], T(un(y[1], 't')[3], a['pos'], C((c, a['cell'] * (s.cells == 'exact')))))
                    if s.exact
                    else y[1]
                )
                for j, y, a in zip(pos, En, st['acts'][len(I) + 1 :])
            },
            cells={j: y[0] for j, y in zip(pos, En)},
        )
        y = s.redo(ws, L, st, r, f, coin)
        if y:
            w.setdefault('kept', []).append((A, fps, I))
            w.setdefault('kb', []).append(b)
        return y and y + (st,)

    def redo(s, ws, L, st, r, f, coin):
        b = st['b']
        l = (L['h'] if s.rmap == 'anchor' else r) + 1
        if s.pl:
            b = r + 1
        elif not coin.adv:
            if not 0 < b <= l or s.rmap == 'anchor' and r + 1 != b:
                return s.no('r is not the kept anchor')
            if l + s.MAR > min(b + s.X, s.end(s.epl(b))):
                return s.no('approval lapsed')
            # a fee rises only after a full block (toy: one with a body) since the last try
            last = ws[0].get('sent', {}).get(st['A'][-1])
            if s.ladder and last and f != last[3] and not (f == last[3] + 1 and max(L['leaf'].values()) > last[2]):
                return s.no('fee off the ladder')
            if st['id'] in L['ids'] or any(un(un(y, 't')[0], 't')[4] == T(*st['A']) for y in L['bodies']):
                return s.no('plan void')
        up = s.prove_(L, st, b, f, coin)
        up and ws[0].setdefault('sent', {}).update({st['A'][-1]: (st, up, L['h'], f)})
        rest = {'rest': (None, T(st['A'][-1]))}
        return up and (up, {**st['O'], **rest}, {**st['cells'], **rest})

    # from 4 blocks (toy: 1) after the last try a live form is resent
    def wake(s, w, L, coin):
        return [
            ('U', up, None)
            for st, up, t, f in list(w.get('sent', {}).values())
            if s.resend and L['h'] > t and s.redo([w], L, st, st['b'] - 1 if s.rmap == 'anchor' else L['h'], f, coin)
        ]

    def take(s, w, a, L, o):
        took = w.setdefault('cms', set())
        s.why = 'no entry opens'
        for y in L['bodies']:
            try:
                B = s.parse(y)
                m0, m1, ent = un(B['memo'], 't', 3)
                ent = TAB[ent][2]
                A = B['A'][-1]
                # the record: fee note on cm_chg, return note on a pair
                if a is None:
                    if o != T(A):
                        continue
                    chg = F('k', w['vr'], C(2))
                    pad = lambda i: F('pad_record', chg, C(i), C(0) if s.x == 'record_pad_no_A' else A)
                    wv, j, v = un(unmask(m1, pad(1)), 't', 3)
                    N_ = [s.accept(w, j, L, val(wv) - B['fee'], A, unmask(m0, pad(0)), took)] + [
                        s.accept(w, j, L, val(v), p[2], F('rcm', F('cseed', chg, j, v), p[2]), took) for p in B['prs']
                    ]
                    N_ = [n for n in N_[: 1 if s.pl else None] if n and (n['v'] > 0 or s.pl)]
                    return (
                        N_[0]
                        if s.pl
                        else dict(v=sum(n['v'] for n in N_), born=N_[0]['born'], parts=N_) if N_ else s.no('value 0')
                    )
                for z in ent:
                    e = un(z, 't', 9)
                    h = F('hct', e[7])
                    # a place, or the place that a Tell opens
                    if z != o and not (
                        TAB[o][:2] == ('t', 4) and TAB[e[5]][2][1:] == (F('pad_value', un(o, 't')[0], h),)
                    ):
                        continue
                    for a_ in (list(w['keys']) if s.x == 'take_any_addr' else [a]):
                        j, dk = w['keys'][a_]
                        _, _, pk, tau, ek = un(a_, 't')
                        K_ = dec(dk, e[7])
                        k = F('kk', K_ or C(0), ek, h)
                        jp = unmask(e[0], F('pad_place', k))
                        if K_ is None or TAB[jp][:2] != ('t', 2) or un(jp, 't')[0] != j:
                            continue
                        cm, psi = [p[1:] for p in B['prs'] if p[0] == un(jp, 't')[1]][0]
                        hr = F('hr', ek, pk, tau)
                        r = unmask(e[1], F('pad_coin', k, cm))
                        v, j2, p2 = un(unmask(e[5], F('pad_value', r, h)), 't', 3)
                        tx = unmask(e[6], F('pad_text', h if s.x == 'text_pad_no_r' else r, h))
                        if unmask(e[3], F('pad_pk', cm if s.x == 'pk_pad_no_k' else k, cm)) != pk or T(j2, p2) != jp:
                            continue
                        if val(v) == 0 and not s.pl:
                            return s.no('value 0')
                        n = s.accept(
                            w, j, L, val(v), psi, F('rcm', F('seed', r, F('fp', j, pk, hr), v, tx, hr), psi), took
                        )
                        if n:
                            return n
            except (Bad, IndexError):
                continue

    # an address string with parts of a seen one (bit set) and A's own
    def x_craft(s, w, coin, a, m):
        p = un(w.ref(a), 't')
        q = [coin('j'), 0, coin('pk'), coin('tau'), w.mem.setdefault('ek', F('pub', coin('dk')))]
        w.picked.append(s.mka(*[p[i] if m >> i & 1 else q[i] for i in (0, 2, 3, 4)]))
        w.show(w.picked[-1])

    XFREE = ('mint', 'craft')
    PATHS = Recursive.PATHS[:3] + [(0, 0, 0, 5, 2, 0), (0, 0, 0, 5, 2, 0, 7)]
    OPATH = [(0,), (3,), (3, 0)]
    LABELS = ['s', 'tau', 'r', 'kem', 'ct', 'entry', 'psi']

    def adv(s, w):
        k, n, r = len(w.picked), len(w.pool), s.rs(w)[0]
        q = lambda y, h: (y, (IN(h), OP(K(k), 1)), 0, 0, r, 0, 3)
        M = [
            [('x', 'craft', H(0), m), ('pay', q(0, x), q(*y)), ('block', (n,)), ('give', 0, O(len(w.opens)))]
            for m in (0, 16, 13, 28, 21)
            for x, y in ((A_, (0, A_)), (B_, (1, Y_)))
        ]
        return Recursive.adv(s, w) + [
            m for m in M if 'N' in w.level and not w.K[0][m[1][1][1][0][1]][3] and not w.K[1][m[1][2][1][0][1]][3]
        ]

    PLANTS = '''mk_no_key mk_no_note nf_no_epoch no_fresh pad_redraw sig_no_txid sig_no_memo wrap_names enc_names_key cell_order kem_coin_no_cm
out_pad_no_h pk_pad_no_k text_pad_no_r void_seed_0 filler_0 record_pad_no_A ct_repeats age_class bare_cell'''.split()
    HINT = dict(
        Recursive.HINT,
        cell_order='three',
        ct_repeats='sender',
        out_pad_no_h='sender',
        kem_coin_no_cm='link',
        record_pad_no_A='link',
        time='quiet',
        fee='quiet',
        wait='link',
        pos='shape',
        maxin='three',
        deep='link',
        keys='shape',
    )

    def cases():
        P = lambda r, x, y, w=(0, 0), v=0, f=0, i=0: (
            'pay',
            (w[0], tuple(x), v, f, r, i, 3),
            (w[1], tuple(y), v, f, r, i, 3),
        )
        t = ('tick',)
        A, B, R, Y = map(IN, (A_, B_, R_, Y_))
        U = lambda d, u, r, x, f=0: ('qpay', d, u, (0, tuple(x), 0, f, r, 0, 3))
        Z = SL(H(0), 0)
        Z2 = SL(H(2), 0)
        w = lambda k: ('wait', k)
        bd = lambda k: ('build', k, ((2, 0),), ((2, 0),))
        tip = {'rmap': 'tip'}
        L = [
            ('ground', {}, [P(9, [A], [Z])]),
            ('payer', {}, [P(9, [A], [A], (0, 1))]),
            ('keys', {}, [('addr', 0, 2)]),
            ('pos', {}, [P(9, [A, Z], [A, Z]), ('block', (2,)), w(4), P(15, [IN((2, 2))], [B])]),
            ('maxin', {'K': 9}, [P(9, [A, B], [A, R])]),
            ('parts', {}, [P(9, [R], [A]), P(9, [R], [A])]),
            ('age', {}, [t, t, w(4), P(25, [A], [Y], (0, 1))]),
            ('age', {}, [t, w(4), P(17, [A], [R])]),
            ('cells', {}, [P(9, [A, B, Z], [A, Z, Z])]),
            ('cells', {'MI': 4, 'K': 9}, [P(9, [A, B, Z], [A, R, Z])]),
            ('fee', {}, [U(0, 2, 9, [A], 2), U(1, 2, 9, [A]), ('redo', 2, 9, 0)]),
            ('fee', {'cap': 'strict'}, [P(9, [A, SL(H(0), 2)], [A, Z])]),
            ('time', {}, [U(0, 2, 8, [A]), U(1, 2, 9, [A]), bd('none')]),
            ('time', {}, [U(0, 2, 9, [A]), w(1), U(1, 2, 9, [A]), bd('block')]),
            ('base', {}, [U(0, 2, 9, [A]), w(1), U(1, 2, 11, [A]), bd('block')]),
            ('base', tip, [U(0, 2, 13, [A]), w(1), U(1, 2, 14, [A]), ('redo', 2, 14, 0)]),
            ('wait', {}, [P(9, [A, Z], [A, Z]), ('block', (2,)), P(11, [B, Z], [B, Z2])]),
            ('wait', {}, [U(0, 2, 9, [A]), P(9, [A], [A]), ('block', (2,)), P(11, [B], [B])]),
            ('deep', tip, [P(13, [A], [A]), ('block', (2,)), P(14, [IN((2, 0))], [B])]),
            ('lag', dict(tip, K=9), [P(13, [A], [A]), t, t, P(24, [A], [B])]),
            ('resend', {'resend': True}, [P(9, [A], [A]), w(1), ('wake', 0, 1)]),
            ('resend', {'resend': True}, [U(0, 2, 9, [A]), w(1), ('wake', 0, 0)]),
        ]
        out = [
            x
            for c, p, m in L
            for x in (
                (c, {'p': p, 'extra': 'all', 'minus': (c,)}, m, 'won'),
                (c + ' on', {'p': p, 'extra': 'all', 'weak': True}, m, 'refused'),
            )
        ]
        al = lambda n, p, m, r: (n, {'p': p, 'extra': 'all'}, m, r)
        k0 = OP(K(0), 1)
        cr = [('x', 'craft', H(0), 0), P(9, [A, k0], [A, k0]), P(9, [B, k0], [Y, k0], (0, 1))]
        sm = {'resend': 'same'}
        out += [
            al(
                "resend clause 'same live payments': seen, both woken",
                sm,
                [P(9, [A], [Y], (0, 1)), w(1), ('wake', 0, 1)],
                'same',
            ),
            al(
                "resend 'same': unseen halves escape J",
                sm,
                [P(9, [A], [A]), U(0, 3, 9, [A]), U(1, 3, 9, [B]), w(1), ('wake', 0, 0)],
                'won',
            ),
            al(
                "resend 'same': an unseen Wake resets the timer",
                sm,
                [P(9, [A], [A]), w(1), ('qwake', 0, 0), ('wake', 0, 0)],
                'won',
            ),
            al("resend 'same': unseen bump", sm, [P(9, [A], [A]), ('qredo', 0, 2, 9, 1), w(1), ('wake', 0, 0)], 'won'),
        ]
        mm = [P(9, [A], [A]), ('x', 'mix', 2, 2, 32), ('block', (3,)), w(16), P(27, [A], [B])]
        ow = [U(0, 2, 9, [A]), w(3), P(13, [B], [B])]
        out += [al('memo changed by A', {'K': 9}, mm[:3] + [w(1)] + mm[3:], 'same')] + [
            al('plant ' + y, {'K': 9, 'plant': y}, mm, 'won') for y in ('sig_no_txid', 'sig_no_memo')
        ]
        g0 = IN(('g', 0))
        du = [
            ('own', (), H(0), 1, ()),
            ('block', (2,)),
            ('give', 0, O(0)),
            w(4),
            P(15, [A], [Y], (0, 1)),
            ('block', (3,)),
            w(17),
            P(33, [g0], [g0]),
        ]
        out += [
            al('inputs as named', {'K': 9}, du, 'same'),
            al('dust fills void places', {'K': 9, 'dust': True}, du, 'won'),
        ]
        la = [w(1), U(0, 2, 11, [A]), ('own', (), AD(0), 1, ()), ('block', (2,)), U(1, 2, 11, [A]), ('redo', 2, 11, 1)]
        out += [al('fee as named', {}, la, 'same'), al('fee ladder', {'ladder': True}, la, 'won')]
        pl = {'plain': True, 'K': 9}
        m2 = [P(13, [A], [A]), ('x', 'mix', 2, 2, 32), ('block', (3,)), w(8), P(21, [A], [B])]
        nf = [P(13, [A, Z], [A, Z]), P(13, [A, Z], [A, Z2])]
        out += [
            al('plain wallet, plant ' + str(y), dict(pl, plant=y), z, 'won' if y else 'same')
            for y, z in (('sig_no_txid', m2), ('sig_no_memo', m2), (None, m2), ('no_fresh', nf), (None, nf))
        ]
        out += [al('owed plan, user waives', {}, ow, 'same'), al('owed plan, no waiver', {'owed': True}, ow, 'won')]
        return out + [
            al('own key an address: Addr is free', {'keys': 0}, [('addr', 0, 0)], 'same'),
            (
                'own key an address, clause deleted',
                {'p': {'keys': 0}, 'extra': 'all', 'minus': ('keys',)},
                [('addr', 0, 2), ('addr', 0, 1)],
                'same',
            ),
            al('crafted key, ct fresh', {}, cr, 'same'),
            al('crafted key, ct repeats (premise off)', {'plant': 'ct_repeats'}, cr, 'won'),
            al(
                'exact split into two cells',
                {'cells': 'exact'},
                [P(9, [A, OP(AD(0), 1), Z], [Y, Z2, OP(AD(0), 1)], (0, 1)), ('redo', 2, 9, 1), P(9, [A], [Y], (0, 1))],
                'same',
            ),
        ]

    CASES = cases()
