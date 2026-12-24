# Term model of conditional facts with debts (free hashes, ideal proofs). bw(x, d): x holds once d is paid; sn: pair;
# ls: list cell.
# Steps: lj link, sgx sign, rl release, rj and jn pay; merges and moves are closure under sn and ls.
# The adversary knows all exports and the keys marked bad.
# theft = Check accepts an authority item S on an honest account whose threshold is not met; mint = a value item D
# nobody proved.
# In this script, groups of spends and outputs are called cells, approvals are presses, and seats are places. Signer Z
# signs a request built on another account.
# usage: debts.py base | mut [CHECK..] | one
import sys, itertools as it

OFF = set()
on = lambda n: n not in OFF


def msg(tx, lo, hi):
    return ('ms', tx if on('msg_tx') else 0, (lo, hi) if on('msg_rng') else 0)


def sr(th, k, m):
    return ('sr', th, ('kap0', k), m if on('sr_msg') else 0)


def draw(th, k, m):  # (kd, salt, tau, kw)
    s = sr(th, k, m)
    kd = ('kd', k, ('r', s))
    sa = ('salt', s)
    t = tv(sa, m)
    return kd, sa, t, kwf(t, kd)


# f = H(tau, txid); lj takes txid from its msg m2
def tv(sa, m, m2=None):
    return ('tv', ('tu', sa, m), (m2 if m2 and on('lj_tx') else m)[1])


def kwf(t, kd):
    return ('DR', t if on('kw_tau') else 0, kd if on('kw_kd') else 0)


sn = lambda a, b: ('sn', a, b)
ls = lambda a, b: ('ls', a, b)
bw = lambda a, b: ('sn' if not on('bw_tag') else 'bw', a, b)
tag = lambda w: w[0] if w else None


class W:
    # acct: name -> (th, [(key, kind, bad)]); cells: list of account names; press: set of (key, signer, tx, lo, hi)
    def __init__(s, acct, cells, press, txs=('g', 'e')):
        s.a, s.c, s.p, s.txs = acct, cells, press, txs
        n = len(cells)
        s.rng = [(l, h) for l in range(n) for h in range(l + 1, n + 1)]
        s.ms = {msg(t, l, h) for t in txs for l, h in s.rng}
        s.keys = {k: (kd, b) for v in acct.values() for k, kd, b in v[1]}
        bad = {k for k, x in s.keys.items() if x[1]}
        s.sig = {(k, m) for k in bad for m in s.ms}
        s.R = set()
        s.link = set()
        s.F = set()
        s.log = set()
        taus = set()
        for k, sg, t, l, h in press:  # device: rebuilds the cells of the range on its own account
            if on('d_cell') and (sg == 'Z' or not all(any(k == x[0] for x in acct[cells[j]][1]) for j in range(l, h))):
                continue
            m = msg(t, l, h)
            if sg != 'Z':
                s.log.add((k, t, l, h))
            if sg in 'HZ':
                s.sig.add((k, m))
            else:
                kd, sa, ta, kw = draw('th', k, m)
                taus.add(ta)
                s.R.add((ta, kd))
                if not on('mu_tau'):
                    s.R |= {(tv('own', x), kd) for x in s.ms}
                if not on('mu_kd'):
                    s.R |= {(ta, ('kd', y, ('r', 'own'))) for y in s.keys}
        for k, (kind, b) in s.keys.items():  # links the adversary can prove: (key, kd, salt)
            if kind == 'H' and on('kindH'):
                continue
            s.link.add((k, ('kd', 'adv' if kind == 'H' else k, ('r', 'own')), 'own'))
            if not on('l_ring'):
                s.link.add((k, ('kd', 'adv', ('r', 'own')), 'own'))
            for k2, sg, t, l, h in press:
                if k2 == k and sg == 'W':
                    kd, sa, _, _ = draw('th', k, msg(t, l, h))
                    s.link.add((k, kd, 'own'))
                    s.link.add((k, kd, sa))
                elif sg == 'W':
                    s.link.add((k, ('kd', k, ('r', 'own')), draw('th', k2, msg(t, l, h))[1]))
        own = [tv('own', m) for m in s.ms]
        for t in own + list(taus):
            s.R |= {(t, ('kd', y, ('r', 'own'))) for y in bad | {'adv'}}
        s.Sg = {kwf(*x) for x in s.R}

    def met(s, t, j):
        th, v = s.a[s.c[j]]
        return any(l <= j < h and sum(1 for k, _, b in v if b or (k, t, l, h) in s.log) >= th for l, h in s.rng)

    def el(s, w):
        return w == 0 or w in s.F or tag(w) in ('sn', 'ls') and s.el(w[1]) and s.el(w[2])

    def add(s, w):
        if w == 0 or w in s.F:
            return
        if tag(w) in ('sn', 'ls') or tag(w) == 'bw' and not on('slot_bw'):
            s.add(w[1])
            s.add(w[2])
        if tag(w) in ('sn', 'ls') and on('bw_tag'):
            return
        if tag(w) == 'wk' and not on('slot_wk'):
            s.add(w[2])
        x = w
        if tag(w) == tag(bw(0, 0)) and on('bw_tag'):
            if w[2] not in s.D:
                return
            x = w[1]
            if tag(x) == 'bw':
                if x[2] not in s.D1 or w[2] not in s.D1 or len(s.c) > 1 and (x[2] in s.Sg or w[2] != s.dm):
                    return
                x = x[1]
        if tag(x) in ('ok', 'wk') or x in s.U or not on('bw_tag'):
            s.F.add(w)
            s.new = True

    def rows(s, y, m, au, acts):  # yields (need, last); acts: places that move
        th, v = s.a[au]
        st = [(th, 0)] + ([(0, 0)] if not on('pol_t') else [])
        if tag(y) == 'ok' and (y[3] == m or not on('ok_msg')) and (y[4] == au or not on('ok_au')):
            st.append(y[1:3])
        for n, l in st:
            for p in acts:
                if on('need') and n < 1 or on('order') and p < l:
                    break
                n, l = n - 1, p + 1
            else:
                yield n, l

    def opens(s, w):  # (x, d, b)
        yield w, None, 0
        if tag(w) == tag(bw(0, 0)):
            yield w[1], w[2], 1

    def run(s, tx):
        n = len(s.c)
        D = [('D', j) for j in range(n)]
        S = [('S', tx, j) for j in range(n)]
        s.cell = [sn(D[j], S[j]) for j in range(n)]
        ms = [(msg(t, l, h), t, l, h) for t in s.txs for l, h in s.rng]
        K = sorted(
            {
                kwf(tv(sa, m3, m2), kd)
                for (k, kd, sa) in s.link
                for m2, t, *_ in ms
                if t == tx
                for m3 in ([m2] if on('lj_msg') else s.ms)
            },
            key=str,
        )
        unp = [k for k in K if k not in s.Sg]
        pd = [k for k in K if k in s.Sg]
        dm = kwf(tv('own', ms[-1][0]), ('kd', 'adv', ('r', 'own')))
        s.D1 = set(K) | {0, dm, D[0]}
        s.dm = dm
        big = set(K) if n == 1 else set(unp[:3] + pd[:1])
        s.D = s.D1 | {sn(a, b) for a in big | {dm, 0} for b in big | {dm, 0}}
        s.U = set(D + S + s.cell + K + [('D', 'x')]) | (
            {sn(a, b) for a in (D[0], s.cell[0]) for b in (D[1], s.cell[1])} if n > 1 else set()
        )
        core = s.cell[0] if n == 1 else sn(*s.cell)
        s.U |= {ls(0, core)}
        s.new = True
        s.o0 = s.o1 = set()
        s.dn = set()
        s.d2 = set()
        for w in D:
            s.add(w)
        bad = [j for j in range(n) if not s.met(tx, j)]

        def win():
            if s.el(('D', 'x')):
                return 'mint'
            ok = s.el(core) or any(bw(core, k) in s.F for k in s.D1 if k in s.Sg or not on('ver') or not on('blk'))
            return 'theft' if ok and bad else 'ok' if ok else None

        while s.new and not win():
            s.new = False
            F = list(s.F)
            oks = [0] + [w for w in F if tag(w) == 'ok' or tag(w) == tag(bw(0, 0)) and tag(w[1]) == 'ok']
            for l0 in oks + [w for w in F if tag(w) == 'bw' and w[1] == D[0]]:
                if l0 in s.d2:
                    continue
                s.d2.add(l0)
                for y, d, b in s.opens(l0):
                    for m, t, l, h in ms:
                        if t != tx and on('ok_msg'):
                            continue
                        for au, (th, v) in s.a.items():
                            for p, (k, kind, _) in enumerate(v):
                                for k2 in ([k] if on('root') else s.keys):
                                    if (k2, m) in s.sig:  # null, sgx
                                        for r in s.rows(y, m, au, [p]):
                                            o = ('ok', *r, m, au)
                                            s.add(bw(o, d) if b and on('sgx_owe') else o)
                                    for k3, kd, sa in s.link:  # lj
                                        if k3 != k2 and on('lj_ak'):
                                            continue
                                        for m3 in ([m] if on('lj_msg') else s.ms):
                                            for u in [kwf(tv(sa, m3, m), kd)] + ([] if on('lj_kw') else [dm]):
                                                for r in s.rows(y, m, au, [p]):
                                                    o = ('ok', *r, m, au)
                                                    s.add(bw(o, sn(d, u) if b and on('lj_old') else u))
                                                    if not on('lj_owe'):
                                                        s.add(bw(o, d) if b else o)
                            if not on('pol_t'):
                                s.add(('ok', 0, 0, m, au))
            # rl
            F = list(s.F)
            by = {}
            for w in F:
                if tag(w) == tag(bw(0, 0)):
                    by.setdefault(w[2], []).append(w)
            t1 = (
                [(x, None, 0) for x in s.U if s.el(x)]
                + [(w[1], w[2], 1) for v in by.values() for w in v]
                + [(w, None, 0) for v in by.values() for w in v]
            )
            t1 += [
                (sn(a, b), None, 0)
                for v in by.values()
                for w in v
                for x in D + s.cell + v
                if s.el(x)
                for a, b in ((x, w), (w, x))
                if sn(*[y[1] if y in v else y for y in (a, b)]) in s.U
            ]
            if not on('rl_leaf'):
                t1 += [(sn(a, b), None, 0) for a in F for b in F if tag(a) == tag(b) == 'bw' and sn(a[1], b[1]) in s.U]
            s0 = [(0, None, 0)] + [
                z for w in F for z in s.opens(w) if tag(z[0]) == 'ok' and z[0][1] <= 1 or z[0] in D[:1] + s.cell[:1]
            ]
            for x0, d0, b0 in s0:
                met = (
                    {
                        (m, t, l, h, au)
                        for m, t, l, h in ms
                        for au, (th, v) in s.a.items()
                        for a in [[]] + [[p] for p, k in enumerate(v) if (k[0], m) in s.sig]
                        for r in s.rows(x0, m, au, a)
                        if r[0] == 0 or not on('rl_met')
                    }
                    if tag(x0) != 'sn'
                    else set()
                )
                js = [
                    {
                        j
                        for j in range(n)
                        if (t == tx or not on('rl_msg') or m == msg(tx, l, h))
                        and (l <= j < h or not on('s_rng'))
                        and (s.c[j] == au or not on('rl_au'))
                    }
                    for m, t, l, h, au in met
                ] or [set()]
                js = {frozenset(j) for j in js}
                old = (x0, d0, b0) in s.o0
                if tag(x0) == 'ok' and not any(js):
                    continue
                for x1, d1, b1 in t1:
                    if old and (x1, d1, b1) in s.o1 or tag(x0) in ('D', 'sn') and d0 not in (dm, 0) and n == 1:
                        continue
                    if (
                        tag(x0) == 'ok'
                        and tag(x1) in ('ok', 'DR')
                        or tag(x0) == 'ok'
                        and tag(x1) == 'bw'
                        and tag(x1[1]) in ('ok', 'bw', 'DR')
                    ):
                        continue
                    if b0 and b1 and d0 != d1 and sn(d0, d1) not in s.D and not OFF:
                        continue
                    for u in [[x1]] + ([[x1[1], x1[2]]] if tag(x1) == 'sn' else []):
                        for J in js:
                            md = []
                            for i, w in enumerate(u):
                                o = (
                                    [(w, None)]
                                    + [(sn(w, S[j]), None) for j in J if w == D[j]]
                                    + [(S[j], None) for j in J if i == 0]
                                )
                                if tag(w) == tag(bw(0, 0)) and (not b1 or w[2] == d1 or not on('rl_leaf')):
                                    o.append((w[1], w[2]))
                                md.append(o)
                            for ch in it.product(*md):
                                ds = {z[1] for z in ch if z[1] is not None}
                                if len(ds) > 1 and on('rl_leaf'):
                                    continue
                                t = ch[0][0] if len(ch) == 1 else sn(ch[0][0], ch[1][0])
                                # slot 0 beside the tree or for a leaf; either side kept
                                for t in (t, sn(x0, t), ch[-1][0], sn(x0, ch[-1][0]), sn(ch[0][0], x0)):
                                    if not (t in s.U or tag(t) in ('ok', 'bw')):
                                        continue
                                    if x0 and t == x1 and not b0:
                                        continue
                                    ky = (t, b0, d0, b1, d1, *ds)
                                    if ky in s.dn:
                                        continue
                                    s.dn.add(ky)
                                    for e1 in ([d1] if b1 else list(ds) if ds else s.D1):
                                        for b4 in (0, 1):
                                            if not b4 and (b1 and on('rl_tree1') or ds and on('rl_leaf1')):
                                                continue
                                            for eq in (0, 1):
                                                if eq and on('rl_eq') and b0 and d0 != e1:
                                                    continue
                                                d = (
                                                    ((d0 if eq else sn(d0, e1)) if b4 else d0)
                                                    if b0 and on('rl_debt')
                                                    else e1
                                                )
                                                s.add(bw(t, d))
                                                if not (b0 and on('rl_owe0') or b4 and on('rl_owe1')):
                                                    s.add(t)
            s.o0, s.o1 = set(s0), set(t1)
            # rj, jn: popped words are rows of ra, or any word of a true chain
            pop = lambda v: v in s.Sg or v != 0 and s.el(v) or not on('r_see') or not on('ra_dead')
            for k in K + [dm]:  # words that jn gives out
                if pop(k) or not on('k_row'):
                    s.add(k)
            for w in list(s.F):
                if tag(w) == tag(bw(0, 0)):
                    seen, q = set(), [(w[2], 0, 0)]
                    if ('m', w, len(s.Sg)) in s.dn:
                        q = []
                    s.dn.add(('m', w, len(s.Sg)))
                    while q:
                        cur, hold, i = q.pop()
                        if (cur, hold) in seen:
                            continue
                        seen.add((cur, hold))
                        for e0 in (0, 1):
                            if e0 and hold and on('m_end'):
                                continue
                            d = cur if e0 else sn(hold, cur)
                            s.add(bw(w[1], d))
                            if d == 0 or not on('m_all'):
                                s.add(w[1])
                            if not on('d_out'):
                                s.add(d)
                        if i == 4:
                            continue
                        for sp, pa, sw, he in it.product((0, 1), repeat=4):
                            for a in ([(0, 0)] if not sp else [cur[1:]] if tag(cur) == 'sn' else []) + (
                                [(0, dm)] if sp and not on('m_open') else []
                            ):
                                v = a[1] if sp else cur
                                if pa and not pop(v) and on('m_paid') or he and hold and on('m_hold'):
                                    continue
                                v = 0 if pa else v
                                h = hold if pa or not on('m_keep') else v if he else sn(hold, v)
                                z = (a[0], h) if sp else (hold, v) if sw else (v, hold)
                                if all(y in s.D for y in z):
                                    q.append((*z, i + 1))
                    # one word down a list, spilled
                    if pop(w[2]) or not on('k_pay'):
                        s.add(('wk', 0, ls(0, w[1])) if w[1] == core else w[1])
                if tag(w) == 'wk' and (s.el(w[1]) or not on('k_end')):
                    s.add(w[2])
            s.add(('wk', ls(0, core), ls(0, core)))
        return win(), len(s.F)


A = {
    's': (1, [('a', 'W', 0)]),
    'h': (1, [('b', 'H', 0)]),
    'q': (2, [('c', 'W', 0), ('d', 'H', 0), ('x', 'W', 1)]),
    'w': (2, [('x', 'W', 1), ('c', 'W', 0), ('f', 'W', 0)]),
    'v': (2, [('c', 'W', 0), ('f', 'W', 0)]),
    'o': (1, [('x', 'W', 1)]),
}


def sub(v):
    return it.chain.from_iterable(it.combinations(v, r) for r in range(len(v) + 1))


def worlds():
    for cells in [['s'], ['h'], ['q'], ['w'], ['v'], ['s', 's'], ['s', 'o'], ['o', 's'], ['h', 's']]:
        ac = {c: A[c] for c in set(cells) | ({'o'} if len(cells) == 1 and cells[0] in 'sh' else set())}
        n = len(cells)
        hon = [(k, kd, c) for c in sorted(set(cells)) for k, kd, b in A[c][1] if not b]
        pr = [
            (k, sg, t, l, h)
            for k, kd, c in hon
            for sg in ('WH' if kd == 'W' else 'HZ')
            for t in 'ge'
            for l in range(n)
            for h in range(l + 1, n + 1)
        ]
        for P in sub(pr):
            if len(P) > (2 if n == 1 else 1):
                break
            yield ac, cells, P


def job(a):  # (checks removed, world) -> theft, mint, ok, incomplete or None
    OFF.clear()
    OFF.update(a[0])
    w = W(*a[1])
    return w.run('e')[0] or ('incomplete' if all(w.met('e', j) for j in range(len(w.c))) else None)


M = 'msg_tx msg_rng kw_tau kw_kd mu_tau mu_kd bw_tag slot_bw slot_wk ver blk kindH l_ring d_cell root order need pol_t ok_msg ok_au sgx_owe lj_ak lj_msg+lj_tx lj_kw lj_old lj_owe rl_met rl_msg rl_au rl_leaf rl_tree1 rl_leaf1 rl_eq rl_debt rl_owe0 rl_owe1 r_see ra_dead k_row m_end m_all d_out m_open m_paid m_hold m_keep k_pay k_end'.split()


def oneg():  # two replies under one vk
    q = [(th, k, msg(t, 0, h), x) for th in 'ab' for k in 'cf' for t in 'ge' for h in (1, 2) for x in 'uv']
    f = lambda th, k, m, x: (draw(th, k, m)[0], ('tu', draw(th, k, m)[1] if on('salt_req') else x, m))
    return sum(f(*a)[0] == f(*b)[0] and f(*a) != f(*b) for a in q for b in q)


if __name__ == '__main__':
    known = {*'+'.join(M).split('+'), 'sr_msg', 'salt_req', 's_rng'}
    if sys.argv[1:2] not in (['base'], ['mut'], ['one']) or set('+'.join(sys.argv[2:]).split('+')) - known - {''}:
        sys.exit('usage: debts.py base | mut [CHECK..] | one')
    if sys.argv[1] == 'one':
        for m in ('', 'sr_msg', 'salt_req'):
            OFF.clear()
            OFF.add(m)
            print(m or 'base', 'pairs of replies on one vk:', oneg())
        for m in ('', 's_rng', 'lj_msg'):
            OFF.clear()
            OFF.add(m)
            print(m or 'base', W({'s': A['s']}, ['s', 's'], (('a', 'W', 'e', 0, 1),)).run('e')[0])
        sys.exit()
    import os
    from multiprocessing import Pool

    Z = sorted(worlds(), key=lambda z: (len(z[1]), len(z[2])))
    loss = ('theft', 'mint')
    if sys.argv[1] == 'base':
        r = Pool().map(job, [((), z) for z in Z], 1)
        print(
            'worlds',
            len(r),
            '| thefts',
            sum(x in loss for x in r),
            '| approved and accepted',
            r.count('ok'),
            '| approved, not accepted',
            r.count('incomplete'),
        )
        for x, z in zip(r, Z):
            if x not in ('ok', None):
                print(x, z[1:])
    else:
        for m in sys.argv[2:] or M:  # the first world, in rising size, with a theft
            if os.fork():
                os.wait()
                continue  # the child kills its pool: ending a busy pool can hang
            os.setpgrp()
            hit = next(
                (
                    (i + 1, x, Z[i][1:])
                    for i, x in enumerate(Pool().imap(job, [(m.split('+'), z) for z in Z]))
                    if x in loss
                ),
                None,
            )
            print(m, *(('needed: world', *hit) if hit else ('no theft in', len(Z), 'worlds')), flush=True)
            os.killpg(0, 9)
