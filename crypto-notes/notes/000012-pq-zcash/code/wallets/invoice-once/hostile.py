# Random plays of a whole wallet against hostile hosts. Usage: hostile.py full RUNS | mutants RUNS
import sys, os, random, collections, multiprocessing
from wallet import *


class Alarm(Exception):
    pass


# fmt: off
LIES = [
    'class', 'hide', 'bit', 'ordinary', 'key', 'r', 'payee', 'payer', 'rho', 'feenote', 'change', 'z', 'account',
    'request', 'extra', 'cap',
]
# fmt: on
V = 10


def fund(A, n, v):
    b, ak, nk = A.keys(Idx(1, 0, 0))
    return [(A, In('spend', ak, nk, v, H('gen', A.name, t), 0, 0, rcm=t), b) for t in range(n)]


def play(off, seed):
    rnd, R = random.Random(seed), Rules(off, E=4)
    A0, A1, S, X, B, T_, M = Acct('A0'), Acct('A1'), Acct('S', False), Acct('X', False), Acct('B'), Acct('T'), Acct('M')
    # S is shared and safe; X is shared, enrolled, and run by its corrupt members
    user = [A0, A1, S]
    gen = fund(A0, 3, 20) + fund(A1, 2, 20) + fund(S, 2, 20) + fund(T_, 2, 20)
    gen = [(A, i._replace(pos=p), b) for p, (A, i, b) in enumerate(gen)]
    C = Chain(R, gen)
    deep = rnd.random() < 0.3
    m = rnd.randrange(2)
    finite = rnd.random() < 0.5
    for _ in range(FIN + 2):
        C.mine([])
    fresh = lambda: rnd.getrandbits(64) + 1
    coins, pend, runs, checked, stats = [('A0', 20, 0), ('A1', 20, 1)], [], {}, [], collections.Counter()
    held = {}  # the request that the user holds for each debt

    def issue(debt):
        h0 = C.h - FIN - 1 if 'P1 h0' not in off else C.h
        args = (h0, C.h + 2 if finite else 99, m, 0 if 'P1 n' in off else fresh(), V, 'order')
        Q = B.request(*args)
        # the payee's host swaps the address
        if rnd.random() < 0.2 and 'P2' in off:
            Q = M.request(*args)
        held[debt] = Q

    issue(0)
    issue(1)
    plain_first = None if deep else rnd.choice([None, None, 1])

    def offer(Y, lines, signer, who=None):
        tx = R.tx(Y)
        C.sigs |= {(Y.avk, tx)} | ({(Y.tid, tx)} if Y.tid else set())
        pend.append(Y)
        for l, (k, psi, v) in zip(lines, R.made(Y)):
            if l.kind == 'req':
                a = a_of(l.x, l.addr.idx, l.addr.pk, hr_of(l.addr), l.v, l.text)
                j = H('j', a, l.addr.pk)
                mu = [H('mu', e.ct) for e in Y.memo[1:]]
                for z in [psi, l.z] + [H('z', H('x', u, psi)) for u in mu]:
                    if k == kt(j, win_of(l.x), z):
                        C.open[cm_of(k, psi, v)] = ((j, win_of(l.x), v), z, psi)
        if who:
            runs[tx] = who

    def pay(A, meant, lie, accts, debt):
        "one approval; meant is the line that the user intends"
        coin, acct, lines, cap, z = 0, A, [meant], CAP, fresh()
        have = [x for x in read(R, C, accts)[0] if x.acct is A]
        rnd.shuffle(have)
        ins = list({R.mk(x.i): (x.i, x.beta) for x in have[:2]}.values())
        if A.single and A is not T_ and (lie == 'account' or rnd.random() < 0.15):
            coin, ins = coins[user.index(A)], []
        Q = Req(meant.addr, meant.v, meant.text, meant.x)
        evil = M.request(0, 99, m, 1, 3, 'x')
        if lie == 'hide':
            lines.append(req_line(evil)._replace(hide=1))
        if lie == 'extra':
            lines.append(Line('plain', M.addr(Idx(0, 0, 0)), 3, '', fresh()))
        if lie == 'cap':
            cap = 6
        if meant.kind == 'req':
            if lie == 'bit':
                lines = [Line('plain', meant.addr, V, meant.text, fresh())]
            if lie == 'ordinary':
                lines = [Line('plain', B.addr(Idx(0, 0, 0)), V, meant.text, fresh())]
            if lie == 'key':
                lines = [meant._replace(pk0=M.pk(Idx(1, 0, 0)), r=0)]
            if lie == 'r':
                lines = [meant._replace(r=fresh())]
            if lie == 'z' and m:
                lines = [meant._replace(z=fresh())]
            if lie == 'request':
                lines = [meant._replace(x=meant.x._replace(n=fresh()))]
            if lie == 'account' and coin:
                acct = X
        Y, lines = build(R, acct, ins, lines, C.h, z, coin, cap, H('one-time', z) if coin else None)
        rho, o = R.rho(Y), list(Y.outs)
        ent = [output(acct, l, rho, p, o[p].s)[1] for p, l in enumerate(lines[:-1])]
        if lie == 'class' and meant.kind == 'req':
            o[0] = o[0]._replace(k=own(0, M.pk(0)))
        if lie == 'change':
            o[-1] = o[-1]._replace(k=own(0, M.pk(0)))
        if lie == 'feenote':
            Y = Y._replace(note=Y.note._replace(k=own(0, M.pk(0))))
        Y = seal(
            R, acct, Y._replace(outs=tuple(o)), ent, fresh() if lie == 'rho' and 'D5 fee' not in off else rho, lines[-1]
        )
        # the fee note follows the false value, so that only D5's test on groups objects
        if lie == 'rho':
            r0 = fresh()
            Y = seal(
                R,
                acct,
                Y._replace(note=Y.note._replace(k=own(H('frcm', acct.chg, r0), acct.pk(lines[-1].x)))),
                ent,
                r0,
                lines[-1],
            )
        if lie in ('payee', 'payer'):
            e = Y.memo[1]
            Y = Y._replace(
                memo=(Y.memo[0], e._replace(**{'wid' if lie == 'payee' else 'wmu': mask(0, 0)}), *Y.memo[2:])
            )
        shown = device(R, acct, Y, lines)
        want = (
            ('req', fq_of(Q), V)
            if meant.kind == 'req'
            else ('plain', fp_of(meant.addr.idx, meant.addr.pk, hr_of(meant.addr)), V)
        )
        R.need('U1 pages', len(shown) == 1)
        R.need('U1 cap', cap <= CAP)
        R.need('U1 account', acct in accts)
        R.need('U2 plain', shown[0][0] == want[0])
        R.need('U1 fq', shown[0] == want or shown[0][0] != want[0])
        offer(Y, lines, acct, A)
        stats['approved'] += 1
        if lines[0].kind == 'req':
            checked.append((cm_of(*R.made(Y)[0]), A, Q, debt))
        return Y

    def plant():
        "Mallory, who has the user's viewing keys and coins of her own, posts a leaf"
        Q = held[rnd.randrange(2)]
        l = req_line(Q)
        how = rnd.choice(['junk', 'own', 'garble', 'less', 'cm', 'mode', 'honest'])
        acct = A0 if how in ('own', 'garble') else M
        if how == 'junk':
            l = l._replace(z=fresh())
        if how == 'own':
            l = l._replace(pk0=M.pk(0))
        if how == 'less':
            l = l._replace(v=1)
        Y, lines = build(R, acct, [], [l], C.h, fresh(), ('M', 20, fresh()), 0, M.avk)
        rho = R.rho(Y)
        o, e = output(acct, l, rho, 0, 0)
        if how in ('cm', 'mode'):  # an entry for a leaf that is not in the class
            psi = H('pad', rho, o.s)
            f = e(0)
            mu = H('mu', f.ct)
            xi = H('x', mu, psi)
            j = H('j', a_of(Q.id, Q.addr.idx, Q.addr.pk, hr_of(Q.addr), V, Q.text), Q.addr.pk)
            k = own(0, M.pk(0)) if how == 'cm' else kt(j, win_of(Q.id), psi if m else H('z', xi))
            cm = cm_of(k, psi, V)
            key = (xi if m else H('y', Q.id, Q.addr.pk)) if how == 'cm' else (H('y', Q.id, Q.addr.pk) if m else xi)
            e = lambda cell: f._replace(
                wid=mask(H(1, mu, cm), Q.id), wpk=mask(H(3, mu, cm), Q.addr.pk), box=mask(H(5, key, f.ct), (V, Q.text))
            )
            Y = Y._replace(outs=(o._replace(k=k), Y.outs[1]))
        if how == 'garble':  # opens for the account's outgoing key only
            f = e(0)
            mu = H('mu', f.ct)
            ct = (0, fresh())
            cm = cm_of(o.k, H('pad', rho, o.s), V)
            key = H('x', mu, H('pad', rho, o.s)) if m else H('y', Q.id, Q.addr.pk)
            e = lambda cell: f._replace(
                ct=ct,
                wmu=mask(H(2, acct.ovk, ct, cell), mu),
                whr=mask(H(4, acct.ovk, ct, cm), hr_of(Q.addr)),
                box=mask(H(5, key, ct), (V, Q.text)),
            )
        offer(seal(R, acct, Y, [e], rho, lines[-1]), lines, M)

    booked = set()
    for step in range(30):
        act = rnd.choices(
            ['try', 'mine', 'fork', 'claim', 'sweep', 'plant', 'stranger', 'reissue'], [6, 6, 1.5, 1, 1.5, 1, 1, 1.5]
        )[0]
        try:
            if step == 0 and plain_first:
                plain_first = pay(A0, Line('plain', B.addr(Idx(0, 0, 0)), V, 'order', fresh()), None, user, 1)
            elif act == 'try':
                d = rnd.randrange(2)
                if d == 1 and plain_first:
                    mined = any(R.tx(Y) == R.tx(plain_first) for _, Y in C.mined())
                    R.need('base', not mined)
                    R.need('U2 wait', plain_first.exp + FIN < C.h)
                pay(rnd.choice(user), req_line(held[d]), rnd.choice(LIES + [None] * 12), user, d)
            elif act == 'stranger':
                pay(T_, req_line(held[0]), None, [T_], 0)
            elif act in ('claim', 'sweep'):
                A = B if act == 'claim' else rnd.choice(user)
                x = rnd.choice(
                    [x for x in read(R, C, [B] if A is B else user)[0] if x.acct is A and x.i.kind != 'spend'] or [None]
                )
                if x:
                    Y, lines = build(R, A, [(x.i, x.beta)], [], C.h, fresh())
                    device(R, A, Y, lines)
                    offer(Y, lines, A, A)
            elif act == 'plant':
                plant()
            elif act == 'fork':
                C.fork(rnd.randrange(1, 12) if deep else min(rnd.randrange(1, FIN + 1), C.h - top + FIN) if step else 0)
            elif act == 'reissue' and finite and not deep:
                d = rnd.randrange(2)
                Q = held[d]
                R.need('P7 final', Q.id.h1 + FIN < C.h)
                R.need('base', Q.id.h1 < C.h)
                R.need(
                    'P7 unpaid', not any(good(c[1], t.ht) and c[1] == win_of(Q.id) for _, _, c, t in read(R, C, [B])[3])
                )
                issue(d)
                stats['reissued'] += 1
            else:
                Ys = [Y for Y in pend if rnd.random() < 0.5]
                rnd.shuffle(Ys)
                S_, ok = C.S, []
                for Y in Ys:
                    Y = C.prove(Y, S_, rnd.randint(0, Y.note.cap))
                    try:
                        S_ = R.apply(S_, Y, C.sigs)
                        ok.append(Y)
                    except Refuse:
                        pass
                C.mine(ok)
        except Refuse:
            pass
        top = max(C.h, top) if step else C.h
        if not deep:  # books and rows, once written, are believed
            credit = read(R, C, [B])[2]
            if len(set(credit)) < len(credit):
                raise Alarm('credited twice')
            booked |= {('credit', x, v) for x, _, v in credit} | {('row', x, V) for x in read(R, C, user)[1]}
    for _ in range(LIFE + FIN + 1):
        C.mine([])
    # settle: every honest party scans, the payee sends hints, and all that is counted is spent
    mined = C.mined()
    at = {cm: ht for cm, ht in C.S.leaves}
    bhave, _, credit, opens = read(R, C, [B])
    hints = [(c, t) for _, _, c, t in opens] if m else []

    def worth(accts, hints=(), since=0):
        try:
            return redeem(R, C, read(R, C, accts, hints, since)[0])
        except Refuse:
            raise Alarm('counted but not spendable')

    def outlay(accts, start, hints=()):
        ys = [Y for _, Y in mined if runs.get(R.tx(Y)) in accts]
        return start + sum(Y.tid[1] for Y in ys if Y.tid) - worth(accts, hints) - sum(min(Y.fee, CAP) for Y in ys)

    worth([B], since=rnd.randrange(C.h))  # a payee that starts to scan late
    live = [(A, Q, d) for cm, A, Q, d in checked if cm in at]
    debts = {d for A, Q, d in live if A in user}
    if plain_first and any(R.tx(Y) == R.tx(plain_first) for _, Y in mined):
        debts.add(1)
    if outlay(user, 140) > V * len(debts):
        raise Alarm('user paid more than once, net')
    paid = {d for cm, A, Q, d in checked if cm in at and good(win_of(Q.id), at[cm])}
    got = worth([B]) + sum(Y.fee for _, Y in mined if runs.get(R.tx(Y)) is B)
    if got < V * len(paid):
        raise Alarm('payee short')
    if outlay(user, 140, hints) + outlay([T_], 40, hints) > got:
        raise Alarm('honest value stuck')
    if not deep:
        if any(cm in at and at[cm] < Q.id.h0 for cm, _, Q, _ in checked):
            raise Alarm('try below its window')
        for kind, x, v in booked:
            if v != V or (x, 'order', V) not in credit:
                raise Alarm(kind + ' without a payment')
        claimable = {(x.i.win, x.i.a) for x in bhave if x.i.kind == 'claim'} | {
            (i.win, i.a) for _, Y in mined for i in Y.ins if i.kind == 'claim'
        }
        if len(claimable) < len(set(credit)):
            raise Alarm('credit without a payment')
    stats['tries mined'] += len(live)
    stats['runs with a repeat'] += (
        max(collections.Counter(fq_of(Q) for A, Q, _ in live if A in user).values(), default=0) > 1
    )
    stats['refunds mined'] += sum(i.kind == 'refund' for _, Y in mined for i in Y.ins)
    stats['claims mined'] += sum(i.kind == 'claim' for _, Y in mined for i in Y.ins)
    return stats


# fmt: off
RULES = [
    'D1', 'D2 class', 'D2 bit', 'D3 key', 'D3 r', 'D4 payee', 'D4 payer', 'D5 rho', 'D5 fee', 'D6', 'D8', 'D10',
    'U1 fq', 'U1 pages', 'U1 cap', 'U1 account', 'U2 plain', 'U2 wait', 'P1 n', 'P1 h0', 'P2', 'P3 cm', 'P3 mode',
    'P4 tag', 'P4 once', 'P4 h0', 'P5 good', 'P5 final', 'P5 once', 'P7 final', 'P7 unpaid', 'R1 record', 'R1 own',
    'R2 pool', 'R2 scan', 'R3 unspent', 'R4 good', 'R4 final', 'R4 own', 'D8+U1 account',
]
# fmt: on


def main(play, RULES):
    global one, mutant
    runs = int(sys.argv[2])

    def one(seed):
        try:
            return play((), seed) + collections.Counter(runs=1)
        except Alarm as a:
            return collections.Counter(
                {'runs': 1, f'alarm: {a}': 1, **({f'seed {seed}': 1} if os.environ.get('SEEDS') else {})}
            )

    def mutant(name):
        for seed in range(runs):
            try:
                play(name.split('+'), seed)
            except Alarm as a:
                return f'{name:16} {a} (run {seed + 1})'
        return f'{name:16} -'

    with multiprocessing.get_context('fork').Pool(int(os.environ.get('JOBS', 4)), maxtasksperchild=20) as P:
        if sys.argv[1] == 'full':
            for k, n in sorted(sum(P.imap(one, range(runs), 50), collections.Counter()).items()):
                print(f'{k}: {n}')
        else:
            for line in P.imap(mutant, RULES):
                print(line, flush=True)


if __name__ == '__main__':
    main(play, RULES)
