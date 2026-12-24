# Random plays of an honest host that may lose its files, with plain payments beside requests.
# Usage: honest.py full RUNS | mutants RUNS
from hostile import *

# Half of the plays start from a script (followed loosely) that leaves a refund beside few and recent notes.
OPENINGS = [
    ([], 0),
    ([], 0),
    ('pure retry all idle plain all plain upset idle idle retry all'.split(), 2),
    ('pure first all idle idle idle idle plain all idle plain upset hint retry all'.split(), 1),
]


class Plan:
    def __init__(p, **k):
        p.__dict__.update(k)


def play(off, seed):
    rnd, R = random.Random(seed), Rules(off, E=4)
    A0, A1, B, T_ = Acct('A0'), Acct('A1'), Acct('B'), Acct('T')
    opening, notes = rnd.choice(OPENINGS)
    gen = (fund(A0, notes, 30) if notes else fund(A0, rnd.randint(1, 4), 14) + fund(A1, rnd.randint(0, 2), 14)) + fund(
        T_, 3, 20
    )
    C = Chain(R, [(A, i._replace(pos=p), b) for p, (A, i, b) in enumerate(gen)])
    for _ in range(FIN + 2):
        C.mine([])
    # the host loses files, or else the chain forks
    loses, m, user = rnd.random() < 0.5, rnd.randrange(2), [A0, A1]
    fresh = lambda: rnd.getrandbits(64) + 1
    stream = (lambda i: R.cm(i)) if 'H4' in off else R.mk
    disk, sent, acts, hints, stats = [], [], [], [], collections.Counter()
    request = lambda P, v: req_line(P.request(C.h - FIN - 1, 99, m, fresh(), v, 'order'))
    plain = lambda d, v: Line('plain', B.addr(Idx(0, 0, d)), v, '', 0)
    # a request of the user's own, which T pays
    mine_ = request(A0, 7)
    mined = lambda p: any(R.tx(Y) == p.tx for _, Y in C.mined())

    def send(A, ins, lines, **k):
        lines = [l._replace(x=fresh()) if l.kind == 'plain' else l for l in lines]
        Y, full = build(R, A, [(x.i, x.beta) for x in ins], lines, C.h, fresh())
        Y = Y._replace(ell=C.h)
        device(R, A, Y, full)
        p = Plan(acct=A, Y=Y, tx=R.tx(Y), uses={stream(i) for i in Y.ins}, **k)
        C.sigs.add((A.avk, p.tx))
        try:
            R.apply(C.S, Y, C.sigs)
        except Refuse:
            raise Alarm('honest plan is invalid')
        for B_, payer, c, t in read(R, C, user + [T_, B])[3]:
            C.open[C.S.leaves[t.pos][0]] = (c, t.z, t.psi)
        sent.append(p)
        return p

    def plan(act):
        "rules H1 to H6; act is (number, lines, debts), and no lines means a sweep"
        n, lines, debts = act
        fqs = [l.x for l in lines if l.kind == 'req']
        pure = fqs and len(fqs) == len(lines)
        need = sum(l.v for l in lines) + CAP
        kept = [p for p in disk if not mined(p) and p.Y.exp + FIN >= C.h]
        if any(mined(p) and not p.order and set(p.debts) & set(debts) for p in disk) and 'H2 replaced' not in off:
            raise Refuse('ask')
        exempt = [
            p
            for p in kept
            if 'H1 exempt' not in off
            and (pure or 'H1 pure' in off)
            and fqs
            and (p.pure or 'H1 pure' in off)
            and (p.fqs == fqs or 'H1 same' in off)
        ]
        owed = [
            p
            for p in kept
            if p not in exempt and (p.n == n or not p.order or p.Y.exp < C.h or p.to & {l.addr for l in lines})
        ]
        live = [p for p in kept if p.Y.exp >= C.h and p not in owed]
        have = [x for x in read(R, C, user, hints)[0] if x.date < C.h - DEP and x.i.v > CAP]

        def fill(start, cands):
            s = list(start)
            for x in cands:
                if sum(y.i.v for y in s) >= need:
                    break
                if (
                    stream(x.i) not in {stream(y.i) for y in s}
                    and sum(y.i.kind == 'refund' for y in s + [x]) <= len(lines) + 1
                ):
                    s.append(x)
            return s if sum(y.i.v for y in s) >= need else None

        def free(A, locks):
            held = set().union(*(p.uses for p in locks)) if 'H1 lock' not in off else set()
            return sorted(
                (x for x in have if x.acct is A and stream(x.i) not in held and (pure or not x.sweep)),
                key=lambda x: -x.i.v,
            )

        A = owed[0].acct if pure and owed else A0
        if fqs and any(p.acct is not A for p in owed) and 'H2 account' not in off:
            raise Refuse('ask')
        if pure and 'H2 account' in off:
            A = rnd.choice(user)
        must = []
        for p in [p for p in owed if p.acct is A and not (pure and 'H2 pure' in off)][: 1 if 'H2 all' in off else None]:
            if p.uses & {stream(x.i) for x in must}:
                continue
            c = [x for x in have if stream(x.i) in p.uses and x.acct is A]
            if not c:
                raise Refuse('ask')
            must.append(c[0])
        clean = False
        if not lines:
            x = [x for x in have if x.sweep and x.acct is A and x not in must][:1]
            must += x
            ins = must if x and sum(y.i.kind == 'refund' for y in must) == 1 else None
        elif pure:

            def family(locks):
                sets = []
                for a in [A] if owed else user:
                    c = [x for x in free(a, locks) if x not in must]
                    while (s := fill(must, c)) and (len(s) > len(must) or not sets):
                        sets.append(s)
                        c = [x for x in c if x not in s]
                return sets

            sets = family(live) or ('H1 fall' not in off and family([p for p in live if p not in exempt]))
            if not sets and family([p for p in live if p not in exempt]):
                raise Alarm('try refused with funds at hand')
            ins = sets and rnd.choice(sets)
        else:
            c = free(A, live)
            age = lambda x: (x.i.ht if 'H5 oldest' in off else x.date, x.i.pos)
            lead = [min(c, key=age)] if c and 'H3 oldest' not in off else []
            clean = not must and c and min(c, key=age) == min(free(A, []), key=age)
            ins = fill(must + [x for x in lead if x not in must], c if lead else rnd.sample(c, len(c)))
        if not ins:
            raise Refuse('funds')
        p = send(
            ins[0].acct,
            ins,
            lines,
            n=n,
            pure=pure,
            fqs=fqs,
            order=True,
            to={l.addr for l in lines},
            debts=debts,
            clean=clean,
            at=len(lost),
        )
        if any((p.uses - {stream(x.i) for x in must}) & q.uses for q in live if q not in exempt):
            raise Alarm('own live payment displaced')
        disk.append(p)
        for q in [
            q
            for q in sent
            if q is not p
            and q.pure
            and pure
            and q.at < p.at
            and q.Y.exp >= C.h
            and not mined(q)
            and set(q.debts) & set(debts)
        ][-1:]:
            kind = 'retries' if q.fqs == fqs else 'corrections'
            stats[kind + ' after lost files'] += 1
            stats[kind + ' after lost files that share an input'] += bool(p.uses & q.uses)

    paid = lambda d: any(d in p.debts and mined(p) for p in sent)
    lost, top = [], C.h
    for step in range(36):
        do = rnd.choices(
            ['new', 'retry', 'correct', 'mine', 'upset', 'income', 'first', 'hint', 'sweep'],
            [3, 4, 1.5, 8, 1.5, 1, 1, 1, 1],
        )[0]
        if step < len(opening):
            do = opening[step] if rnd.random() < 0.9 else do
        try:
            if do in ('new', 'pure', 'plain'):
                n = len(acts)
                kind = do if do != 'new' else rnd.choice(['plain', 'plain', 'pure', 'pure', 'mixed'])
                lines = [request(B, 7)] * (kind != 'plain') + [plain(n, 4)] * (kind != 'pure')
                acts.append((n, lines, {(n, l.kind): l.x or l.v for l in lines}))
                plan(acts[-1])
            elif do == 'retry' and acts:
                act = rnd.choice(acts[-2:])
                if act[1] and (all(l.kind == 'req' for l in act[1]) or not any(map(paid, act[2]))):
                    try:
                        plan(act)
                    except Refuse as r:
                        if str(r) == 'ask' and all(p.n == act[0] and p.pure for p in disk):
                            raise Alarm('retry of a request waits')
            elif do == 'correct' and acts:
                n, lines, debts = acts[-1]
                if len(lines) == 1 and not any(map(paid, debts)):
                    for p in disk:
                        p.order = p.order and p.n != n
                    l = request(B, 8) if lines[0].kind == 'req' else lines[0]._replace(v=lines[0].v + 1)
                    acts[-1] = (n, [], {})
                    acts.append((len(acts), [l], {d: l.x or l.v for d in debts}))
                    plan(acts[-1])
            elif do == 'upset':
                if loses:
                    disk.clear()
                    lost.append(step)
                else:
                    C.fork(min(rnd.randint(1, FIN), C.h - top + FIN))
            elif do in ('income', 'first'):
                ls = [mine_] if do == 'income' else [l for a in acts[-1:] for l in a[1] if l.kind == 'req']
                have = read(R, C, [T_])[0]
                if ls and have:
                    send(T_, [max(have, key=lambda x: x.i.v)], ls, n=-1, pure=False, debts={}, clean=False, at=0)
            elif do == 'hint':
                hints[:] = [(c, t) for _, _, c, t in read(R, C, [B])[3]]
            elif do == 'sweep':
                plan((-2, [], {}))
            elif do in ('mine', 'all', 'idle'):
                Ys = [p.Y for p in sent if do == 'all' or (do == 'mine' and rnd.random() < 0.35)]
                rnd.shuffle(Ys)
                S_, ok = C.S, []
                for Y in Ys:
                    Y = C.prove(Y, S_, rnd.randint(0, CAP))
                    try:
                        S_ = R.apply(S_, Y, C.sigs)
                        ok.append(Y)
                    except Refuse:
                        pass
                C.mine(ok)
        except Refuse as r:
            stats['asked'] += str(r) == 'ask'
        top = max(top, C.h)
        done = [p for p in sent if mined(p)]
        for p in done:
            for q in done:
                for d in set(p.debts) & set(q.debts):
                    if p is q or (d[1] == 'req' and p.debts[d] == q.debts[d]):
                        continue
                    if p.at == q.at:
                        raise Alarm('debt paid twice with files kept')
                    if d[1] == 'plain' and p.clean and q.clean:
                        raise Alarm('plain debt paid twice from the oldest input')
    twice = {d for p in done for q in done if p is not q for d in set(p.debts) & set(q.debts) if d[1] == 'plain'}
    stats['plain debts paid twice after lost files'] += len(twice)
    stats['plans'] += sum(p.n != -1 for p in sent)
    stats['plain debts'] += sum(d[1] == 'plain' for d in {d for p in sent for d in p.debts})
    return stats


# fmt: off
RULES = [
    'H1 exempt', 'H1 pure', 'H1 same', 'H1 lock', 'H1 fall', 'H2 pure', 'H2 all', 'H2 account', 'H2 replaced',
    'H3 oldest', 'H4', 'H5 usable', 'H5 oldest', 'H6',
]
# fmt: on
if __name__ == '__main__':
    main(play, RULES)
