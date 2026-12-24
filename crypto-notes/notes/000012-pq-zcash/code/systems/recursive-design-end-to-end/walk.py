# Toy: one side of the privacy game with random keyed hashes, on terms with distinct uniform values; hostile chains take
# ANY known word (no soundness).
# claim: if the walk does not halt, true tests of non-open values equal verdicts by plans; verdicts are free of orders.
import random, collections


def terms(P, pl, o, e, fee):
    ps = [((('nf', a[1], e), ('nf', a[1], e + 1)) if a[0] == 's' else (('cm', P, a[1]), ('psi', P, a[1]))) for a in o]
    return ps, (('chg', P, pl['w'] - fee) if fee <= pl['w'] else None)


def play(rnd, mut):
    plans = []
    for P in range(3):
        n = rnd.randint(1, 3)
        k = rnd.randint(0, n)
        acts = [('s', x) for x in rnd.sample('ABC', k)] + [('o', i) for i in range(n - k)]
        plans.append({'acts': acts, 'w': rnd.randint(0, 2), 'o': rnd.sample(acts, n)})
    shown = set()
    opn = set()
    rel = collections.defaultdict(list)
    chgopen = set()
    for P, pl in enumerate(plans):  # early openings
        for a in pl['acts']:
            if a[0] == 'o' and rnd.random() < 0.3:
                opn.add(('cm', P, a[1]))
                shown.add(('psi', P, a[1]))
        if rnd.random() < 0.3:
            chgopen.add(P)
    isopen = lambda t: t in opn or (t[0] == 'chg' and t[1] in chgopen) or t[0] == 'adv'
    for _ in range(rnd.randint(1, 5)):
        if rnd.random() < 0.7:
            P = rnd.randrange(3)
            e = rnd.randint(0, 3)
            f = rnd.randint(0, plans[P]['w'])
            ps, c = terms(P, plans[P], plans[P]['o'], e, f)
            rel[P].append((e, f, ps, c))
            shown |= {t for p in ps for t in p} | {c}
        else:
            shown.add(('nf', rnd.choice('ABC'), rnd.randint(0, 4)))
    known = sorted(shown | opn | {('chg', P, v) for P in chgopen for v in range(3)}, key=str) + [
        ('adv', i) for i in range(3)
    ]
    chain = []
    for h in range(rnd.randint(1, 3)):
        r = rnd.random()
        P = rnd.choice(list(rel)) if rel else None
        if P is not None and r < 0.75:
            e0, f0, ps, c = rnd.choice(rel[P])
            e, f = e0, f0
            if r > 0.2:
                e = rnd.randint(0, 3)
            if r > 0.35:
                f = rnd.randint(0, 3)
            # try the true remix where words are known, else junk
            tp, tc = terms(P, plans[P], plans[P]['o'], e, f)
            ps = [tuple(t if t in known else rnd.choice(known) for t in p) for p in tp]
            c = tc if tc in known else rnd.choice(known)
            if rnd.random() < 0.25:
                i = rnd.randrange(len(ps))
                ps[i] = (rnd.choice(known), rnd.choice(known))
            if rnd.random() < 0.1:
                rnd.shuffle(ps)
            tx = P
        else:
            tx = None
            e = rnd.randint(0, 3)
            f = 0
            pool = known if rnd.random() < 0.5 else [t for t in known if isopen(t)]
            ps = [(rnd.choice(pool), rnd.choice(pool)) for _ in range(rnd.randint(1, 2))]
            c = rnd.choice(pool)
        chain.append((tx, e, f, ps, c, e + rnd.randint(0, 1)))
    handle = lambda t: t in shown and not isopen(t)
    remix = False
    for tx, e, f, ps, c, y in chain:
        if tx is None:
            ws = [t for p in ps for t in p] + [c]
            if mut == 'no change in handle test':
                ws = ws[:-1]
            if mut == 'first words in handle test':
                ws = [p[0] for p in ps] + [c]
            if mut != 'no handle test' and any(map(handle, ws)):
                return 'halt'
        elif mut != 'no term test':
            tp, tc = terms(tx, plans[tx], plans[tx]['o'], e, f)
            if mut == 'no change in term test':
                tc = c
            if tc is None or tp != ps or tc != c:
                return 'halt'  # secret terms never match: values are unguessed
        if tx is not None and not any((e, f) == (a, b) for a, b, _, _ in rel[tx]):
            remix = True

    def facts(ch):
        L = {}
        S = set()
        F = set()
        for h, (e, ps, c, y) in enumerate(ch):
            for p in ps:
                L.setdefault(p[0], h)
                S.add((e, p[0]))
                F.add((y, p[y - e]))
            if c:
                L.setdefault(c, h)
        return L, S, F

    def verdicts(ch):
        L, S, F = facts(ch)
        v = []
        for P, pl in enumerate(plans):
            for t in [('cm', P, a[1]) for a in pl['acts'] if a[0] == 'o'] + [('chg', P, x) for x in range(pl['w'] + 1)]:
                if not isopen(t):
                    v.append(L.get(t))
        for N in 'ABC':
            for f in range(6):
                v += [(f, ('nf', N, f)) in S, (f, ('nf', N, f)) in F]
        return v

    true = verdicts([(e, ps, c, y) for _, e, f, ps, c, y in chain])

    def rule(orders):
        ch = []
        for tx, e, f, ps, c, y in chain:
            if tx is None or (mut == 'copies only' and not any((e, f) == (a, b) for a, b, _, _ in rel[tx])):
                ch.append((e, [], None, y))
            else:
                tp, tc = terms(tx, plans[tx], orders[tx], e, f)
                ch.append((e, tp, tc, y))
        return verdicts(ch)

    r = rule([p['o'] for p in plans])
    if r != rule([rnd.sample(p['acts'], len(p['acts'])) for p in plans]):
        return 'ORDER'
    return ('agree' if r == true else 'DISAGREE') + (' remix' if remix else '')


for mut in [
    'none',
    'no handle test',
    'no change in handle test',
    'first words in handle test',
    'no term test',
    'no change in term test',
    'copies only',
]:
    rnd = random.Random(7)
    print(mut, dict(collections.Counter(play(rnd, mut) for _ in range(200000 if mut == 'none' else 30000))))
