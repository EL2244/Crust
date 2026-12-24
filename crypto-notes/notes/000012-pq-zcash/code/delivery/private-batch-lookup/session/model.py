#!/usr/bin/env python3
"""A small model of the session rules of Appendix B, to test Proposition 2.

A tree of chains is drawn first, floods included.  family() lists, from the blocks under a table's salt alone, the sets that the
proposition allows.  Then an adversary drives a wallet that sees only its cache, the filter and true answers.  It picks the chain
and the height of each session, aborts at any pass, rolls the cache back, wipes it, picks the pending plans and the inputs of
sends, and hands over notes.  Every pass must lie in a family.  Each mutant breaks one rule, and should be caught."""

import functools, hashlib, itertools, random

# Tags: pass size, plan jobs, caps on hits, reserves of parts
G, PLANS, CAP_M, CAP_E, FEW, RESERVE = 10, 2, 4, 3, 2, (3, 2, 2)
# Files: notes in a list, further rows, rows in a short pass
LIST, EXTRA, SHORT = 6, 1, 4
# a chain grows in steps of blocks: steps in a window, an epoch and in all; rows of a tree
W, E, STEPS, ROWS = 2, 4, 24, 64
h = functools.lru_cache(1 << 16)(lambda *a: int.from_bytes(hashlib.sha256(repr(a).encode()).digest()[:8], 'big'))
part = lambda key, salt, nu, i: h(key, 'part', salt, nu) >> 64 - i
fresh = itertools.count()


class Chain:
    """Step t has a header id[t] and matching runs entry[t], mark[t]; None is a chance match.  A fork shares the steps below at."""

    def __init__(c, rng, base=None, at=0):
        c.id, c.nus, c.entry, c.mark = (
            [] if base is None else x[:at] for x in ((base.id, base.nus, base.entry, base.mark) if base else [0] * 4)
        )
        c.born = {x: t for x, t in base.born.items() if t < at} if base else {}
        # note -> (step, by a marked body)
        c.spent = {x: s for x, s in base.spent.items() if s[0] < at} if base else {}
        live = [x for x in c.born if x not in c.spent]
        for t in range(at, STEPS):
            nus = rng.sample(range(10**9), 150)
            c.nus.append(list(nus))
            c.id.append(next(fresh))
            entry, mark = {}, {}
            for _ in range(rng.choice((0, 0, 1, 1, 2, 4, 12, 30))):
                x = entry[nus.pop()] = next(fresh)
                c.born[x] = t
                live.append(x)
            for _ in range(rng.choice((0, 0, 1, 1, 2, 3, 6, 15))):
                ins = [
                    live.pop(rng.choice((-1, rng.randrange(len(live)))))
                    for _ in range(min(len(live), rng.randrange(3)))
                ]
                c.spent.update((x, (t, True)) for x in ins)
                # inputs, and the change
                x = next(fresh)
                mark[nus.pop()] = (ins, x)
                c.born[x] = t
                live.append(x)
            if rng.random() < 0.5:
                entry[nus.pop()] = None
            if rng.random() < 0.5:
                mark[nus.pop()] = None
            if live and rng.random() < 0.2:
                c.spent[live.pop(rng.randrange(len(live)))] = (t, False)
            c.entry.append(entry)
            c.mark.append(mark)
        c.tables = {}

    def table(c, end):
        """The range of W steps below end: its salt, the row of each nonce, and the matching runs with their steps."""
        if end not in c.tables:
            ts = range(max(0, end - W), end)
            row = {nu: i // 2 for i, nu in enumerate(sorted(nu for t in ts for nu in c.nus[t]))}
            c.tables[end] = (
                c.id[end - 1],
                row,
                *({nu: (t, v) for t in ts for nu, v in x[t].items()} for x in (c.mark, c.entry)),
            )
        return c.tables[end]

    # the first header that commits to tree e
    def tree_salt(c, e):
        return c.id[(e + 1) * E + W - 1]

    def in_tree(c, x, e):
        return x in c.spent and c.spent[x][0] // E == e

    def rows(c, x, e):
        """The rows of epoch tree e for note x: one, or more if its nullifier has the prefix of a row."""
        tree = c.id[(e + 1) * E - 1]
        r, more = h('row', x, tree) % ROWS, h('more', x, tree) % 12
        return [(r + i) % ROWS for i in range(1 + (more < 4 if c.in_tree(x, e) else 0) + 2 * (more == 11))]


def cut(c, key, e, notes):
    """The lists of J3: each with the jobs of its full pass, and those left for short passes."""
    notes = sorted(notes, key=lambda x: h(key, 'note', c.tree_salt(e), x))
    for i in range(0, len(notes), LIST):
        first = [(x, c.rows(x, e)[0]) for x in notes[i : i + LIST]]
        more = [(x, r) for x in notes[i : i + LIST] for r in c.rows(x, e)[1:]]
        yield first + more[:EXTRA], more[EXTRA:]


def family(c, key, table, at):
    """The allowed sets, and the size of a free pass.  It reads only steps under the salt's header."""
    if table == 'Tags':
        salt, row, mark, entry = c.table(at)
        sets = [set(entry) | set(mark), set(mark)]
        sets += [
            {nu for nu in s if part(key, salt, nu, i) == a}
            for s in (entry, mark)
            for i in (1, 2, 3)
            for a in range(2**i)
        ]
        return [r for r in ({row[nu] for nu in s} for s in sets) if len(r) <= G], PLANS
    gone = lambda x, t, marked=False: x in c.spent and c.spent[x][0] < t and (c.spent[x][1] or not marked)
    if table == 'Words':
        return [{x for x, b in c.born.items() if b < at and not gone(x, (max(0, at - W) // E - 1) * E)}], 0
    held = [
        x for x, b in c.born.items() if b < (at + 1) * E and not gone(x, at * E) and not gone(x, (at + 1) * E, True)
    ]
    return [{r for _, r in full} for full, _ in cut(c, key, at, held)], SHORT


clone = lambda k: {a: b.copy() if hasattr(b, "copy") else b for a, b in k.items()}


class Abort(Exception):
    pass


class Wallet:
    """The cache k: cursors w and e, the headers kept, backlog, notes and own spends with their steps, and rows of trees."""

    def __init__(s, key, rng, bug):
        s.key, s.rng, s.bug, s.log, s.k = key, rng, bug, [], dict(plans=[])
        s.wipe()

    # plans survive
    def wipe(s):
        s.k = dict(w=0, e=0, head=[], owed={}, debts=set(), notes={}, own={}, has={}, plans=s.k['plans'])

    def start(s, c, n):
        """J6: a session on the first n steps of chain c drops what a fork has removed."""
        k = s.k
        if n < len(k['head']):
            raise Abort  # less work than the cached chain
        s.c, s.n = c, n
        f = next((t for t, x in enumerate(k['head']) if x != c.id[t]), None)
        if f is not None and f < k['e'] * E and s.bug != 'deep fork not restored':
            s.wipe()
            k = s.k
        elif f is not None:
            low, on = f // W * W, set(c.id[:n])  # the start of the first window lost
            for a in ('notes', 'own'):
                if s.bug == 'notes fall with a look':
                    k[a] = {x: v for x, v in k[a].items() if v[1] in on}
                elif s.bug != a + ' kept in a fork':
                    k[a] = {x: v for x, v in k[a].items() if v[0] < low}
            k['has'] = {x: v for x, v in k['has'].items() if v[1] in on}
            if s.bug != 'window cursor kept in a fork':
                k['w'] = min(k['w'], f // W)
            k['owed'] = {x: v for x, v in k['owed'].items() if x[0] <= f}
            k['debts'] = {x for x in k['debts'] if x[0] <= f}
        k['head'] = c.id[:n]

    def ask(s, table, at, rows):
        s.log.append((s.c, table, at, set(rows)))
        if s.rng.random() < s.p:
            raise Abort

    def take(s, k, x, t, under, how):
        """J4: outside the windows of a sync, a note is taken only above the epoch cursor."""
        if how == 'sync' or t >= k['e'] * E or s.bug == 'old notes taken from a ' + how:
            k['notes'].setdefault(x, (t, under))

    def bodies(s, k, n, how='sync'):
        """A pass over Bodies, in the exact code: it settles up to n debts of each sort."""
        s.ask('Bodies', 0, ())
        for sort in 'me':
            for d in sorted(x for x in k['debts'] if x[1] == sort)[:n]:
                k['debts'].discard(d)
                end, _, nu = d
                salt, _, mark, entry = s.c.table(end)
                if sort == 'e':
                    s.take(k, entry[nu][1], entry[nu][0], salt, how)
                else:
                    t, (ins, change) = mark[nu]
                    s.take(k, change, t, salt, how)
                    if t >= k['e'] * E:
                        k['own'].update((x, (t, salt)) for x in ins if x not in k['own'])

    def first(s, k, end, how='sync'):
        _, row, mark, entry = s.c.table(end)
        mine = [nu for nu, v in mark.items() if v[1]]
        # whichever plans this copy holds
        plans = s.rng.sample(mine, min(len(mine), s.rng.randrange(PLANS + 1)))
        marks, entries = [nu for nu in mark if nu not in plans], list(entry)
        am = len(marks) <= G - PLANS
        ae = (am or s.bug == 'entries without marks') and len(entries) <= G - PLANS - am * len(marks)
        s.ask('Tags', end, [row[nu] for nu in plans + am * marks + ae * entries])
        hm, he = [nu for nu in marks if mark[nu][1]], [nu for nu in entries if entry[nu][1] is not None]
        k['debts'] |= {(end, 'm', nu) for nu in plans}
        if am and len(hm) <= CAP_M:
            k['debts'] |= {(end, 'm', nu) for nu in hm}
        else:
            k['owed'][end, 'm'] = (1, frozenset(plans))
        if ae and am and len(he) <= CAP_E and len(hm) <= FEW:
            k['debts'] |= {(end, 'e', nu) for nu in he}
        else:
            k['owed'][end, 'e'] = (1, frozenset())
        s.bodies(k, 1, how)
        s.bodies(k, 1, how)

    def backlog(s):
        k = s.k
        for (end, sort), (i, done) in sorted(k['owed'].items()):
            salt, row, mark, entry = s.c.table(end)
            runs = mark if sort == 'm' else entry
            hit = lambda nu: runs[nu][1] is not None
            while i <= 3 and not done >= set(runs):
                key = s.rng.random() if s.bug == 'split redrawn' else s.key
                for a in range(2**i):
                    p = [nu for nu in runs if part(key, salt, nu, i) == a]
                    if done >= set(p):
                        continue
                    if s.bug == 'answered runs left out':
                        p = [nu for nu in p if nu not in done]
                    s.ask('Tags', end, [row[nu] for nu in p] if len(p) <= G else [])
                    if len(p) <= G and sum(map(hit, p)) <= G - RESERVE[i - 1]:
                        k['debts'] |= {(end, sort, nu) for nu in p if hit(nu) and nu not in done}
                        done |= set(p)
                        k['owed'][end, sort] = (i, done)
                i += 1
            # past eight parts, a whole read
            k['debts'] |= {(end, sort, nu) for nu in runs if hit(nu) and nu not in done}
            del k['owed'][end, sort]
        while k['debts']:
            s.bodies(k, 2)

    def trees(s):
        k = s.k
        while (k['e'] + 1) * E + W <= s.n:
            e = k['e']
            end = (e + 1) * E
            salt = s.c.tree_salt(e)
            if k['w'] * W < end:
                return
            if any(x[0] <= end for x in list(k['owed']) + list(k['debts'])) and s.bug != 'tree read under backlog':
                return
            own = lambda x: k['own'].get(x, (end,))[0]
            held = [x for x, b in k['notes'].items() if b[0] < end and own(x) >= end]
            skip = lambda x: (x, e) in k['has'] or x in k['own']
            if s.bug == 'places not kept':
                held = [x for x in held if not skip(x)]
            for full, rest in cut(s.c, s.key, e, held):
                s.ask('Files', e, [r for x, r in full if not skip(x)])
                rest = [r for x, r in rest if not skip(x)]
                for i in range(0, len(rest), SHORT):
                    s.ask('Files', e, rest[i : i + SHORT])
                k['has'].update(((x, e), (s.c.in_tree(x, e), salt)) for x, _ in full if not skip(x))
            k['notes'] = {x: b for x, b in k['notes'].items() if own(x) >= end and not k['has'].get((x, e), (0,))[0]}
            k['own'] = {x: v for x, v in k['own'].items() if v[0] >= end}
            k['has'] = {x: v for x, v in k['has'].items() if x[1] > e}
            k['e'] += 1

    def sync(s, awake):
        due = s.n - s.rng.randrange(2)  # the newest window may not be due yet
        while (s.k['w'] + 1) * W <= due:
            # written when the window's passes are done
            k = clone(s.k)
            s.first(k, (k['w'] + 1) * W)
            k['w'] += 1
            s.k = k
        s.trees()
        if awake:
            s.backlog()
            s.trees()

    def look(s, tip):
        k = clone(s.k)
        k['debts'], k['owed'] = set(), {}
        s.first(k, tip, 'look')
        # notes and spends are kept; no cursor moves
        s.k['notes'], s.k['own'] = k['notes'], k['own']

    def send(s, tip):
        k, c = s.k, s.c
        ins = s.rng.sample(sorted(k['notes']), min(len(k['notes']), 1 + 3 * (s.bug == 'long pass in a send')))
        # J3: else a pad
        old = [x for x in k['plans'] if x in k['notes'] or s.bug == "plans' lost inputs asked"]
        born = lambda x: k['notes'].get(x, (0,))[0]
        # trees below this one are out
        ask = list(dict.fromkeys(ins + old))
        last = max(0, s.n - W) // E
        for e in range(k['e'], last):
            rows = [r for x in ask if born(x) < (e + 1) * E for r in c.rows(x, e)]
            n = 2 * SHORT if s.bug == 'long pass in a send' else SHORT
            for i in range(0, max(1, len(rows)), n):
                s.ask('Files', e, rows[i : i + n])
            k['has'].update(((x, e), (c.in_tree(x, e), c.tree_salt(e))) for x in ask if born(x) < (e + 1) * E)
            if s.bug != 'spent inputs asked in Words':
                ask = [x for x in ask if not c.in_tree(x, e)]
        for end in list(range(last * E + W, tip, W)) + [tip]:
            s.ask('Words', end, [x for x in ask if born(x) < end])
        salt, _, _, entry = c.table(tip)
        s.ask('Bodies', 0, ())
        # a place named by a payer
        for t, x in s.rng.sample(sorted(entry.values(), key=str), min(1, len(entry))):
            if x is not None:
                s.take(k, x, t, salt, 'send')
        k['plans'] = (k['plans'] + ins[:1])[-2:]  # a plan may last for epochs

    def hand_over(s):
        t = s.rng.randrange(s.n)
        for x in s.c.entry[t].values():
            if x is not None and s.rng.random() < 0.5:
                s.take(s.k, x, t, s.c.id[t], 'handover')


def run(bug, seeds):
    passes = bad = 0
    for seed in range(seeds):
        rng = random.Random(seed)
        chains = [Chain(rng)]
        for _ in range(3):
            chains.append(Chain(rng, rng.choice(chains), rng.randrange(1, STEPS)))
        s, saved, c, fam = Wallet(seed, rng, bug), [], chains[0], {}
        for now in range(1, STEPS + 1):
            for _ in range(rng.randrange(10)):
                s.p = rng.choice((0, 0.1, 0.4))
                op = rng.randrange(8)
                if rng.random() < 0.05:
                    c = rng.choice(chains)
                try:
                    if op == 6 and saved:
                        s.k = clone(rng.choice(saved))
                    elif op == 7 and rng.random() < 0.2:
                        s.wipe()
                    s.start(c, now if rng.random() < 0.8 else rng.randrange(1, now + 1))
                    tip = max(1, s.n - rng.randrange(2))
                    if op < 3:
                        s.sync(op > 0)
                    elif op == 3:
                        s.send(tip)
                    elif op == 4:
                        s.look(tip)
                    elif op == 5:
                        s.hand_over()
                except Abort:
                    pass
                saved.append(clone(s.k))
        for c, table, at, rows in s.log:
            if table != 'Bodies':
                if (c, table, at) not in fam:
                    fam[c, table, at] = family(c, seed, table, at)
                sets, short = fam[c, table, at]
                passes += 1
                bad += not (len(rows) <= short or any(rows <= x for x in sets))
        if bug and bad:
            break  # a mutant runs until it is caught
    return seed + 1, passes, bad


for bug in (
    None,
    'entries without marks',
    'split redrawn',
    'answered runs left out',
    'tree read under backlog',
    'places not kept',
    'long pass in a send',
    'spent inputs asked in Words',
    "plans' lost inputs asked",
    'old notes taken from a handover',
    'old notes taken from a look',
    'old notes taken from a send',
    'notes kept in a fork',
    'own kept in a fork',
    'notes fall with a look',
    'window cursor kept in a fork',
    'deep fork not restored',
):
    print('%-32s runs %d, passes %d, outside the families %d' % (bug or 'the rules', *run(bug, 2000)), flush=True)
