# The fresh-row rule: what the mempool (object, row) and an outside payer (rows) see, by kind of account; handles up to
# renaming.
# All move lists up to a length; each named switch removes or changes one clause of the rule (stuck: repeated coins).
# usage: fresh_rows.py LENGTH
import itertools as it, sys, collections

# WW+: one more member than the threshold
K = {'W': 'W', 'H': 'H', 'WW': 'WW', 'HW': 'HW', 'HH': 'HH', 'WW+': 'WW'}


def run(kind, moves, off, o):
    m = K[kind]
    c = it.count(1)
    disks = []
    pool = []
    pay = set()
    dev = set()
    box = []
    new = lambda: next(c) if 'stuck' not in off else 0
    p = {'r': [next(c) for _ in m], 'a': [0] * len(m), 'pre': next(c), 'bare': 0, 'sent': None, 'dress': None}
    bit = set(p['r'])
    aged = 0
    cp = lambda p: {x: (y[:] if isinstance(y, list) else y) for x, y in p.items()}

    def form(p, bit, aged):  # finish and give (object, row)
        ws = [r for r, x in zip(p['r'], m) if x == 'W']
        ride = [r for r in ws if r in bit or 'nobit' in off]
        if ride and not p['bare']:
            r = ride[-1 if o & 1 else 0]
            for y in ws:
                if y != r and (y in bit or 'job' in off):
                    pay.add(y)
                    bit.discard(y)
            if 'noclear' not in off:
                bit.discard(r)
            return (p['pre'] if len(m) == 1 and not aged else next(c), r)
        if 'job' in off and not p['bare']:
            pay.update(ws)
        p['bare'] = 1
        if 'keep' in off and p['dress']:
            return (next(c), p['dress'])
        p['dress'] = new()
        return (next(c) if 'stuck' not in off else 0, p['dress'])

    for mv in moves:
        if mv == 'save':
            disks.append((cp(p), set(bit)))
        elif mv in ('l0', 'l1'):
            if int(mv[1]) >= len(disks):
                return None
            p = cp(disks[int(mv[1])][0])
            bit = set(disks[int(mv[1])][1]) if 'disk' in off else set()
        # away: a member is replaced; build: new image, new names for all kinds
        elif mv in ('ask', 'away', 'build'):
            if all(p['a']):
                return None
            for i in range(len(m)):
                if not p['a'][i] and (mv == 'build' or mv == 'away' and kind == 'WW+' and i == (o >> 1) & 1):
                    p['r'][i] = next(c)
                    bit.add(p['r'][i])
                    p['pre'] = next(c)
                p['a'][i] = 1
                dev.add(p['r'][i])
        elif mv == 'imp':
            if all(p['a']) or not all(r in dev for r in p['r']):
                return None if kind != 'WW+' else 'x'
            p['a'] = [1] * len(m)
        elif mv == 'age':
            aged = 1
        elif mv == 'hand':  # package to a finisher's mailbox
            box.append((cp(p), set(bit) if 'move' in off else set()))
            if 'spend' not in off:
                bit = set()
            if 'markhand' in off and all(p['a']) and 'W' not in m:
                p['sent'] = form(p, bit, aged)
                box[-1] = (cp(p), set())
        elif mv == 'fin':
            if not box or not all(r in dev for r in box[-1][0]['r']):
                return None if kind != 'WW+' else 'x'
            q = cp(box[-1][0])
            pool.append(q['sent'] if 'markhand' in off and q['sent'] else form(q, set(box[-1][1]), aged))
        elif mv == 'resend':
            if not p['sent']:
                return None
            pool.append(p['sent'])
        else:  # rel: a new form (first, bump, lift)
            if not all(p['a']):
                return None
            p['sent'] = form(p, bit, aged)
            pool.append(p['sent'])
    n = {}
    return tuple((n.setdefault(('o', a), len(n)), n.setdefault(('r', b), len(n))) for a, b in pool), bool(
        pay & {b for a, b in pool}
    )


def sweep(off, L):
    n = d = 0
    ex = None
    q = collections.deque([()])
    while q:
        mv = q.popleft()
        v = {(k, o): run(k, mv, off, o) for k in K for o in (range(4) if len(K[k]) > 1 else (0,))}
        s = {x for x in v.values() if x != 'x'}
        if s == {None}:
            continue
        n += 1
        if len(s) > 1:
            d += 1
            ex = ex or (mv, sorted({(k[0], x) for k, x in v.items()}, key=str)[:3])
            if off != ['']:
                break
        if len(mv) < L:
            q += [
                mv + (x,)
                for x in ['save', 'l0', 'l1', 'ask', 'away', 'build', 'imp', 'age', 'hand', 'fin', 'resend', 'rel']
                if not (
                    x == 'save'
                    and mv.count(x) > 1
                    or x in ('age', 'hand')
                    and x in mv
                    or mv
                    and x in ('l0', 'l1')
                    and mv[-1] in ('l0', 'l1')
                )
            ]
    return n, d, ex


from multiprocessing import Pool


def go(off):
    return (off or 'base', *sweep(off.split('+'), int(sys.argv[1])))


if __name__ == '__main__':
    if len(sys.argv) != 2 or not sys.argv[1].isdigit():
        sys.exit('usage: fresh_rows.py LENGTH')
    for r in Pool().imap(go, ['nobit', 'noclear', 'disk', 'job', 'keep', 'move', 'spend', 'markhand', 'stuck', '']):
        print(*r, flush=True)
