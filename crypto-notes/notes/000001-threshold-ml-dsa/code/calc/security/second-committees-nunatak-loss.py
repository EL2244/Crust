#!/usr/bin/env python3
"""Nunatak, refresh and repair: which triggers can erase a share (proofs/second-committees-rime-nunatak.md, section 5).

Command: python3 calc/security/second-committees-nunatak-loss.py   (from code/; exit code 0 if each case ends as wanted)

A search over all schedules of one clean machine under one hash tr of a public key, with orders up to 3 and up to four places.
A place is true if its committee is a committee of the key, and false otherwise. The adversary picks births, orders, imports,
stores, triggers and starts. A record can be lost while the run of its place lives on in memory, and so can the noted order.
The rule 'record' lets a run store only while its record stands, and the rule 'gate' gives a place the truth of its parent.
A true place that loses its record is faulty. The search looks for a true place that is not faulty, has stored,
and is erased in step 5 by a trigger on a false place.
"""
import sys
from collections import deque

TOP, PLACES, ok = 3, 4, True
ALL = frozenset(['gate', 'birth', 'keep', 'trigger', 'store new', 'record', 'noted', 'triggers noted'])

def search(rules, note_lasts):
    # place: (true, order, newcomer, parent, stored, record, run, sound); state: places, note, triggers, made, first kept
    def tidy(ps):
        live = sorted((i for i, p in enumerate(ps) if p[5] or p[6]), key=lambda i: ps[i][:3] + ps[i][4:])
        at = {i: k for k, i in enumerate(live)}
        return tuple(ps[i][:3] + (None if ps[i][4] else at.get(ps[i][3]),) + ps[i][4:] for i in live)
    def put(ps, i, **kw):
        names = ('true', 'order', 'new', 'parent', 'stored', 'record', 'run', 'sound')
        return ps[:i] + (tuple(kw.get(n, v) for n, v in zip(names, ps[i])),) + ps[i + 1:]
    def step5(ps, trig):
        bad = False
        for i, p in enumerate(ps):
            if not (p[5] and p[4]): continue
            above = [t for t in trig if t[0] > p[1]]
            if above:
                bad |= p[0] and p[7] and any(not t[1] for t in above)
                ps = put(ps, i, record=False, run=False)
                for j, w in enumerate(ps):
                    if w[3] == i and w[5] and not w[4]: ps = put(ps, j, record=False, run=False)
        return ps, bad
    def born(ps, note, trig, o, src):
        if 'noted' in rules and note is not None and o <= note: return None
        if 'triggers noted' in rules and any(o <= t[0] for t in trig): return None
        if any(src < t[0] for t in trig): return None
        return tuple(p if p[4] or not p[5] else p[:5] + (False, False, p[7]) for p in ps)
    def steps(s):
        ps, note, trig, made, first = s
        records = [i for i, p in enumerate(ps) if p[5]]
        shares = [i for i in records if ps[i][4]]
        if made < PLACES:
            free = not ('keep' in rules and records) and not ('trigger' in rules and trig)
            if free and not first and note is None:
                yield 'keep the true share', (tidy(ps + ((True, 0, False, None, True, True, False, True),)), 0, trig, made + 1, True), False
            if free:
                yield 'import a false share', (tidy(ps + ((False, 0, False, None, True, True, False, True),)), note or 0, trig, made + 1, first), False
            for o in range(1, TOP + 1):
                for true in (True, False):
                    w = 'true' if true else 'false'
                    if not ('birth' in rules and shares):
                        q = born(ps, note, trig, o, TOP)      # the order of a newcomer's source is free
                        if q is not None:
                            yield f'birth as {w} newcomer at {o}', (tidy(q + ((true, o, True, None, False, True, True, True),)), max(o, note or 0), trig, made + 1, first), False
                    for i in shares:
                        if true != ps[i][0] and (true or 'gate' in rules): continue
                        q = born(ps, note, trig, o, ps[i][1])
                        if q is not None:
                            yield f'birth of a {w} place at {o} on the share at {ps[i][1]}', (tidy(q + ((true, o, False, i, False, True, True, True),)), max(o, note or 0), trig, made + 1, first), False
        for i, p in enumerate(ps):
            w = ('true' if p[0] else 'false') + f' place at {p[1]}'
            others = [j for j in records if j != i]
            if p[6] and not p[4]:
                if (p[5] or 'record' not in rules) and not (others and p[2] and 'store new' in rules):
                    yield f'{w} stores', (tidy(put(ps, i, stored=True, record=True, run=False)), note, trig, made, first), False
            if p[5]:
                yield f'{w} loses its record', (tidy(put(ps, i, record=False, sound=False)), note, trig, made, first), False
            if p[5] and p[4] and p[1] > 0 and (p[1], p[0]) not in trig:
                t = trig | {(p[1], p[0])}
                q, bad = step5(ps, t)
                yield f'trigger on the {w}', (tidy(q), note, t, made, first), bad
        if note is not None and not note_lasts: yield 'the note is lost', (ps, None, trig, made, first), False
        q, bad = step5(tuple(p[:6] + (p[5] and not p[4], p[7]) for p in ps), trig)
        yield 'start', (tidy(q), note, trig, made, first), bad
    start = ((), None, frozenset(), 0, False)
    seen, queue = {start}, deque([(start, ())])
    while queue:
        s, path = queue.popleft()
        for name, t, bad in steps(s):
            if bad: return len(seen), path + (name,)
            if t not in seen: seen.add(t); queue.append((t, path + (name,)))
    return len(seen), None

def show(name, drop, wanted, note_lasts=False):
    global ok
    n, path = search(ALL - set(drop), note_lasts)
    ok &= (path is not None) == wanted
    print(f"{name}: {'erased' if path else f'no erasure in {n} states'} {'ok' if (path is not None) == wanted else 'WRONG'}")
    if path: print('    ' + '; '.join(path))

show('all rules', [], False)
show('where step 4 does not read the record', ['record'], True)
show('the same, where the note is never lost', ['record'], True, True)
show('without the orders of triggers among the noted orders', ['triggers noted'], True)
show('without the gate', ['gate'], True)
show('without the test on other places at a kept share', ['keep'], True)
show('without the test on triggers at a kept share', ['trigger'], True)
show('without the test of step 4 at a newcomer, which is not used', ['store new'], False)
show('without the test at the birth of a newcomer', ['birth'], True)
sys.exit(0 if ok else 1)
