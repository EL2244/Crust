#!/usr/bin/env python3
"""Exhaustive search of the erasure rule: a retry of a resharing on the same places.

Run: python3 adaptive-resharing-retry.py   (about two minutes; exit code 0 if each case ends as wanted)

One old committee, one new committee, and two sharings on the places of the new one. A place that
is read before the committee's first trigger is faulty, and one that is read later is sound.
each: every trigger is whole. first: the first trigger's sharing stays with all sound places.
kept: some sharing has T sound holders. The model has one source, whose dealing is one step, and no control or crash of a machine.
"""
import sys
from collections import deque

def model(N, T, f, g, opt=''):
    # old: p holds, x erased; ro: old places read. new place: a alive, x erased, L lost; rd: 0 unread, 1 read early (faulty), 2 read late (sound)
    # sh[r][i]: k none, d stored, e echoed, p marked.  trig: tuple of sharings in order of their triggers. fake: forged trigger exists
    start = ('p'*N, frozenset(), 'a'*N, (0,)*N, ('k'*N, 'k'*N), (False, False), (), False)
    put = lambda s, i, v: s[:i] + v + s[i+1:]
    def steps(st):
        old, ro, pl, rd, sh, dealt, trig, fake = st
        faulty = sum(pl[i] == 'L' or rd[i] == 1 for i in range(N))
        exposed = sum(x > 0 for x in rd)
        for i in range(N):
            if old[i] == 'p' and i not in ro and len(ro) < f: yield ('read-old', i), (old, ro | {i}, pl, rd, sh, dealt, trig, fake)
            if (trig or fake) and old[i] == 'p': yield ('old-sees-trigger', i), (put(old, i, 'x'), ro, pl, rd, sh, dealt, trig, fake)
            if pl[i] != 'a': continue
            if fake: yield ('new-sees-forged-trigger', i), (old, ro, put(pl, i, 'x'), rd, sh, dealt, trig, fake)
            if not rd[i] and exposed < f and (trig or faulty < g):
                yield ('read-new', i), (old, ro, pl, rd[:i] + ((2 if trig else 1),) + rd[i+1:], sh, dealt, trig, fake)
            if faulty < g and rd[i] != 1: yield ('lose-disk', i), (old, ro, put(pl, i, 'L'), rd, sh, dealt, trig, fake)
            if all(sh[r][i] in 'kd' for r in (0, 1)): yield ('give-up', i), (old, ro, put(pl, i, 'x'), rd, sh, dealt, trig, fake)
            for r in (0, 1):
                s = sh[r][i]
                def to(v, other=None):
                    n = list(sh); n[r] = put(sh[r], i, v)
                    if other: n[1-r] = put(sh[1-r], i, other)
                    return (old, ro, pl, rd, tuple(n), dealt, trig, fake)
                if s == 'k' and dealt[r]:
                    if 'replace' in opt and sh[1-r][i] in 'dep':
                        yield ('store-over', r, i), to('d', 'k' if sh[1-r][i] == 'd' else 'o')   # o: echo out, share gone
                    else: yield ('store', r, i), to('d')
                if s == 'd': yield ('echo', r, i), to('e')
                if s == 'e' and all(sh[r][j] in 'epo' or rd[j] or ('echo-names-no-sharing' in opt and sh[1-r][j] in 'ep')
                                    for j in range(N)): yield ('mark', r, i), to('p')
        for r in (0, 1):
            if not dealt[r] and (r == 0 or dealt[0]) and sum(old[i] == 'p' or i in ro for i in range(N)) >= T:
                yield ('deal', r), (old, ro, pl, rd, sh, dealt[:r] + (True,) + dealt[r+1:], trig, fake)
            if dealt[r] and r not in trig and sum((sh[r][i] == 'p' and pl[i] == 'a') or rd[i] > 0 for i in range(N)) >= T:
                yield ('trigger', r), (old, ro, pl, rd, sh, dealt, trig + (r,), fake)
        if not fake and len(ro) >= T: yield ('forge-trigger-for-own-committee',), (old, ro, pl, rd, sh, dealt, trig, True)
    def sound(st, i): return st[2][i] != 'L' and st[3][i] != 1
    def holds(st, r, i): return st[2][i] == 'a' and st[4][r][i] in 'dep'
    tests = {
        'each': lambda st: st[7] or all(holds(st, r, i) for r in st[6] for i in range(N) if sound(st, i)),
        'first': lambda st: st[7] or not st[6] or all(holds(st, st[6][0], i) for i in range(N) if sound(st, i)),
        'kept': lambda st: st[0].count('p') >= T or any(sum(holds(st, r, i) and st[3][i] != 1 for i in range(N)) >= T for r in (0, 1)),
    }
    seen, todo, fail = {start: None}, deque([start]), {}
    while todo:
        st = todo.popleft()
        for k, t in tests.items():
            if k not in fail and not t(st):
                p, s = [], st
                while seen[s]: a, s = seen[s]; p.append('-'.join(map(str, a)))
                fail[k] = ' '.join(p[::-1])
        for a, ns in steps(st):
            if ns not in seen: seen[ns] = (a, st); todo.append(ns)
    return len(seen), fail

bad = 0
for N, T, f, g, opt, want in [(3, 2, 1, 0, '', {'each'}), (3, 2, 1, 1, '', {'each'}), (3, 3, 2, 0, '', {'each'}),
                              (3, 2, 0, 1, '', set()), (3, 2, 1, 1, 'replace', {'each', 'first', 'kept'}),
                              (3, 2, 1, 1, 'echo-names-no-sharing', {'each', 'first', 'kept'}),
                              (3, 2, 2, 0, '', {'each', 'kept'})]:
    n, fail = model(N, T, f, g, opt)
    print(f'{T} of {N}, f={f}, g={g} [{opt}], {n} states, fails:', sorted(fail), 'ok' if set(fail) == want else 'MISMATCH')
    for k in sorted(fail): print('   ', k, ':', fail[k])
    bad += set(fail) != want
sys.exit(bad)
