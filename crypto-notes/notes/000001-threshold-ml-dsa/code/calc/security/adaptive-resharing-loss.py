#!/usr/bin/env python3
"""Exhaustive search of the erasure rule: is the key ever lost?

Run: python3 adaptive-resharing-loss.py   (a few minutes; exit code 0 if each case ends as wanted)

N machines hold one place in each committee, and committee 0 holds the key. The adversary
is the network and the coordinator: it picks the source and the dealers of each run,
delivers or drops each message, crashes machines (memory is lost), controls places (F),
destroys disks (L) and reads places. At most f places of a committee are controlled or read,
and at most g are controlled or destroyed in a committee that gets a leading trigger. Control stands
for a read before the trigger. The key is lost if no committee has T places that store their
share and are not controlled, since the network can drop and a crash clears a share in memory.
A place is: k keyed, c share in memory, d share on disk, e echo sent, p marked, x erased.
The checks on shares are taken as sound: a false dealing ends the run. Traces are printed
up to a renaming of the machines at each step.
"""
import sys, itertools
from collections import deque
from multiprocessing import Pool

def search(N, T, f, g, orders, rule, wrap=None, limit=30_000_000):
    K, held, none = len(orders), 'dep', frozenset()
    # places, (source, dealers) of each run, who has dealt, triggers (1 leading, 2 not), echoes out with no share behind them, places read
    start = (tuple('p'*N if k == 0 else 'k'*N for k in range(K)), (None,)*K, (0,)*K,
             tuple(int(k == 0) for k in range(K)), (none,)*K, (none,)*K)
    rep = lambda t, k, v: t[:k] + (v,) + t[k+1:]
    put = lambda s, k, i, v: rep(s, k, s[k][:i] + v + s[k][i+1:])
    def steps(st):
        places, run, dealt, cert, out, read = st
        to = lambda k, i, v, echo=False: (put(places, k, i, v), run, dealt, cert, rep(out, k, out[k] | {i}) if echo else out, read)
        for k in range(K):
            faulty = sum(s in 'FL' for s in places[k])
            exposed = sum(s == 'F' or i in read[k] for i, s in enumerate(places[k]))
            room = faulty < g or cert[k] != 1
            twin = 3 - k if rule == 'echo-names-no-run' and k else None      # the machine's echo in the other run counts, whatever key it is under
            for i, s in enumerate(places[k]):
                if s in 'FLx': continue
                if room and (exposed < f or i in read[k]): yield ('control', k, i), to(k, i, 'F')
                if room and s in held and K == 2: yield ('lose-disk', k, i), to(k, i, 'L', s in 'ep')
                if K == 2 and i not in read[k] and exposed < f and (cert[k] or rule == 'early-read-counts-as-sound'):
                    yield ('read', k, i), st[:5] + (rep(read, k, read[k] | {i}),)
                if k == 0: continue
                if s == 'k' and run[k] and dealt[k] == sum(1 << j for j in run[k][1]): yield ('compute', k, i), to(k, i, 'c')
                if s == 'c':
                    yield ('store', k, i), to(k, i, 'e' if i in out[k] else 'd')
                    yield ('crash', k, i), to(k, i, 'x')
                    if rule == 'echo-before-store' and i not in out[k]: yield ('echo-early', k, i), to(k, i, 'c', True)
                if s == 'd': yield ('echo', k, i), to(k, i, 'e')
                if s in 'kd': yield ('give-up', k, i), to(k, i, 'x')        # no echo has left
                if s == 'e' and all(t in 'epF' or j in out[k] or j in read[k] or (twin and places[twin][j] in 'ep')
                                    for j, t in enumerate(places[k])):
                    yield ('mark', k, i), to(k, i, 'p')
                if s == 'e' and rule == 'timer-after-echo' and not cert[k]: yield ('timer', k, i), to(k, i, 'x', True)
            if k and run[k] is None:
                for src in range(K):
                    if cert[src] and orders[src] < orders[k]:
                        for S in itertools.combinations(range(N), T):
                            yield ('open', k, src, S), (places, rep(run, k, (src, S))) + st[2:]
            if run[k]:
                src, S = run[k]
                for j in S:
                    if not dealt[k] >> j & 1 and (places[src][j] in held + 'F' or j in read[src]):
                        ns = put(places, src, j, 'x') if rule == 'erase-after-dealing' and places[src][j] in held else places
                        yield ('deal', k, j), (ns, run, rep(dealt, k, dealt[k] | 1 << j)) + st[3:]
                leads = not any(cert[j] and orders[j] > orders[k] for j in range(K))
                if not cert[k] and dealt[k] == sum(1 << j for j in S) and not (leads and faulty > g):
                    ok = 'depF' if rule == 'trigger-without-mark' else 'pF'
                    if sum(s in ok or i in read[k] for i, s in enumerate(places[k])) >= T or (
                            rule == 'old-places-approve' and sum(s in held + 'F' for s in places[src]) >= T):
                        yield ('trigger', k), (places, run, dealt, rep(cert, k, 2 - leads), out, read)
        for k in range(K):
            for i in range(N) if cert[k] else []:
                ns = places
                for j in range(K):
                    lower = orders[j] < orders[k]
                    if rule == 'erase-on-any-trigger': lower = j != k
                    if rule == 'erase-on-equal-order': lower = orders[j] <= orders[k] and j != k
                    if lower and ns[j][i] not in 'FLx': ns = put(ns, j, i, 'x')
                if ns != places: yield ('see-trigger', k, i), (ns,) + st[1:]
    def lost(st):       # with leases all places may be locked at once, and one opens on wrap + 1 parts of sound peers
        opens = lambda row: wrap is None or sum(s in held for s in row) - 1 > wrap
        return all(sum(s in held for s in row) < T or not opens(row) for row in st[0])
    def invariant(st):  # each sharing with a trigger of the greatest order is held by all sound places
        top = max(orders[k] for k in range(K) if st[3][k])
        return all(s in held + 'FL' for k in range(K) if st[3][k] and orders[k] == top for s in st[0][k])
    def canon(st):      # machines are alike, so states are taken up to renaming
        places, run, dealt, cert, out, read = st
        best = sorted(range(N), key=lambda i: [(places[k][i], bool(run[k]) and i in run[k][1], dealt[k] >> i & 1,
                                                i in out[k], i in read[k]) for k in range(K)])
        new = {i: n for n, i in enumerate(best)}
        return (tuple(''.join(r[i] for i in best) for r in places),
                tuple(r and (r[0], tuple(sorted(new[i] for i in r[1]))) for r in run),
                tuple(sum(1 << new[i] for i in range(N) if m >> i & 1) for m in dealt), cert,
                tuple(frozenset(new[i] for i in e) for e in out), tuple(frozenset(new[i] for i in e) for e in read))
    seen, todo, broken = {start: None}, deque([start]), False
    while todo:
        st = todo.popleft()
        broken |= not invariant(st)
        if lost(st):
            path = []
            while seen[st]: a, st = seen[st]; path.append(a)
            return 'LOST', len(seen), path[::-1]
        for a, ns in steps(st):
            ns = canon(ns)
            if ns not in seen: seen[ns] = (a, st); todo.append(ns)
        if len(seen) > limit: return 'NOT FINISHED', len(seen), None
    return ('kept, but the invariant fails' if broken else 'kept'), len(seen), None

if __name__ == '__main__':
    # N, T, f, g, order numbers, rule, degree of the wrapping key's sharing.
    # Reads and lost disks are played apart from control on two committees alone.
    cases = [
        (3, 2, 1, 1, (0, 1, 2), 'rule', 'kept'), (3, 2, 1, 1, (0, 1, 1), 'rule', 'kept'),
        (3, 2, 1, 1, (0, 1), 'rule', 'kept'), (3, 3, 2, 0, (0, 1, 2), 'rule', 'kept'),
        (4, 3, 2, 1, (0, 1), 'rule', 'kept'), (4, 2, 1, 2, (0, 1), 'rule', 'kept'),
        (4, 2, 1, 1, (0, 1), 'rule', 1, 'kept'), (4, 2, 1, 1, (0, 1), 'rule', 2, 'LOST'),
        (3, 2, 1, 2, (0, 1), 'rule', 'LOST'),      # g above N - T
        (4, 2, 2, 2, (0, 1), 'rule', 'LOST'),      # f = T: a false trigger
        (3, 2, 1, 1, (0, 1), 'early-read-counts-as-sound', 'LOST'),
        (4, 3, 2, 0, (0, 1), 'early-read-counts-as-sound', 'LOST'),      # N - T + 1 early reads and no other fault
        (4, 3, 1, 0, (0, 1), 'early-read-counts-as-sound', 'kept, but the invariant fails'),
        (3, 2, 1, 0, (0, 1), 'erase-after-dealing', 'LOST'),
        (3, 2, 1, 1, (0, 1), 'trigger-without-mark', 'LOST'),
        (3, 2, 1, 0, (0, 1), 'old-places-approve', 'LOST'),
        (3, 2, 1, 1, (0, 1), 'echo-before-store', 'LOST'),
        (3, 2, 1, 1, (0, 1, 1), 'echo-names-no-run', 'LOST'),
        (3, 2, 1, 1, (0, 1), 'timer-after-echo', 'LOST'),
        (3, 2, 1, 0, (0, 1), 'erase-on-any-trigger', 'LOST'),
        (3, 2, 1, 0, (0, 1, 1), 'erase-on-equal-order', 'LOST'),
    ]
    bad = 0
    found = Pool(4).starmap(search, [c[:-1] for c in cases], 1)
    for (N, T, f, g, orders, rule, *wrap, want), (got, n, path) in zip(cases, found):
        print(f'{T} of {N}, f={f}, g={g}, orders {orders}, {rule}, wrap {wrap}: {got} ({n} states), wanted {want}',
              'ok' if got == want else 'MISMATCH')
        if path: print('   ', ' '.join('-'.join(map(str, a)).replace(' ', '') for a in path))
        bad += got != want
    sys.exit(bad)
