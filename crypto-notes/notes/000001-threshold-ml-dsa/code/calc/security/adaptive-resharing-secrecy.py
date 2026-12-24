#!/usr/bin/env python3
"""Exhaustive search of the erasure rule: does a mobile reader ever hold the key?

Run: python3 adaptive-resharing-secrecy.py   (a few minutes; exit code 0 if each case ends as wanted)

N machines, a chain of two or three committees on the same machines, shares of degree d. Each
dealer deals its share times its Lagrange weight. A point dealt from place (k-1, j) to place
(k, i) travels under an ideal pair key, and the adversary records it. It opens if either place was
read in clear, or to both lasting keys of the two machines. A read shows what the machine holds at
that moment. Shares and points are linear forms, and the key is read if it lies in their span.
A place is: n no key, k keyed, h holds its share, l locked (share and keys wrapped, the
parts for the others' wrapping keys open to a reader), r locked and asking, x erased.
Budget 'place': at most f places of each committee are read during their lives.
Budget 'window': at most f places are read in the window of each committee, which closes
when N - g erasure receipts are in (and, with leases, the leases have run out).
A read place may send a false receipt and give its parts away.
Options: free (a closed committee's place is read at no charge), inflight (answers to a request
for parts are recorded and held back), expire (the request's key dies with the lease),
backup (an erased place's state survives under the shared key alone), rwrapped (the
receipt lies under the shared key). With f = 0 and no free reads the search also tests that the first
window can still close from each state (else STUCK). The model has no fork, retry or control of a machine.
"""
import sys, itertools
from collections import deque
from functools import lru_cache
from multiprocessing import Pool

Q = 8380417

@lru_cache(None)
def spans(N, d, S, shares, points):
    """Is the key in the span of these shares (k, i) and dealt points (k, j, i)? Column 0 is the key."""
    size = 1 + d + sum(d * len(s) for s in S if s)
    def at(zero, first, x):
        row = list(zero)
        for t in range(d): row[first + t] = (row[first + t] + x ** (t + 1)) % Q
        return row
    share = {(0, i): at([1] + [0] * (size - 1), 1, i + 1) for i in range(N)}
    point, first = {}, 1 + d
    for k in range(1, len(S)):
        for j in S[k] or ():
            L = 1
            for m in S[k]: L = L if m == j else L * (m + 1) * pow(m - j, -1, Q) % Q
            point.update({(k, j, i): at([L * a % Q for a in share[k-1, j]], first, i + 1) for i in range(N)})
            first += d
        if S[k]: share.update({(k, i): [sum(point[k, j, i][c] for j in S[k]) % Q for c in range(size)] for i in range(N)})
    rows = [share[s] for s in shares if s in share] + [point[p] for p in points]
    for c in range(1, size):
        p = next((r for r in rows if r[c]), None)
        if p is None: continue
        rows.remove(p); inv = pow(p[c], -1, Q)
        rows = [[(a - r[c] * inv * b) % Q for a, b in zip(r, p)] if r[c] else r for r in rows]
    return any(r[0] for r in rows)

def search(N, d, f, g, K, keys, budget, gate, wrap, ext='', limit=6_000_000):
    T = d + 1
    # state: places, S of each run, dealt, known dk, known shares, known parts, read sets, receipts, closed
    start = (tuple('h'*N if k == 0 else 'n'*N for k in range(K)), (None,)*K, (0,)*K,
             frozenset(), frozenset(), frozenset(), (frozenset(),)*K, (frozenset(),)*K, (False,)*K)
    rep = lambda t, k, v: t[:k] + (v,) + t[k+1:]
    put = lambda s, k, i, v: rep(s, k, s[k][:i] + v + s[k][i+1:])
    def wins(st):
        places, S, dealt, dk, sh, parts, *_ = st
        dk, sh = set(dk), set(sh)
        for (k, i) in [(k, i) for k in range(K) for i in range(N)]:      # a wrapped place that was read opens
            if wrap is not None and ('w', k, i) in parts and sum((k, i, j) in parts for j in range(N)) > wrap:
                dk.add((k, i)); sh.add((k, i))
        got = frozenset((k, j, i) for k in range(1, K) for j in S[k] or () for i in range(N) if dealt[k] >> j & 1 and (
            (k-1, j) in dk or (k, i) in dk or {('host', j), ('host', i)} <= dk))
        return spans(N, d, S, frozenset(sh), got)
    def steps(st):
        places, S, dealt, dk, sh, parts, read, rec, closed = st
        cert = [k == 0 or all(s in 'hlrx' for s in places[k]) for k in range(K)]   # all stored
        for i in range(N):                                                      # a read of machine i
            nr, ok = list(read), True
            for k in range(K):
                live = places[k][i] in 'khlr'
                if live and (budget == 'place' or not closed[k]): nr[k] = nr[k] | {i}; ok &= len(nr[k]) <= f
            if ok:
                ndk, nsh, np_ = set(dk), set(sh), set(parts)
                if keys == 'host': ndk.add(('host', i))
                for k in range(K):
                    s = places[k][i]
                    if s in 'kh': ndk.add((k, i))
                    if s == 'h': nsh.add((k, i))
                    if wrap is not None and k + 1 < K and s in 'hlr':
                        np_ |= {(k, j, i) for j in range(N) if j != i}
                        if s == 'r': np_ |= {(k, i, j) for j in range(N) if ('rep', k, i, j) in parts}
                        if s in 'lr':
                            np_.add(('w', k, i))     # it may also ask, in i's name, each peer that has not erased
                            np_ |= {(k, i, j) for j in range(N) if j != i and places[k][j] in 'hlr'}
                ns = (places, S, dealt, frozenset(ndk), frozenset(nsh), frozenset(np_), tuple(nr), rec, closed)
                if ns != st: yield ('read', i), ns
        for k in range(K):
            for i in range(N):
                s = places[k][i]
                if 'free' in ext and closed[k] and s in 'hl':     # after the window, the old place is read at no charge
                    np_ = set(parts)
                    if wrap is not None:
                        np_ |= {(k, j, i) for j in range(N) if j != i}
                        if s == 'l': np_ |= {('w', k, i)} | {(k, i, j) for j in range(N) if j != i and places[k][j] in 'hl'}
                    ns = (places, S, dealt, dk | ({(k, i)} if s == 'h' else set()), sh | ({(k, i)} if s == 'h' else set()), frozenset(np_)) + st[6:]
                    if ns != st: yield ('read-old', k, i), ns
                if 'backup' in ext and wrap is not None and closed[k] and s == 'x' and ('w', k, i) not in parts:
                    yield ('read-backup', k, i), st[:5] + (parts | {('w', k, i)},) + st[6:]
                if 'inflight' in ext and s == 'l':   # it asks under a one-time key; live peers answer; the network records and withholds
                    yield ('ask', k, i), (put(places, k, i, 'r'),) + st[1:5] + (parts | {('rep', k, i, j) for j in range(N) if j != i and places[k][j] in 'hlr'},) + st[6:]
                if s == 'r':
                    if sum(j != i and (('rep', k, i, j) in parts or (k, i, j) in parts) for j in range(N)) > wrap:
                        yield ('unlock-late', k, i), (put(places, k, i, 'h'),) + st[1:5] + (frozenset(p for p in parts if p[:3] != ('rep', k, i)),) + st[6:]
                    if k + 1 < K and cert[k+1]:
                        yield ('erase', k, i), (put(places, k, i, 'x'),) + st[1:5] + (frozenset(p for p in parts if p[:3] != ('rep', k, i)), read, rep(rec, k, rec[k] | {i}), closed)
                if s == 'n' and cert[k-1] and (not gate or k < 2 or closed[k-2]):
                    yield ('key', k, i), (put(places, k, i, 'k'),) + st[1:]
                if s == 'k' and S[k] and dealt[k] == sum(1 << j for j in S[k]):
                    yield ('store', k, i), (put(places, k, i, 'h'),) + st[1:]
                if s in 'hl' and k + 1 < K and cert[k+1]:
                    yield ('erase', k, i), (put(places, k, i, 'x'),) + st[1:7] + ((rec if 'rwrapped' in ext and s == 'l' else rep(rec, k, rec[k] | {i})), closed)
                if i in read[k] and i not in rec[k] and k + 1 < K and cert[k+1]:
                    yield ('false-receipt', k, i), st[:7] + (rep(rec, k, rec[k] | {i}), closed)
                if wrap is not None and k + 1 < K and s == 'h': yield ('lock', k, i), (put(places, k, i, 'l'),) + st[1:]
                if wrap is not None and s == 'l':
                    able = sum(j != i and (places[k][j] in 'hlr' or (k, i, j) in parts) for j in range(N))
                    if able > wrap: yield ('unlock', k, i), (put(places, k, i, 'h'),) + st[1:]
            if k and S[k] is None and 'n' not in places[k]:
                for s_ in itertools.combinations(range(N), T): yield ('open', k, s_), (places, rep(S, k, s_)) + st[2:]
            if k and S[k]:
                for j in S[k]:
                    if not dealt[k] >> j & 1 and places[k-1][j] == 'h':
                        yield ('deal', k, j), (places, S, rep(dealt, k, dealt[k] | 1 << j)) + st[3:]
            if budget == 'window' and not closed[k] and k + 1 < K and cert[k+1] and len(rec[k]) >= (N - g if gate else 0):
                ns = places
                if wrap is not None: ns = rep(places, k, places[k].replace('h', 'l'))      # the leases run out
                np2 = parts
                if 'expire' in ext:     # mend: a one-time key dies with the lease
                    ns = rep(ns, k, ns[k].replace('r', 'l')); np2 = frozenset(p for p in parts if not (p[0] == 'rep' and p[1] == k))
                yield ('close', k), (ns,) + st[1:5] + (np2,) + st[6:8] + (rep(closed, k, True),)
    seen, todo = {start: None}, deque([start])
    reached, before = False, {}
    def trace(st):
        path = []
        while seen[st]: a, st = seen[st]; path.append(a)
        return path[::-1]
    while todo:
        st = todo.popleft()
        if wins(st): return 'KEY READ', len(seen), trace(st)
        reached |= all(s in 'hl' for s in st[0][K-1]) and all(s == 'x' for s in st[0][0])
        for a, ns in steps(st):
            if f == 0: before.setdefault(ns, []).append(st)
            if ns not in seen: seen[ns] = (a, st); todo.append(ns)
        if len(seen) > limit: return 'NOT FINISHED', len(seen), None
    if f == 0:      # the states from which some order of steps closes the first window
        able = {st for st in seen if st[8][0]}
        todo = deque(able)
        while todo:
            for st in before.get(todo.popleft(), ()):
                if st not in able: able.add(st); todo.append(st)
        for st in seen:
            if st not in able: return 'STUCK', len(seen), trace(st)
    return ('hidden' if reached else 'hidden, but the last committee is never reached'), len(seen), None

if __name__ == '__main__':
    # N, d, f, g, committees, keys, budget, receipts, degree of the wrapping key's sharing, options
    cases = [
        (3, 1, 1, 0, 3, 'place', 'place', False, None, '', 'hidden'),
        (3, 2, 2, 0, 2, 'place', 'place', False, None, '', 'hidden'),
        (3, 1, 1, 0, 2, 'host', 'place', False, None, '', 'KEY READ'),
        (3, 2, 2, 0, 2, 'host', 'place', False, None, '', 'KEY READ'),
        (3, 1, 2, 0, 2, 'place', 'place', False, None, '', 'KEY READ'),
        (3, 1, 1, 0, 3, 'place', 'window', True, None, 'free', 'hidden'),
        (3, 1, 1, 0, 2, 'place', 'window', False, None, 'free', 'KEY READ'),
        (4, 2, 1, 1, 2, 'place', 'window', True, None, 'free', 'hidden'),
        (4, 1, 1, 1, 2, 'place', 'window', True, None, 'free', 'KEY READ'),
        (5, 3, 1, 2, 2, 'place', 'window', True, None, 'free', 'hidden'),
        (5, 2, 1, 2, 2, 'place', 'window', True, None, 'free', 'KEY READ'),
        (4, 1, 1, 1, 2, 'place', 'window', True, 1, 'free inflight expire', 'hidden'),
        (4, 1, 1, 1, 2, 'place', 'window', True, 0, 'free', 'KEY READ'),
        (4, 1, 1, 1, 2, 'place', 'window', True, 1, 'free inflight', 'KEY READ'),
        (4, 1, 1, 1, 2, 'place', 'window', True, 1, 'free backup', 'KEY READ'),
        (4, 1, 0, 1, 2, 'place', 'window', True, 1, '', 'hidden'),
        (4, 1, 0, 1, 2, 'place', 'window', True, 1, 'rwrapped', 'STUCK'),
    ]
    bad = 0
    found = Pool(4).starmap(search, [c[:-1] for c in cases], 1)
    for (*a, want), (got, n, path) in zip(cases, found):
        print('N=%d d=%d f=%d g=%d committees=%d keys=%s budget=%s receipts=%s wrap=%s [%s]' % tuple(a),
              f': {got} ({n} states), wanted {want}', 'ok' if got == want else 'MISMATCH')
        if path: print('   ', ' '.join('-'.join(map(str, x)).replace(' ', '') for x in path))
        bad += got != want
    sys.exit(bad)
