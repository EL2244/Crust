#!/usr/bin/env python3
"""Nunatak's move (refresh and repair): an exhaustive search of its rules, and the figures of the proof.

Run: python3 nunatak-refresh.py   (about three minutes; exit code 0 if each case ends as wanted)

Committee 0 holds the key. Committees 1 and 2 are targets, in a chain or a fork, each with or without
a newcomer. The network delivers or drops anything. Checks on pieces, tags and signatures are sound.
With three committees and all rules a run has one step before the store, which only gives the adversary more.
Control of a machine is a read and a loss. Under all rules the model is generous to the adversary in five ways: a description
may list a key of its own, a place joins before all three are born, a survivor hands its piece to a played newcomer as soon as it joins,
a read in a run shows the shift before the peers have joined, and a birth leaves other waiting places alive. With a rule taken out the model
is strict in all five, so each printed trace is a shortest run in the order of the steps.
open:   a number that the adversary can play in a run, or whose run secrets it reads, is exposed in the source too.
hidden: within one exposed number for each committee, the key is no linear function of what was read.
kept:   if each committee has at most one faulty place (lost or open) while its trigger is the highest, each sound place
        of the committee with the highest trigger stores the sharing of its first trigger.
held:   under the same premise, two places hold one sharing or are still in its run. If it fails, the key is gone.
"""
import sys
from collections import deque
from functools import lru_cache
from math import comb, log2, sqrt
from multiprocessing import get_context

P = 101
RUN, ECHO, ACK = '01', 'EF', 'AB'      # in run r with its secrets; echo sent; stored and acknowledged
LIVE = 'b01EFAB'                       # n unborn, b born, x erased, o the adversary's own; lower case after a loss
LOST = {'b': 'k', '0': 'p', '1': 'q', 'E': 'p', 'F': 'q', 'A': 'u', 'B': 'v'}

def model(src, new, runs, opt='', losses=1, budget=1):
    # src[c] = (committee, run) that c moves from; new[c] = the newcomer's number or None; runs[c] = number of runs
    C, strict = len(src), bool(opt)
    short = C > 2 and not strict
    var = {('s', j): j for j in range(3)}
    for c in range(1, C):
        for r in range(runs[c]):
            for j in range(2): var[('z', c, r, j)] = len(var)
    def piece(c, r, j):
        v = [0]*len(var)
        while c:
            if j < 2: v[var[('z', c, r, j)]] += 1
            else: v[var[('z', c, r, 0)]] -= 1; v[var[('z', c, r, 1)]] -= 1
            c, r = src[c]
        v[j] += 1
        return v
    @lru_cache(None)
    def add(know, atoms):                # the span of what was read, in reduced form modulo a prime
        m = [list(r) for r in know]
        for a in atoms:
            if a[0] == 'p': m.append(piece(*a[1:]))
            elif a[0] == 'z': m += [[int(x == var[('z', a[1], a[2], j)]) for x in range(len(var))] for j in range(2)]
            else: m.append([1, 1, 1] + [0]*(len(var) - 3))
        k = 0
        for col in range(len(var)):
            q = next((i for i in range(k, len(m)) if m[i][col] % P), None)
            if q is None: continue
            m[k], m[q] = m[q], m[k]
            m[k] = [x*pow(m[k][col], -1, P) % P for x in m[k]]
            for i in range(len(m)):
                if i != k: m[i] = [(x - m[i][col]*y) % P for x, y in zip(m[i], m[k])]
            k += 1
        return tuple(map(tuple, m[:k]))
    leaks = lambda know: add(know, frozenset({('key',)})) == know
    put = lambda t, i, v: t[:i] + (v,) + t[i+1:]
    sub = lambda s, i, v: s[:i] + v + s[i+1:]
    others = lambda i: [j for j in range(3) if j != i]
    E = frozenset()
    # pl: places; sent: ('j'|'e'|'a', c, r, i) messages out; lk: link keys known; ex: exposed; early: exposed before it
    # stored; trig: (c, r) in order; know: what was read; gone: machines lost
    start = (('AAA',) + ('nnn',)*(C - 1), E, E, E, E, ((0, 0),), (), E)
    def within(ex): return all(len({i for (d, i) in ex if d == c}) <= budget for c in range(C))
    def learn(sent, lk, know, k):       # what a played number receives from the peers that joined
        k = set(k)
        for (c, i) in lk:
            for r in range(runs[c]):
                if 'keepkey' in opt and ('j', c, r, i) in sent: continue     # a late key opens no run of the true place
                js = [j for j in others(i) if ('j', c, r, j) in sent]
                full = len(js) + sum((c, j) in lk for j in others(i) if j not in js) == 2     # all three places are in the run
                if full: k.add(('z', c, r))
                if new[c] == i and (full or not strict): k |= {('p',) + src[c] + (3 - i - j,) for j in js}
        return add(know, frozenset(k))
    def show(st, i, lost):               # a read of machine i, or of its lost device
        pl, sent, lk, ex, early, trig, know, gone = st
        lk, ex, early, k = set(lk), set(ex), set(early), set()
        for c in range(C):
            s = pl[c][i]
            if s not in ('kpquv' if lost else LIVE): continue
            ex.add((c, i))
            if s in 'ABuv':
                r = int(s in 'Bv'); k |= {('p', c, r, j) for j in others(i)}
                if c and 'lasting' in opt: k.add(('z', c, r))
                if c and 'keepkey' in opt: lk.add((c, i))
            else:
                lk.add((c, i)); early.add((c, i))
                if new[c] == i and 'noguest' not in opt: ex.add((src[c][0], i))
                r = int(s in '1Fq')
                if s in '0Ep1Fq' and (not strict or all(('j', c, r, j) in sent for j in range(3))): k.add(('z', c, r))
        if not within(ex): return None
        lk = frozenset(lk)
        return (pl, sent, lk, frozenset(ex), frozenset(early), trig, learn(sent, lk, know, k), gone)
    def steps(st):
        pl, sent, lk, ex, early, trig, know, gone = st
        def to(p, m=None, t=trig):
            s2 = sent | {m} if m else sent
            return (p, s2, lk, ex, early, t, learn(s2, lk, know, ()) if lk and m else know, gone)
        for i in range(3):
            for lost in (False, True) if i in gone else (False,):
                n = show(st, i, lost)
                if n and n != st: yield ('read-lost' if lost else 'read', i), n
            if len(gone) < losses and i not in gone and any(pl[c][i] in LIVE for c in range(C)):
                yield ('lose', i), (tuple(sub(p, i, LOST.get(p[i], p[i])) for p in pl),) + st[1:7] + (gone | {i},)
            for c in range(1, C):
                s, (d, q) = pl[c][i], src[c]
                holds = pl[d][i] == ACK[q]
                has = lambda kind, r: all((kind, c, r, j) in sent or (c, j) in lk for j in others(i))
                if s == 'n':
                    if (holds and new[c] != i) or (new[c] == i and pl[d][i] not in LIVE):
                        p2 = tuple(sub(p, i, 'x') if strict and p[i] in 'b01EF' else p for p in pl)
                        yield ('birth', c, i), to(put(p2, c, sub(pl[c], i, 'b')))
                    e2 = ex | {(c, i), (d, i)}
                    if within(e2) and not strict:
                        l2 = lk | {(c, i)}; p2 = put(pl, c, sub(pl[c], i, 'o'))
                        k2 = {('p', d, q, j) for j in others(i)} if new[c] != i else E
                        yield ('listed-key', c, i), (p2, sent, l2, e2, early, trig, learn(sent, l2, know, k2), gone)
                if s in 'b01EF': yield ('give-up', c, i), to(put(pl, c, sub(pl[c], i, 'x')))
                if s in '01EF' and runs[c] > 1: yield ('abort', c, i), to(put(pl, c, sub(pl[c], i, 'b')))
                for r in range(runs[c]):
                    if s == 'b' and ('j', c, r, i) not in sent and (holds or new[c] == i) and not (strict and 'n' in pl[c]):
                        yield ('join', c, r, i), to(put(pl, c, sub(pl[c], i, (ECHO if short else RUN)[r])), ('j', c, r, i))
                    if s == RUN[r] and has('j', r): yield ('echo', c, r, i), to(put(pl, c, sub(pl[c], i, ECHO[r])), ('e', c, r, i))
                    if s == ECHO[r] and has('j' if short else 'e', r):
                        p2 = put(pl, c, sub(pl[c], i, ACK[r]))
                        if 'printed' in opt and p2[d][i] in LIVE: p2 = put(p2, d, sub(p2[d], i, 'x'))
                        yield ('store', c, r, i), to(p2, ('a', c, r, i))
                    if s == ACK[r] and (has('a', r) or ('macs' in opt and (c, i) in ex - early)):
                        p2 = list(pl)
                        for e in range(C):
                            if p2[e][i] in LIVE and (e < c or (p2[e][i] in 'b01EF' and src[e][0] < c and 'keeptarget' not in opt)): p2[e] = sub(p2[e], i, 'x')
                        t2 = trig if not has('a', r) or any(t[0] == c for t in trig) else trig + ((c, r),)
                        if tuple(p2) != pl or t2 != trig: yield ('erase', c, i), to(tuple(p2), None, t2)
    def faulty(st, c, i): return st[0][c][i] in 'kpquvo' or (c, i) in st[4]
    def over(st): return sum(faulty(st, max(st[5])[0], i) for i in range(3)) > 1
    def held(st): return any(sum(x in (RUN[r], ECHO[r], ACK[r]) for x in st[0][c]) >= 2 for c in range(C) for r in range(runs[c]))
    def kept(st):
        c, r = max(st[5])
        return all(faulty(st, c, i) or st[0][c][i] == ACK[r] for i in range(3))
    # A node is a state and a mark that the premise on faulty places has failed on the way to it.
    tests = {'open': lambda st, out: all((src[c][0], i) in st[3] for (c, i) in st[2]),
             'hidden': lambda st, out: not leaks(st[6]),
             'kept': lambda st, out: out or kept(st), 'held': lambda st, out: out or held(st)}
    seen, todo, fail = {(start, False): None}, deque([(start, False)]), {}
    while todo:
        node = todo.popleft()
        st, out = node
        for k, t in tests.items():
            if k not in fail and not t(st, out):
                path, x = [], node
                while seen[x]: path.append('-'.join(map(str, seen[x][0]))); x = seen[x][1]
                fail[k] = ' '.join(reversed(path))
        if opt and want.get(opt, set()) <= set(fail): break
        for a, n in steps(st):
            n = (n, out or over(n))
            if n not in seen: seen[n] = (a, node); todo.append(n)
    return len(seen), fail

want = {'printed': {'held'}, 'macs': {'held'}, 'lasting': {'hidden'}, 'noguest': {'hidden'},
        'keepkey': {'hidden'}, 'keeptarget': {'open'}, 'two': {'hidden'}}
cases = []
def case(name, src, new, runs, opt='', **kw): cases.append((name, src, new, runs, opt, kw))
def play(c):
    name, src, new, runs, opt, kw = c
    n, fail = model(src, new, runs, opt, **kw)
    good = want[opt] <= set(fail) if opt else not fail
    out = [(f"control, {name}: " if opt else f"{name}: {n} states, ") + f"fails: {sorted(fail)} {'ok' if good else 'NOT AS WANTED'}"]
    return good, out + [f"    {k}: {fail[k]}" for k in sorted(want.get(opt, fail)) if k in fail]

two, chain, fork = [None, (0, 0)], [None, (0, 0), (1, 0)], [None, (0, 0), (0, 0)]
for l in (None, 0): case(f"one move, two losses, newcomer {l}", two, [None, l], [1, 1], losses=2)
for l in (None, 0): case(f"one move with a retry, newcomer {l}", two, [None, l], [1, 2], losses=int(l == 0))
for name, s in (("chain", chain), ("fork", fork)):
    for l1, l2 in ((None, None), (None, 0), (0, None), (0, 0)):
        lost = int(name == "chain" or (l1, l2) != (None, None))
        case(f"{name} of two moves, newcomers {l1}, {l2}, losses {lost}", s, [None, l1, l2], [1, 1, 1], losses=lost)
case("chain of two moves, newcomers 0, 1, losses 2", chain, [None, 0, 1], [1, 1, 1], losses=2)
case("the old share goes when the new one is stored, with no read", two, [None, None], [1, 1], 'printed', budget=0)
case("acknowledgements under pair keys, in a repair", two, [None, 0], [1, 1], 'macs')
case("parts under keys that last", two, [None, None], [1, 1], 'lasting')
case("a newcomer counted in the new committee only", two, [None, 0], [1, 1], 'noguest')
case("the link key stays after the acknowledgement, in a repair", two, [None, 0], [1, 2], 'keepkey')
case("a waiting target outlives its source", fork, [None, None, None], [1, 1, 1], 'keeptarget', losses=0)
case("two exposed numbers", two, [None, None], [1, 1], 'two', budget=2)
with get_context("fork").Pool(4) as pool: done = pool.map(play, cases, 1)
ok = all(g for g, _ in done)
print("\n".join(x for _, o in done for x in o))

print("terms for strings of 32 bytes, five a move, log2, at 2^15 moves and 2^80 honest calls")
Nm, n = 15, 80
print(f"  classical, 2^128 calls: {log2(5) + Nm + 128 - 256:.1f}")
for lq, ld in ((96, 64), (128, 40), (128, 64)):
    print(f"  Q = 2^{lq}, D = 2^{ld}: {2*log2(2*sqrt(2.0**(lq + ld)) + sqrt(2.0**n)) + log2(5) + Nm - 256:.1f}")
print("bits lost by guessing the exposed numbers of E committees, at most phi of them exposed")
for Ec, phi in ((2, 2), (12, 12), (12, 2), (365, 365), (365, 4), (2**15, 4)):
    full = sum(comb(Ec, j)*3**j for j in range(phi + 1))
    assert phi < Ec or full == 4**Ec
    print(f"  E = {Ec}, phi = {phi}: {log2(full):.1f}")

q, lo = 8380417, 512 + 16*196
def tops(sig, low):     # top values for which the early test keeps one coefficient inside the window of (T1)
    k = 0
    for t in range((q - 1 >> low) + 1):
        a = (sig + (t << low)) % q; b = a if t == q - 1 >> low else a + (1 << low) - 1
        w = 1 if t == q - 1 >> low else 1 << low
        k += w if a >= lo and b < q - lo else 0
    return k
vals = [tops(s, 7) for s in list(range(4096, 4096 + 128)) + list(range(0, q, 65521))]
print(f"early test, one coefficient: passing values of the other piece, least {min(vals)}, most {max(vals)}, of {q}")
print(f"  over 1536 coefficients the chance moves by a factor up to {(max(vals)/min(vals))**1536:.4f}")
ok &= min(vals) < max(vals)
flat = {tops(s, 0) for s in (4096, 4097, 4160)}
print(f"  control, the test on the whole value: {sorted(flat)}")
ok &= flat == {q - 2*lo}

kem, sig, pc = 6*1568, 4627, 8096      # a broadcast counts once; three signed rounds, with none from party 0 in round 1
refresh = 96 + kem + 6*(32 + 32) + 6*(64 + 32) + 8*sig
print(f"bytes sent: refresh {refresh}, of which signatures {8*sig}; repair {refresh + 2*(pc + 32 + 64) + 1952 + 4416}")
sys.exit(0 if ok else 1)
