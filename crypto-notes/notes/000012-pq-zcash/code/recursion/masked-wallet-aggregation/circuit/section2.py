#!/usr/bin/env python3
"""section2.py IMAGE : compares the circuit files with Section 2 of the page and Sections S1 and S3 of masked-wallet-aggregation-layouts.md.
It prints the counts beside those of formats.py, and the result of each test that the text states."""
import os, sys
from collections import Counter
from files import *
from build import slot_program, sampled, last, LA
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import formats as F
m = open(sys.argv[1], 'rb').read()
h, sec = sections(m)
U, V, S = Program(sec[4]), Program(sec[16]), Program(sec[15])
(DM, LC, NRB), order, st = read_schedule(sec[5])
bad = 0


def test(name, ok):
    global bad
    bad += not ok
    print('%-78s %s' % (name, 'holds' if ok else 'FAILS'))


def count(name, got, page):
    print('%-30s %s%s' % (name, got, '' if got == page else '   (formats.py: %s)' % (page,)))


print('digest', circuit_digest(m).hex(), 'bytes', len(m))
print('P_V: %d calls, %d hints, records of %d bytes; P_S: %d, %d, %d' % (V.ncall, V.nhint, V.rec, S.ncall, S.nhint, S.rec))
pos, ka, z = positions(U)
count('calls', U.ncall, F.CALLS), count('hints', U.nhint, F.HINTS), count('constraints', len(U.az) + len(U.fx), 10022)
count('positions', z, F.Z), count('factors, stages 5 to 1', [len(s[1]) for s in st[:0:-1]], F.STAGES[::-1])
print('wires %d, weighted %d, products %d, live sites %d' % (len(U.w), len(order), len(U.P), (U.ncall + 63) // 64 * 64))


def lanes_ok(P):
    seen = (P.w['t'] == 0) | (P.w['t'] == 3)
    ls = set(P.w['ln'][seen].ravel().tolist()) | set(P.fx['ln'].ravel().tolist())
    return all(l == NOL or l < 50 * P.ncall or (l % 2 == 0 and l % 50 < 48 and 12 * (l // 50 - P.ncall) + l % 50 // 4 < P.nhint) for l in ls)


for name, P in ('P_V', V), ('P_S', S), ('P', U):
    test(name + ' reads only lanes of calls and hints, and Out only at calls', lanes_ok(P))
    test(name + ': sums name earlier wires only', all(n is None or all(j < i for j in n[0]) and all(max(p) < i for p in n[1]) for i, n in enumerate(P.lists())))

named, t = V.lists(), V.w['t'].tolist()
words = {int(V.w['k'][i]): i for i in range(len(t)) if t[i] == 2}
readers = {k: [i for i, n in enumerate(named) if n and (words[k] in n[0] or any(words[k] in p for p in n[1]))] for k in range(4, 8)}
rows = {r[0] for r in readers.values() if len(r) == 1}
ok = len(rows) == 4 and rows <= set(V.az.tolist())
for k, r in readers.items():
    other = [j for j in named[r[0]][0] if j != words[k]]
    w, x = V.w[other[0]], V.w[r[0]]
    ok &= len(other) == 1 and x['nl'] == x['np'] == 0 and not V.kc[x['k']].any() and w['t'] == 0 and w['map'] == 0 and w['ln'].tolist() == [8 + 2 * k, NOL, NOL, NOL]
test('each anchor word is read by one constraint, which equates it with an In lane', ok)
test('no wire reads these four constraints', not any(n and (rows & set(n[0]) or any(rows & set(p) for p in n[1])) for n in named)
     and not rows & set(V.w['src'][V.w['t'] == 3].tolist()))
test('P is the union of P_V and P_S with the wires of the index, the bound and the table', slot_program(V, S).bytes() == sec[4] and h[14] == LA)

named = U.lists()
weighted, when, opened, ok = set(U.az.tolist()), {}, Counter(), True
last_weight = dict.fromkeys(weighted, -1)
clock = 0
for l in range(DM, -1, -1):
    expand, factors, start, other, total = st[l]
    for i in expand:
        clock += 1
        ok &= i not in when and named[i] is not None
        when[i] = clock
        for j in named[i][0]:
            last_weight[j] = clock
    clock += 1
    for e, u in enumerate(factors):
        last_weight[u] = clock
        for j in range(start[e], start[e + 1]):
            last_weight[other[j]] = clock
            ok &= total[j] in when
            opened[total[j], min(u, other[j]), max(u, other[j])] += 1
test('each weighted sum is expanded once, after everything that gives it weight', ok and all(named[i] is None or when.get(i, -2) > c for i, c in last_weight.items()))
test('the openings are the products of the expanded sums, each after its sum', ok and opened == Counter((i, min(p), max(p)) for i in when for p in named[i][1]))
test('the list of weighted wires is complete', set(last_weight) <= set(order) and order == sorted(set(order)))
test('five stages, at most 2^11 sites and 2^14 constraints', (DM, LC, NRB) == (5, F.LC, F.NRB) and len(pos) // 25 <= 2048 and len(U.az) + len(U.fx) <= 1 << NRB)

ok, pads = True, []
E = [len(s[1]) for s in st[1:]]
for i in range(h[12]):
    u = np.frombuffer(sec[0], '<u4', 60, 240 * i).tolist()
    a = np.frombuffer(sec[9], '<u8', 30, 240 * i).tolist()
    n, hb = u[3:5]
    lv = [u[12 + 8 * l:19 + 8 * l] for l in range(u[5])]
    ok &= (n, hb, lv) in [(x, y, [list(q[:7]) for q in r]) for x, y, r in F.FORMATS] and u[7] == z
    for l, ((R, nu, N, k), (_, _, tt, gq, gf, samples, rho)) in enumerate(zip(levels(n, hb, lv, z), lv)):
        c = a[5 * l:5 * l + 5]
        ok &= last(R, N, k, tt, gq, gf, rho - 1, c[0]) if rho else samples == R + 3 + 3 * (l == 0) and sampled(l == 0, R, nu, N, k, tt, gq, gf, *c[:3]) == tuple(c)
    PB = lg(-(-z >> 5 + hb) << 5 + hb)
    pads.append(2 + 2 * (LC + 6) + 24 * (2 * (lg(n) + LC + 6 + 10) + 1) + 2 * (PB + 6) + 14 + sum(2 * (lg(n) + lg(e + 1)) + 1 for e in E))
test('%d formats with the parameters of formats.py; every level passes Lemma 3' % h[12], ok)
test('pads: %d to %d, at most 2,048' % (min(pads), max(pads)), max(pads) <= 2048)
sys.exit(bad)
