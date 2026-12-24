"""test_tops.py LIB [flips]: the head and top programs against Open and Check, on real proofs (run in chain/, second stage; LD holds node/lying.cpp as libnd).
Honest records must meet every row. After a flipped bit of the body or of the record, the rows must give the verdict of the proof's own test.
After a flipped bit of a call's input, some row must fail. A merge proof whose digests all fit and which fails one test must fail that row alone,
and a block proof forced on it must be refused."""
import os, sys, random
if len(sys.argv) < 2: sys.exit(__doc__)
os.environ.setdefault('REAL', 'lans'); os.environ.setdefault('BR', '0:M:64'); sys.path.insert(0, os.getcwd())
from parties import *
T = C.CDLL(sys.argv[1]); FL = int(sys.argv[2]) if len(sys.argv) > 2 else 64; rnd = random.Random(1)
T.test_top.argtypes = [pf.vp, cp, sz, C.c_long, C.c_int]; T.test_head.argtypes = [pf.vp, C.c_long, C.c_int]
W = Twin(); a, b = Device(b'a' * 32), Device(b'b' * 32); A = Host(a, 4); fr = lambda i: G('fr', i); P = lib(1)
T.test_init(P.d.encode(), (C.c_uint * len(P.ks))(*P.ks), len(P.ks)); o = (u64 * 11)(); ND = C.CDLL('%s/libnd_M_%d.so' % (P.d, P.ks[0]))
for s, k in enumerate(P.ks):
    for j in list(range(8)) + [8, 16] * (s == 0): T.test_sizes(s, j, o); print('K %d %s: calls %d wires %d rows %d fixed %d products %d late words %d bytes %d pivots %d %d %d %d' % (k, ['four slots, climb %d' % (0, 2, 4, 8)[j % 4], 'one slot, climb %d' % (0, 2, 4, 8)[j % 4], 'head, p = 0', 0, 'head, p = 1'][j // 4], *o))
W.mine(mint=[A.addr(fr(99 + i), 12) + (10**7,) for i in range(120)]); W.mine(n=MD + 1); N = A.notes(W.F); u = [0]
def pay(n): i = u[0]; u[0] += n; return A.pay(W.F, [(b.addr(0, 1), 5, b'')] * (n - 1), fr(i), ins=N[i:i + n])[0]
flip = lambda s, i: s[:i // 8] + bytes([s[i // 8] ^ 1 << i % 8]) + s[i // 8 + 1:]
n = collections.Counter(); seen = set(); v = (C.c_int * 2)(); T.test_verdicts.argtypes = [pf.vp, cp, sz, pf.vp]; T.test_fold.argtypes = [pf.vp]; T.test_third.argtypes = [pf.vp, C.c_long]; T.test_bind.argtypes = [pf.vp, C.c_int]; T.test_read.argtypes = [pf.vp, cp, sz, cp, pf.vp]; T.test_column.argtypes = [pf.vp, sz, C.c_int]; left = (C.c_long * 2)()
def heads(o):
    for c in o.ct(W.F).values():
        if not c.head: continue
        t = lambda f=-1, l=0: T.test_head(C.byref(pf.JC(c)), f, l); j = ('head', c.hd[12], c.g % 8); n['head types', j] = 1; n['heads honest', t(-1, 5) == 0 and P.open(c)] += 1; h, hd, st = c.head, c.hd, c.stub
        T.test_head_pins(C.byref(pf.JC(c)), left); n['head given: bits left free, tests beyond d1 and names', *left] += 1
        for _ in range(FL // 8):
            c.head = flip(h, rnd.randrange(8 * len(h))); n['head flipped: rows, Open take', t() == 0, bool(P.open(c))] += 1; c.head = h
            at = rnd.choice([(304, 32), (368, 64 + 64 * hd[12]), (112, 32), (240, 32)]); c.hd = flip(hd, 8 * at[0] + rnd.randrange(8 * at[1])); n['statement flipped: rows, Open take', t() == 0, bool(P.open(c))] += 1; c.hd = hd
            c.stub = flip(st, rnd.randrange(480)); n['d1 flipped: rows, Open take', t() == 0, bool(P.open(c))] += 1; c.stub = st
            n['head call flipped: rows take', t(rnd.randrange(1600 * 13)) == 0] += 1
def tops(w, o):
    c = o.ct(W.F)
    for x in o.tops[:2]:
        q = derive(P, x, c, set())[0]; t = lambda y, f=-1, l=0: T.test_top(q.h, y, len(y), f, l); print(w, 'type', x.ty, 'depth', x.r[0][0], 'honest rows fail', t(x.body, -1, 5), flush=True); n['tops honest', t(x.body) == 0 and P.ncheck(q, x.body)] += 1
        if os.environ.get('TIMES'): d = (C.c_double * 5)(); T.test_times.argtypes = [pf.vp, cp, sz, pf.vp]; T.test_times(q.h, x.body, len(x.body), d); print(' ms: record %.2f words %.2f fold %.2f; prover: record %.2f words %.2f' % tuple(d))
        n['words recomputed from the hashed bytes agree', T.test_bind(q.h, 20) == 0] += 1; y = buf(len(x.body) + 4096); k = T.test_read(q.h, x.body, len(x.body), y, left); n['body read from the calls; bits left free, tests beyond the roots', y.raw[:k] == x.body, *left] += 1
        n['folded last row agrees', T.test_fold(q.h) == 0] += 1
        at = [T.test_third(q.h, i) for i in ((63, 316 + 5) if x.ty & 1 else (63, 316 + 63, 632 + 63, 948 + 63, 4 * 316 + 5))]      # elements that few tests read
        if x.r[0][0] == 0: at += [k for k in (T.test_column(q.h, len(x.body), i) for i in range(64)) if k >= 0]      # each column
        for i in at:
            y = flip(x.body, 8 * i + rnd.randrange(128)); T.test_verdicts(q.h, y, len(y), v); n['top flipped: the same tests fail', v[0] == v[1]] += 1; seen.add((x.ty, v[1]))
        for _ in range(FL):
            y = flip(x.body, rnd.randrange(8 * len(x.body))); n['top flipped: rows, Check take', t(y) == 0, bool(P.ncheck(q, y))] += 1
            if _ % 4 == 0: T.test_verdicts(q.h, y, len(y), v); n['top flipped: the same tests fail', v[0] == v[1]] += 1; seen.add((x.ty, v[1])); v[0] == v[1] or print('differ', list(v))
            n['top call flipped: rows take', t(x.body, rnd.randrange(1600 * 2100)) == 0] += 1
        for last in 0, 1: ND.nd_edge(pf.vp(q.h), last); n['points at the edges: folded row and recomputed words agree', T.test_fold(q.h) == T.test_bind(q.h, 20) == 0] += 1
        P.free(q)
def forged(m, honest, w):      # Check's verdict on the top of m, the rows' verdict, and a block proof forced on it
    m.x = honest.x; I = items(P, [m.tops], (), m.ct(W.F))[0][0]; q, y = I[0][1:]; T.test_verdicts(q.h, y, len(y), v); seen.add((q.ty, v[1])); s = P.close(I, b'\0', 1)
    closes, taken = bool(P.close(I, b'\0')), P.verify(I, b'\0', s); drop(P, [I]); n[w, 'Check %#x rows %#x' % (v[1], v[0]), 'closes', closes, 'forced proof taken', taken] += 1
    assert v[0] == v[1] and closes == taken == (m is honest) and bin(v[1]).count('1') == (m is not honest), w
def false(R, ty, c):      # the honest prover over a false child in slot c: all digests fit, and the slot's first sum fails
    o = join(R); k = o.tops[c]; x = list(o.x[k]); i = rnd.randrange(2); x[i] = flip(x[i], rnd.randrange(8 * len(x[i]))); o.x[k] = tuple(x)
    forged(merge(W.F, o, ty=ty, any_=1), merge(W.F, join(R), ty=ty), 'type %d false child in slot %d' % (ty, c))
def lies(R, ty):
    honest = merge(W.F, join(R), ty=ty); forged(honest, honest, 'type %d no lie' % ty); one = ['g', 'omega', "P'", 'v', "g'"] + ["P'2", "J'", "J''"] * (ty == 2)
    for w in one + ['%s %d' % (a, c) for a in ('P1', 'P2', 'J') for c in range(len(R))]:
        os.environ['MERGE_LIE'] = w; m = merge(W.F, join(R), ty=ty); del os.environ['MERGE_LIE']; forged(m, honest, 'type %d lie in %s' % (ty, w))
for rep in range(2):      # on both parities
    R = [pay(2) for _ in range(9)] + [pay(18), pay(3), pay(6)]; o = join(R); m1 = merge(W.F, o, levels=1); tops('one level, shared roots', m1); heads(m1)
    tops('solo roots', merge(W.F, join(R[:4]))); m = merge(W.F, m1); tops('merge of merges', m); tops('one slot over a merge', merge(W.F, m, ty=3)); tops('one slot, batch of 21', merge(W.F, o, ty=3))
    tops('one slot, batch of 2', merge(W.F, join(R[:2]), ty=3)); tops('one slot, batch of 5', merge(W.F, join(R[:5]), ty=3)); tops('batch of 2', merge(W.F, join(R[:8]), levels=1)); tops('batch of 18', merge(W.F, join(R[:9] * 8), levels=1))
    tops('cut', m.cut(lambda f: f.wid[0] & 1)); tops('void slots', merge(W.F, join(R[:2])))
    for c in range(4): false(R[:4], 2, c); false(R[c:c + 1], 3, 0)
    lies(R[:4], 2); lies(R[:1], 3)
    k = pb(W.F.t - 1)
    while pb(W.F.t - 1) == k: W.mine()
for ty in 2, 3: print('tests of Check that failed, type', ty, hex(functools.reduce(int.__or__, [b for a, b in seen if a == ty], 0)), 'patterns', sum(a == ty for a, b in seen))
print('head types met', sorted(k[1][1:] for k in n if k[0] == 'head types'))
for k in sorted(k for k in n if k[0] != 'head types'): print(*k, n[k])
want = lambda k: (True, 0, 0) if 'body read' in k else (0, 0) if 'given' in k else (False,) * (1 + (', ' in k)) if k.endswith('take') else (True,)
sys.exit(any(k[1:] != want(k[0]) for k in n if k[0][:5] != 'type ' and k[0] != 'head types'))
