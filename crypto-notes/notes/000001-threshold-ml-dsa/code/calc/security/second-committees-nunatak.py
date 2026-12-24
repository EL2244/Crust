#!/usr/bin/env python3
"""Nunatak beside second committees: toys and terms of proofs/second-committees.md.

Command: python3 calc/security/second-committees-nunatak.py   (from code/; exit code 0 if each case ends as wanted)

Part 1: the tests of an import on a small matrix, passed from the public key alone.
Part 2: searches over all schedules. The list L has holders 0, 1, 2, and holder i lacks piece i. At most one falls or is read.
Each command counts as its operator's consent, and all other lines of second lists are the adversary's.
forged: two holders sign under L's key, though no honest holder approved the message for L. Signing itself is not run.
shown:  the adversary has all three pieces, though no move has two holders that approved it or fell.
lost:   no two sound holders still store their shares, though no move was agreed.
Part 3: the terms that many lists change.
"""
import random, sys
from collections import deque
from math import ceil, log2

q, d, ok = 8380417, 13, True
def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")

def p2r(x):
    r = x % (1 << d)
    r -= (1 << d) if r > (1 << (d - 1)) else 0
    return (x - r) >> d, r
rnd = random.Random(1)
A = [[rnd.randrange(q) for _ in range(5)] for _ in range(6)]
img = lambda s1, s2: [(sum(a * x for a, x in zip(row, s1)) + e) % q for row, e in zip(A, s2)]
t1 = [p2r(x)[0] for x in img([rnd.randint(-4, 4) for _ in range(5)], [rnd.randint(-4, 4) for _ in range(6)])]
def import_passes(t0, pieces):
    if [p2r(((h << d) + l) % q) for h, l in zip(t1, t0)] != list(zip(t1, t0)): return False
    t = [sum(col) % q for col in zip(*(img(*p) for p in pieces))]
    return [p2r(x) for x in t] == list(zip(t1, t0))
def false_pieces(shift):
    p = [([rnd.randrange(q) for _ in range(5)], [rnd.randrange(q) for _ in range(6)]) for _ in range(2)]
    rest = [((h << d) + shift - x - y) % q for h, x, y in zip(t1, img(*p[0]), img(*p[1]))]
    return p + [([0] * 5, rest)]
want("import from t1 alone, with t0 = 0", import_passes([0] * 6, false_pieces(0)), True)
want("control, pieces one off t", import_passes([0] * 6, false_pieces(1)), False)

def bfs(start, steps, fails, kinds):
    """A shortest path to each kind of failure. fails gives None where the claim has ended. The search stops once it has all kinds."""
    came, todo, found = {start: None}, deque([start]), {}
    while todo and len(found) < kinds:
        s = todo.popleft()
        bad = fails(s)
        if bad is None: continue
        for k in set(bad) - set(found):
            found[k], at = [], s
            while came[at]:
                found[k].insert(0, came[at][0])
                at = came[at][1]
        for name, t in steps(s):
            if t not in came: came[t] = name, s; todo.append(t)
    return found, len(came)
def show(name, res, wanted):
    found, n = res
    want(f"{name}, {n} states, fails", sorted(found), wanted)
    for k in sorted(found): print(f"    {k}: {' '.join(found[k])}")

def printed(*off):
    # state: fallen, true share, job of a second owner or list, its share under the same tr, words that the process of the true share takes
    def steps(s):
        f, st, job, sec, word = s
        for i in range(3):
            b = 1 << i
            if i == f: continue
            if f is None: yield f'fall-{i}', (i, st, job, sec, word)
            yield f'import-or-generation-beside-strangers-{i}', (f, st, job | b, sec | b if 'one record' in off or not st & b else sec, word)
            if (job if 'words for kept shares' in off else sec) & b: yield f'word-for-this-share-{i}', (f, st, job, sec, word | b if 'words by list' in off else word)
            if job & b: yield f'order-of-its-owner-{i}', (f, st & ~b if 'orders by owner' in off else st, job, sec & ~b, word)
    def fails(s):
        f, st, _, _, word = s
        fb = 0 if f is None else 1 << f
        return ['forged'] * (bin(st & word | fb).count('1') >= 2) + ['lost'] * (bin(st & ~fb).count('1') < 2)
    return bfs((None, 7, 0, 0, 0), steps, fails, 2)
print("the specification: one record for each tr, words for kept shares alone and filed by list, orders by owner")
show("all rules", printed(), [])
show("words by tr", printed('words by list'), [])
show("a second share is kept", printed('one record'), [])
show("both", printed('one record', 'words by list'), ['forged'])
show("a word for a refused share", printed('words for kept shares'), [])
show("such a word, and words by tr", printed('words for kept shares', 'words by list'), ['forged'])
show("orders by tr", printed('orders by owner'), ['lost'])

def variant(gate, *off, targets=2):
    # state: the place that is read (it stays sound), true share, false share, lost disk, approvers of each move, waiting place of each machine, pieces sent
    moves = [(v, k) for v in range(3) for k in range(targets)] + [(None, 0)]   # repairs with the newcomer at v, one refresh; other lines foreign
    def passes(mv, r, x, i):
        """Whether the adversary can show place i what its gate asks for."""
        if gate == 'none': return True
        for j in range(3):
            if j == i or j == moves[x][0]: continue
            if mv[x] >> j & 1 or j == r or (gate != 'signature' and i == r): return True
            if gate == 'tag with no h' and any(m >> j & 1 and moves[y][0] in (None, 3 - i - j) for y, m in enumerate(mv)): return True
        return False
    def steps(s):
        r, st, sec, lost, mv, wait, sent = s
        for i in range(3):
            b = 1 << i
            if r is None: yield f'read-{i}', (i, *s[1:])
            if lost is None: yield f'lose-disk-{i}', (r, st, sec, i, mv, wait, sent)
            if i == lost: continue
            if 'import' in off: yield f'import-beside-strangers-{i}', (r, st, sec | b, *s[3:])
            if {'birth', 'store'} <= set(off) or not st & b: yield f'newcomer-of-impostor-{i}', (r, st, sec | b, *s[3:])
            if {'noted', 'store'} <= set(off): yield f'generation-beside-strangers-{i}', (r, st, sec | b, *s[3:])
            if sec & b: yield f'trigger-on-the-false-share-{i}', (r, st & ~b, *s[2:])
            if not st & b: continue
            for x, (v, k) in enumerate(moves):   # a birth ends the place that waited
                name = 'refresh' if v is None else f'repair-{v}{"ab"[k]}'
                if i != v and not mv[x] & b: yield f'{name}-by-{i}', (r, st, sec, lost, mv[:x] + (mv[x] | b,) + mv[x + 1:], wait[:i] + (x,) + wait[i + 1:], sent)
            if wait[i] is None or not passes(mv, r, wait[i], i): continue
            v = moves[wait[i]][0]
            if v is not None: yield f'join-{i}', (*s[:6], sent | 1 << (3 - i - v))
            # The echo reads the old pair keys, so foreign lines pass it only after a read of one end.
            if r == i or v is not None and r == 3 - i - v: yield f'store-and-trigger-{i}', (r, st & ~b, sec, lost, mv, wait[:i] + (None,) + wait[i + 1:], sent)
    def fails(s):
        r, st, _, lost, mv, _, sent = s
        rb = 0 if r is None else 1 << r
        if any(m and bin(m | rb).count('1') >= 2 for m in mv): return None
        return ['shown'] * (sent | (7 & ~rb if rb else 0) == 7) + ['lost'] * (bin(st & ~(0 if lost is None else 1 << lost)).count('1') < 2)
    return bfs((None, 7, 0, None, (0,) * len(moves), (None,) * 3, 0), steps, fails, 2)
print("the variant, with one place read and one disk lost: a gate, tests for another place in an import, at a birth and at the store of a generation or move, and the test on noted orders")
show("all rules", variant('signature'), [])
show("no gate", variant('none'), ['lost', 'shown'])
show("a tag under a pair key that names its sender and no description", variant('tag with no h'), ['lost', 'shown'])
show("a tag that names both", variant('tag'), ['lost'])
show("no test at the store", variant('signature', 'store'), [])
show("no test at a birth or on noted orders", variant('signature', 'birth', 'noted'), [])
show("no test in an import, one target for each number", variant('signature', 'import', targets=1), ['lost'])
show("no test at the store or on noted orders, likewise", variant('signature', 'store', 'noted', targets=1), ['lost'])
show("no test at the store or at a birth, likewise", variant('signature', 'store', 'birth', targets=1), ['lost'])

def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))
def luck(Q, D, n, W, eta):
    s = add(Q, n)
    def hc(e, nu):
        a = add(1 + (D + Q) / 2 + add(e / 2, (log2(nu * nu + nu + 2) + s - 512) / 2), n + (log2(nu + 1) + s - 512) / 2)
        return 2 * add(a, add(n + e, 1 + a + (n + e) / 2) / 2)
    f = 11 * log2(q)
    return 2 * add(add(hc(-f, 2), hc(log2(30) - f, 7), eta, s + W) / 2, (s + W) / 2)
up = lambda x: ceil(10 * x - 1e-6) / 10
print("log2 of terms, rounded up, n = 2^80, N_b = 2^64; N = lists times c")
base = luck(128, 64, 80, 128 - 512, -256)
want("control, luck for one run at Q = 2^128, D = 2^64, as printed", up(base), -54.0)
def mac(Q, D, N, n=80, Nb=64):                       # the first term of Theorem 4 of the quantum form
    e = log2(26) + N - 256
    return 2 * add(1 + (e + D + Q) / 2, add(e + n, Nb - 224) / 2)
want("control, the term for MAC for one run at Q = 2^128, D = 2^64, as printed", up(mac(128, 64, 0)), -57.2)
for L, c in ((0, 0), (10, 2), (20, 2)):
    N = L + c
    print(f"  2^{L} lists, c = 2^{c}: ML-KEM terms {up(log2(3) + N + c)}, with no cap on a list {up(log2(3) + 2 * N)}, under falls {up(2 + L + log2(3) + 2 * c)};"
          f" hidden strings {up(log2(9) + N - 128)} at 2^128 calls; false proofs {128 - 240:.1f}, adaptive {2 + L + 128 - 240:.1f}")
    for Q, D in ((128, 40), (128, 64)):
        st = luck(Q, D, 80, N + 128 - 512, add(2 * N - 256, 3 * N + 384 - 1026))
        ad = 2 + L + luck(Q, D, 80, c + 128 - 512, add(2 * c - 256, 3 * c + 384 - 1026))
        print(f"      Q = 2^{Q}, D = 2^{D}: hidden strings {up(log2(9) + N + 2 * add(1 + (D + Q) / 2, 40) - 256)}, MAC as an oracle {up(mac(Q, D, N))}, luck {up(st)}, adaptive {up(ad)}, search on challenges {D + Q - 225:.1f}")
sys.exit(0 if ok else 1)
