# census.py DIR: the census of part B, from the matrices in the circuit files DIR/c.ID alone.
# A block computes one compression. Its words are 166 (counter), 167 (length, flags, control bits), 168-175 (message),
# 176-179 (chaining value), 180-183 (cur, or the upper output), 184-187 (output) and, in a wide block, 190-193 (upper output).
import sys, collections, functools
import numpy as np
sys.dont_write_bytecode = True
from light_gates import light, CIRCUIT
NAME = {1: 'hs', 2: 'up', 3: 'hv', 4: 'bd', 5: 'pay', 6: 'mg', 7: 'mv', 8: 'null', 9: 'sgx', 10: 'val', 11: 'rl', 16: 'wr', 17: 'wc', 18: 'dn', 19: 'imp', 65: 'seal'}
LOGROWS = {'Z': 14, 'S': 13, 'W': 19, 'D': 16}
START, END, PARENT, ROOT, KEYED, DERIVE = 1, 2, 4, 8, 16, 64

def load(path):                  # header, and 64 lists of rows: 32 stored once for all copies, 32 plain
    w = np.fromfile(path, dtype='<u8'); o, L = 8, []
    for _ in range(64):
        r, n = int(w[o]), int(w[o + 1]); L.append((w[o + 2:o + 2 + r].astype(np.int64), w[o + 2 + r:o + 2 + r + 4 * n].reshape(n, 4))); o += 2 + r + 4 * n
    assert o == len(w); return [int(x) for x in w[:8]], L
def rows(m):
    e, a = m[1].tolist(), 0
    for b in m[0].tolist(): yield e[a:b]; a = b
def coords(row): return [tuple((c, v[j]) for c, *v in row if v[j]) for j in range(3)]

def kmul(a, b):                  # in K = F_2[x] / (x^64 + x^4 + x^3 + x + 1)
    if a < 2 or b < 2: return a * b
    s = 0
    while b: s ^= a * (b & -b); b &= b - 1
    for _ in 0, 1: h = s >> 64; s = s & (1 << 64) - 1 ^ h ^ h << 1 ^ h << 3 ^ h << 4
    return s
@functools.lru_cache(None)
def kinv(a):
    r = 1
    for _ in range(63): a = kmul(a, a); r = kmul(r, a)
    return r
add = lambda f, g: tuple(sorted((c, v) for c, v in {c: dict(f).get(c, 0) ^ dict(g).get(c, 0) for c, _ in f + g}.items() if v))

def equations(L):                # equations over K as (products, form), and forms that are bits
    eqs, bits = [], []
    for h in (0, 32):
        lanes = [([], c) for c in rows(L[h + 3])] + [([(a, b)], c) for a, b, c in zip(*(rows(L[h + s]) for s in (0, 1, 2)))]
        R = [list(rows(L[h + s])) for s in range(16, 32)]
        lanes += [([(R[i][n], R[8 + i][n]) for i in range(8)], c) for n, c in enumerate(rows(L[h + 8]))]
        for ps, c in lanes:
            ps = [(coords(a), coords(b)) for a, b in ps if a and b]; c = coords(c)
            ps = [(b, a) if not a[1] and not a[2] else (a, b) for a, b in ps]
            if all(not b[1] and not b[2] for _, b in ps): eqs += [([(a[j], b[0]) for a, b in ps if a[j]], c[j]) for j in range(3)]
            elif len(ps) == 1 and ps[0][0] == ps[0][1] and c == [ps[0][0][0], ps[0][0][2], add(ps[0][0][1], ps[0][0][2])]:
                bits += ps[0][0]                                # z z = (p, u, q + u) for z = (p, q, u) makes all three bits
    return [e for e in eqs if e[0] or e[1]], bits

def solve(eqs, bits, one):
    """Words that are functions of at most four bits, as (bits, table of values): solve each short equation for its last unknown."""
    known, todo, nb = {one: ((), [1])}, [], 0
    for ps, c in eqs:            # s s = s, or s (s + k) = 0
        if len(ps) == 1:
            a, b = ps[0]; d = add(a, b)
            if a == b == c: bits.append(a); continue
            if not c and len(d) == 1 and d[0][0] == one: bits.append(tuple((x, kmul(v, kinv(d[0][1]))) for x, v in a)); continue
        todo.append((ps, c))
    for f in set(bits): nb += 1; known[-nb] = ((nb,), [0, 1]); todo.append(([], f + ((-nb, 1),)))
    at, left, work = collections.defaultdict(list), [], []
    for i, (ps, c) in enumerate(todo):
        s = {x for f in [c] + [g for p in ps for g in p] for x, _ in f}; u = s - known.keys() if len(s) <= 12 else ()
        left.append(set(u))
        for x in u: at[x].append(i)
        if len(u) == 1: work.append(i)
    while work:
        i = work.pop()
        if len(left[i]) != 1: continue
        x, = left[i]; ps, c = todo[i]
        cols = {y for f in [c] + [g for p in ps for g in p] for y, _ in f} - {x}; B = tuple(sorted({b for y in cols for b in known[y][0]}))
        if len(B) > 4 or any(x in dict(a) and x in dict(b) for a, b in ps): continue
        T = []
        for n in range(1 << len(B)):
            val = {y: known[y][1][sum((n >> B.index(b) & 1) << j for j, b in enumerate(known[y][0]))] for y in cols}
            ev = lambda f: functools.reduce(int.__xor__, (kmul(v, val[y]) for y, v in f if y != x), 0)
            k, r = dict(c).get(x, 0), ev(c)
            for a, b in ps: A, Bv = ev(a), ev(b); r ^= kmul(A, Bv); k ^= kmul(dict(a).get(x, 0), Bv) ^ kmul(dict(b).get(x, 0), A)
            if not k: break
            T.append(kmul(r, kinv(k)))
        else:
            known[x] = (B, T) if len(set(T)) > 1 else ((), T[:1])
            for j in at[x]:
                left[j].discard(x)
                if len(left[j]) == 1: work.append(j)
    return known

def census(path):
    (cid, zb, cap, nw, kb, tb, _, _), L = load(path); name = NAME[cid]; shape = CIRCUIT[name][0]
    wide, k, one, end = nw == 46, 1 << kb, 256 * zb + 168, 166 + nw
    times = lambda u: k if kb and u >= tb else 1                # a block from tb on stands for its copies
    reads = collections.Counter(); seen = np.zeros(256 * cap, bool)
    for i, (_, e) in enumerate(L):
        c = e[:, 0].astype(np.int64); reads.update(c.tolist())
        for n in range(k if i < 32 else 1): seen[np.where(c >> 8 >= tb, c + 256 * n, c) if kb else c] = True
    eqs, bits = equations(L); lin = [c for ps, c in eqs if not ps]; known = solve(eqs, bits, one)
    up = {}
    def find(x):
        while up.get(x, x) != x: up[x] = up.get(up[x], up[x]); x = up[x]
        return x
    inlinks = collections.Counter(); other = collections.defaultdict(list)
    for e in lin:
        if len(e) == 2 and e[0][1] == e[1][1] == 1 and one not in (e[0][0], e[1][0]):
            up[find(e[0][0])] = find(e[1][0]); inlinks.update((e[0][0], e[1][0]))
        else:
            for c, v in e:
                if v == 1 and c != one: other[c].append(e)
    members = collections.defaultdict(list)
    for x in list(up): members[find(x)].append(x)
    cls = lambda c: members.get(find(c), [c])
    def form(c):                 # (constant, other terms) of the shortest equation that gives the word c
        best = None
        for x in cls(c):
            for e in other.get(x, ()):
                if best is None or len(e) < len(best[1]): best = (x, e)
        if best is None: return None
        x, e = best; return sum(v for y, v in e if y == one), tuple((find(y), v) for y, v in e if y not in (one, x))
    ctl, loose = {}, 0
    for u in range(zb + 1, cap):
        c = 256 * u + 167
        if kb and u >= tb and (u - tb) % k or not reads[c]: continue
        T = known.get(c, ((), [0]))[1]; ctl[u] = T[0]           # length, flags and the bit that switches the call on must be fixed
        if not T[0] >> 56 & 1 or len({v & (1 << 57) - 1 for v in T}) > 1: loose += times(u)
    fl = lambda u: ctl[u] >> 32 & 255; ln = lambda u: ctl[u] & 255
    def source(u, j):            # the block whose lower output the four words from j on copy
        s = {x >> 8 for i in range(4) for x in cls(256 * u + j + i) if x & 255 == 184 + i}
        return s.pop() if len(s) == 1 and all(any(x & 255 == 184 + i for x in cls(256 * u + j + i)) for i in range(4)) else None
    def values(u):               # the chaining values that the block can start from, if they depend on at most one bit
        T = [known.get(256 * u + 176 + i) for i in range(4)]
        return None if None in T or len({b for t in T for b in t[0]}) > 1 else max(len(t[1]) for t in T)
    zero = lambda c, low: c in known and all(v >> low == 0 for v in known[c][1])      # the word has no bit set from low on
    unpadded = sum(times(u) for u in ctl if not all(zero(256 * u + 168 + i, max(0, 8 * ln(u) - 64 * i)) for i in range(ln(u) // 8, 8)))
    counters = sum(times(u) for u in ctl if len(known.get(256 * u + 166, ((), ()))[1]) != 1)
    prev, inner = collections.defaultdict(list), collections.defaultdict(set); alone = 0; twocv = 0
    for u in ctl:
        if fl(u) & PARENT:
            for j in (168, 172): v = source(u, j); assert v in ctl and not fl(v) & ROOT; prev[u].append(v); inner[v] |= {256 * u + j + i for i in range(4)}
        elif not fl(u) & START:
            v = source(u, 176)
            if v in ctl and not fl(v) & ROOT: prev[u].append(v); inner[v] |= {256 * u + 176 + i for i in range(4)}
            elif values(u) == 2: twocv += times(u)
            elif values(u) != 1: alone += times(u)
    leaks = 0                    # inner values that something reads besides the next blocks of their hash
    for v in ctl:
        if fl(v) & ROOT: continue
        words = [x for i in range(4) for x in cls(256 * v + 184 + i)]
        if any(reads[x] != inlinks[x] or not (x >> 8 == v or x in inner[v]) for x in words): leaks += times(v)
    P = {'light': [0, 0, 0, 0], 'full': [0, 0, 0, 0]}; done, sigs = set(), set(); need = collections.Counter(); kinds = collections.Counter()
    for u in sorted(ctl):
        if not fl(u) & ROOT: continue
        out = 64 if (any(seen[256 * u + 190:256 * u + 194]) if wide else all(v >> 63 for v in known[256 * u + 167][1])) else 32
        sig = (ctl[u] & (1 << 40) - 1,) + tuple((find(c), None) if c in up or form(c) is None else form(c) for c in range(256 * u + 168, 256 * u + 180))
        t = known.get(256 * u + 166); tagged = fl(u) == 27 and (t is None or t[1][0] >> 48)
        again = sig in sigs and not tagged; sigs.add(sig)
        b, n, st = out, 1, [u]
        if not again:
            b += 32 * bool(fl(u) & KEYED) + 8 * bool(tagged); n = 0
            while st:
                v = st.pop()
                if v not in done: done.add(v); n += 1; b += 0 if fl(v) & PARENT else ln(v); st += prev[v]
        chosen = fl(u) == 27 and ln(u) in (33, 40)
        isl = bool(fl(u) & (KEYED | DERIVE)) and not chosen
        kinds['proof system' if isl else 'chosen key, %d bytes' % ln(u) if chosen else 'plain'] += times(u)
        for g in ['full'] + ['light'] * isl:
            for i, x in enumerate((1, b, n, out // 8)): P[g][i] += x * times(u)
            need[g, times(u) > 1] += out // 8
    spare = ~seen.reshape(cap, 256)[:, 193 + wide:end]
    free = {False: int(spare[zb:tb if kb else cap].sum()), True: int(spare[tb::k].sum()) if kb else 0}
    nrows = lambda s: len(L[s][0]) * k + len(L[32 + s][0])
    used = sum(map(times, ctl))
    return dict(name=name, blocks=used, left=cap - zb - 1 - used, full=P['full'], light=P['light'], kinds=dict(kinds), loose=loose, unpadded=unpadded, counters=counters, alone=alone, twocv=twocv, leaks=leaks,
                free=free[False] + k * free[True], room=all(free[c] >= need['full', c] for c in free), empty=all(nrows(s) == 0 for s in (4, 5, 6, 7)),
                products=2 * (1 << LOGROWS[shape]) - nrows(0) - nrows(8), pack=9 * 8 << LOGROWS[shape], kids=CIRCUIT[name][4] + bool(CIRCUIT[name][5]))

if __name__ == '__main__':
    R = [census('%s/c.%d' % (sys.argv[1], i)) for i in NAME]
    print('circuit blocks left | full: pairs bytes output-words | light: pairs bytes blocks, pairs and blocks as the format predicts | spare words, enough | free product rows')
    for r in R:
        print(r['name'], r['blocks'], r['left'], '|', r['full'][0], r['full'][1], r['full'][3], '|', *r['light'][:3], tuple(r['light'][:3:2]) == light(r['name']).row()[::2],
              '|', r['free'], r['room'], '|', r['products'])
    for r in R: print(r['name'], 'pairs by kind', r['kinds'], '; inner values read outside', r['leaks'], '; last blocks alone', r['alone'], '; starts from one of two constants', r['twocv'],
                      '; control words not constant', r['loose'], '; padding not zero', r['unpadded'], '; counters not constant', r['counters'])
    print('M4 to M7 empty', all(r['empty'] for r in R), '; records fit three matrices', all(r['full'][1] <= r['pack'] for r in R))
    print('least spare words a pair %.2f' % min(r['free'] / r['full'][0] for r in R), '; least spare words an output word %.2f' % min(r['free'] / r['full'][3] for r in R),
          '; least free product rows a child', min(r['products'] // r['kids'] for r in R if r['kids']))
