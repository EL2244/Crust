"""Symbolic terms and static equivalence of two adversary views.
Terms are interned integers.  Kinds: c public constant (guessable: amounts, epochs, heights, labels);
a name made by the adversary; n secret fresh name; f one-way function symbol (hash, PRF, commitment, key map, short tag);
t tuple; s multiset whose wire order is random; p ideal proof or signature (shows its statement, nothing else;
only prove() makes one); e ideal key-private ciphertext (shows a length; opens under the secret key)."""
TAB, IDX = [], {}
SORT = {'pub': 'key', 'tag': 'short'}    # visible length class; default 'F'
def mk(*k):
    i = IDX.get(k)
    if i is None: i = len(TAB); TAB.append(k); IDX[k] = i
    return i
def C(x): return mk('c', x, ())
def N(x, sort='F'): return mk('n', (x, sort), ())
def A(x, sort='F'): return mk('a', (x, sort), ())
def F(sym, *a): return mk('f', sym, a)
def T(*a): return mk('t', len(a), a)
def S(a): a = tuple(sorted(a)); return mk('s', len(a), a)
def prove(stmt, true, coin): return mk('p', coin, (stmt,)) if true else None
def verify(pf, stmt): k = TAB[pf]; return k[0] == 'p' and k[2][0] == stmt
def enc(pk, m, r, ln): return mk('e', ln, (pk, m, r))
def dec(sk, c):
    k = TAB[c]; return k[2][1] if k[0] == 'e' and k[2][0] == F('pub', sk) else None
class Bad(Exception): pass
def un(t, kind, n=None):                                        # parse an untrusted term
    k = TAB[t]
    if k[0] != kind or (n is not None and len(k[2]) != n): raise Bad()
    return k[2]
def val(t):
    k = TAB[t]
    if k[0] != 'c': raise Bad()
    return k[1]
def sort(t):
    k = TAB[t]
    return k[1][1] if k[0] in 'na' else SORT.get(k[1], 'F') if k[0] == 'f' else (k[0], k[1]) if k[0] in 'tse' else k[0]
def show(t, d=4):
    k, x, a = TAB[t]
    if k == 'c': return str(x)
    if k in 'na': return k + ':' + '.'.join(map(str, x[0])) if isinstance(x[0], tuple) else k + ':' + str(x[0])
    if d == 0: return '..'
    o, c = {'t': '()', 's': '{}'}.get(k, '()')
    return ({'f': str(x), 'p': 'proof', 'e': 'enc'}.get(k, '')) + o + ','.join(show(y, d - 1) for y in a) + c

def pattern(frame):
    """What the adversary can test.  Returns (root, nodes): node -> (label, children, unordered)."""
    root = T(*frame); K = set(); locked = []; work = [root]
    def ded(t, memo):
        r = memo.get(t)
        if r is None:
            k = TAB[t]
            r = t in K or k[0] in 'ca' or (k[0] in 'ftse' and all(ded(y, memo) for y in k[2]))
            memo[t] = r
        return r
    opened = set()
    while True:
        while work:
            t = work.pop()
            if t in K: continue
            K.add(t); k = TAB[t]
            if k[0] in 'tsp': work.extend(k[2])
            elif k[0] == 'e' or (k[0] == 'f' and k[1] == 'mask'): locked.append(t)
        memo = {}
        for t in list(locked):
            k = TAB[t]
            if k[0] == 'e':                                     # decrypt when the secret key is deducible
                pk = TAB[k[2][0]]
                if pk[0] == 'f' and pk[1] == 'pub' and ded(pk[2][0], memo):
                    locked.remove(t); opened.add(t); work.append(k[2][1])
            elif ded(k[2][1], memo): locked.remove(t); work.append(k[2][0])   # strip a known mask
        if not work: break
    G = {}; work = [root]
    while work:
        t = work.pop()
        if t in G: continue
        k, x, a = TAB[t]
        if k in 'ca': G[t] = (hash((k, x)), (), False)
        elif k in 'ts': G[t] = (hash((k, x)), a, k == 's')
        elif k == 'p': G[t] = (hash('p'), a, False)
        elif k != 'n' and all(ded(y, memo) for y in a): G[t] = (hash((k, x)), a, False)   # recomputable
        elif t in opened: G[t] = (hash(('opened', x)), a[:2], False)
        else: G[t] = (hash(('atom', sort(t))), (), False)       # looks random; only its equalities show
        work.extend(G[t][1])
    return root, G

def refine(G, col, once=False):
    order = sorted(G); n = len(set(col.values()))               # children are interned before parents
    while True:
        for t in order:
            _, a, u = G[t]
            if a: c = [col[y] for y in a]; col[t] = hash((col[t], tuple(sorted(c) if u else c)))
        ctx = {}
        for t in reversed(order):
            c = ctx.get(t)
            if c: c.sort(); col[t] = hash((col[t], tuple(c)))
            _, a, u = G[t]; ct = col[t]
            for i, y in enumerate(a): ctx.setdefault(y, []).append(ct if u else hash((ct, i)))
        m = len(set(col.values()))
        if m == n or once: return col
        n = m

class View:
    def __init__(s, frame):
        s.root, s.G = pattern(frame)
        s.col = refine(s.G, {t: g[0] for t, g in s.G.items()}, True)     # one round; _exact refines fully
        s.key = hash(tuple(sorted(s.col.values())))
def _greedy(v, w):
    m, r = {}, {}
    def go(a, b, trail):
        if a in m: return m[a] == b
        if b in r or v.col[a] != w.col[b]: return False
        m[a] = b; r[b] = a; trail.append(a)
        _, x, u = v.G[a]; y = w.G[b][1]
        if not u: return all(go(p, q, trail) for p, q in zip(x, y))
        y = list(y)
        for p in sorted(x, key=lambda z: z not in m):
            for q in y:
                tr = []
                if go(p, q, tr): y.remove(q); trail += tr; break
                for z in tr: del r[m.pop(z)]
            else: return False
        return True
    return go(v.root, w.root, [])
def _exact(G, c, H, d):                                         # individualise and refine
    if sorted(c.values()) != sorted(d.values()): return False
    cl = {}
    for t, x in c.items(): cl.setdefault(x, []).append(t)
    big = [x for x, l in cl.items() if len(l) > 1]
    if not big: return True
    x = min(big); c2 = dict(c); c2[cl[x][0]] = hash((x, 'ind')); refine(G, c2)
    for t in [t for t, y in d.items() if y == x]:
        d2 = dict(d); d2[t] = hash((x, 'ind'))
        if _exact(G, c2, H, refine(H, d2)): return True
    return False
def same(v, w): return v.key == w.key and (_greedy(v, w) or _exact(v.G, refine(v.G, dict(v.col)), w.G, refine(w.G, dict(w.col))))
def equivalent(frames0, frames1):
    """Each side is a list of equally likely views (the adversary may point into a randomly ordered multiset)."""
    if len(frames0) != len(frames1): return False
    V, W = [View(f) for f in frames0], [View(f) for f in frames1]
    for v in V:
        for w in W:
            if same(v, w): W.remove(w); break
        else: return False
    return True

if __name__ == '__main__':                                      # self-test
    a, b, c, d, k = (N(i) for i in range(5)); e = lambda x, y: equivalent([x], [y])
    assert e([F('h', a)], [b]) and not e([F('h', a), a], [b, a]) and not e([a, a], [a, b])
    assert not e([F('com', C(1), C(0))], [F('com', C(2), C(0))]) and e([F('com', C(1), a)], [F('com', C(2), a)])
    assert e([S([a, b]), a], [S([a, b]), b]) and not e([T(a, b), a], [T(a, b), b])
    assert not e([S([S([a, b]), S([c, d])]), a, b], [S([S([a, b]), S([c, d])]), a, c])
    assert e([enc(F('pub', k), C(1), a, 1), F('pub', k)], [enc(F('pub', b), C(2), a, 1), F('pub', k)])
    assert not e([enc(F('pub', k), C(1), a, 1), k], [enc(F('pub', k), C(2), a, 1), k])
    assert not e([F('mask', a, b), b], [F('mask', a, c), b]) and e([F('mask', a, b), F('mask', a, c)], [F('mask', a, b), F('mask', d, c)])
    assert not e([F('tag', a), F('tag', a)], [F('tag', a), F('tag', b)]) and not e([F('tag', a)], [a])
    x = [N(('x', i)) for i in range(6)]; E = lambda l: [S([S([x[i], x[j]]) for i, j in l])]
    assert not e(E([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]), E([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]))   # beats refinement alone
    assert e(E([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]), E([(0,2),(2,4),(4,1),(1,3),(3,5),(5,0)]))
    print('sym self-test ok')
