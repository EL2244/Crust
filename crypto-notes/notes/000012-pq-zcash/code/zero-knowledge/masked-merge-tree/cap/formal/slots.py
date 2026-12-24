# slots.py VOID CONTENT NODE BASE: the checks (ML) and (Fo) on the tables that slot_tables wrote. BASE: the content of the logged design, without the lift
import sys, collections
from tables import Tables, mul, tau
from equations import Refused, need, split
from rw_late import add, mono
pad = lambda d: d | 0x80 << 56

def terms(T):      # (place, weight's monomial, publics, coefficient)
    for kind in 'cell', 'wide', 'target':
        for i, poly in T.t.get(kind, []):
            place = (i[0], 'out' if i[1] else 'in', i[2]) if kind == 'cell' else ('gate', i[0]) if i else None
            for m, c in poly: yield (place, *split(m), c)

def multilinear(T):
    vector = {p[0][0][0]: k for (k, i), p in T.t['row']}; need(len(vector) == len(T.t['row']), 'a weight stands in two vectors')
    seen = set()
    for place, l, r, c in terms(T):
        if l not in seen: seen.add(l); need(l and all(v in vector for v in l) and len({vector[v] for v in l}) == len(l), 'a weight is not a product of one entry of each vector')
        need(not place or (place[1] < T.length3 - 2 if place[0] == 'gate' else 4 * (place[0] // 64) + 3 < T.length4 - 3 and place[2] < 72), 'a term lies outside the grid')
        sw = [v for v in r if v.startswith('sw.')]; need(len(sw) == len(r) < 2 or not sw, 'a term joins sw with the batch, or is not linear in sw')
    for _, p in T.t['gate']: need(len(p) == 1 and len(p[0][0]) == 1 and vector[p[0][0][0]] == 0, 'the rounds of a call')      # times one entry of x2 and one of x3
    L = [T.shape['length%d' % k] for k in range(6)]; need(all(a <= b for a, b in zip(L, (234, 63, 193, 244, 147, 64))), 'a vector is too long'); return len(seen)

def equations(T):      # cells are renamed by the number of the call
    call = {c: i for i, c in enumerate(T.ints['cells'])}; need(len(call) == len(T.ints['cells']) and max(call, default=0) < 1984, 'two calls share a cell'); eq = collections.defaultdict(dict)
    for place, l, r, c in terms(T):
        if place and place[0] != 'gate': place = (call.get(place[0], ('idle', place[0])),) + place[1:]
        add(eq[l], (place, r), c)
    phases = [l for l in eq if l[-1] in ('c.10.7.48', 'c.10.7.49', 'c.10.7.50', 'c.10.7.51') and len(l) == 3]
    need(len(phases) == 4 * 1984 and all(eq.pop(l) == {(None, ()): 1 << int(l[-1][-2:]) - 48} for l in phases), 'selectors of rounds')
    gates = collections.defaultdict(list)
    for (k, g), ((m, c),) in T.t['gate']: gates[m].append((k, g, c))
    need(all(len({k for k, *_ in v}) == 1 and [c for *_, c in v] == [tau(2 * i) for i in range(len(v))] and (len(v) == 1 or v[-1][1] < 68) and m not in eq for m, v in gates.items()), 'the rounds of a call')
    local = {l: e for l, e in eq.items() if any(v.startswith('c.10.0.') for v in l)}
    need(not any(l[-1] in {m[0] for m in gates} for l in local), 'an equation shares its weight with the rounds of a call'); return local, {l: e for l, e in eq.items() if l not in local}
def symbols(local):      # each local equation is up to eight equations over B, or one on 128 bits of a capacity
    out = []
    for e in local.values():
        part = collections.defaultdict(set)
        for (place, r), c in e.items():
            if place and place[2] > 67: need(c == 1, 'a capacity is scaled'); part['all'].add((place, r))
            elif place or r:
                if r == ('a.g',): part[c.bit_length() // 16].add((('number g', c % 2**16 or c >> c.bit_length() // 16 * 16), ())); continue
                i = (c.bit_length() - 1) // 16; need(c == tau(2 * i), 'symbols under dependent weights'); part[i].add((place, r))
            else: [part[i].add((c >> 16 * i & 65535, ())) for i in range(8) if c >> 16 * i & 65535]
        need('all' not in part or len(part) == 1, 'a capacity shares its weight'); out += map(frozenset, part.values())
    need(len(set(out)) == len(out), 'an equation stands twice'); return set(out)

# ---- strings: symbol y of a string of B blocks that starts at call c0. Blocks hold 64 symbols, and the first ones 4 more
def symbol(c0, B, y, chained):
    b, p = (y // 64, y % 64) if y < 64 * B else ((y - 64 * B) // 4, 64 + y % 4)
    return [(c0 + b, 'in', p)] + [(c0 + b - 1, 'out', p)] * (b > 0 or chained)
def fixed(places, value=0, extra=()): return frozenset([(p, ()) for p in places] + [(value, ())] * (value > 0) + list(extra))
def lane16(c, chained, value, start=0): return {fixed([(c, 'in', 64 + i)] + [(c - 1, 'out', 64 + i)] * chained, value >> 16 * i & 65535) for i in range(start, 4)}
def capacity(c, chained): return {fixed([(c, 'in', 68 + k)] + ([(c - 1, 'out', 68 + k)] if chained else [])) for k in range(4)}
def string(c0, B, length, domain, chained):
    extra, w = max(0, (length - 128 * B) // 8), set()
    for b in range(B): w |= capacity(c0 + b, b > 0 or chained) | (lane16(c0 + b, b > 0 or chained, pad(domain) * (b == B - 1)) if b == B - 1 or b >= extra else set())
    return w | {fixed(symbol(c0, B, y, chained)) for y in range(length // 2, 64 * B)}
def step(a, c, bit): return {frozenset([((a, 'out', i), ()), ((c, 'in', i), ()), ((c, 'in', i), (bit,)), ((c, 'in', 32 + i), (bit,))]) for i in range(32)}
def half(a, c, h): return {fixed([(a, 'out', i), (c, 'in', 32 * h + i)]) for i in range(32)}
idle = lambda T: {e for c in set(range(1984)) - set(T.ints['cells']) for e in capacity(('idle', c), False)}

def node_calls(T):      # Check of a node: columns, paths, the chain of messages, climbs, the header
    w, c0, B = idle(T), [T.shape['string%d' % i] for i in range(8)], [T.shape['blocks%d' % i] for i in range(8)]; one = lambda c, d: capacity(c, False) | lane16(c, False, pad(d))
    for q in range(32):
        w |= string(q * T.cb, T.cb, T.column, 0x11, False)
        for d in range(T.dep): c = T.cp + q * T.dep + d; w |= one(c, 0x12) | step(c - 1 if d else q * T.cb + T.cb - 1, c, 'n.point.%d.%d' % (q, d))
        w |= {frozenset([((c, 'out', i), ())] + [(p, ('n.subroot.%d.%d' % (q, s),)) for s in range(64) for p in symbol(c0[0], B[0], 64 + 32 * s + i, False)]) for i in range(32)}
    w |= {fixed([(c0[0], 'in', p)]) for p in range(16, 64)}      # the first block holds a key of 32 bytes
    for i in range(8):
        w |= string(c0[i], B[i], T.shape['bytes%d' % i], 0x13, i > 0); last = c0[i] + B[i] - 1; levels = [last if i else T.chd + 4] + [T.nc0 + 8 * i + e for e in range(8)]
        for e in range(8): w |= one(levels[e + 1], 0x14) | step(levels[e], levels[e + 1], 'sw.position.%d' % e)
        on = lambda d: ('n.depth.%d' % d,) if i else ()
        w |= {frozenset([((levels[d], 'out', p), on(d)), (None, mono(on(d), 'n.root.%d.%d' % (i, p)))]) for d in ((0, 2, 4, 6, 8) if i else (8,)) for p in range(32)}
    w |= {fixed([(c0[7] + B[7] - 1, 'in', p), (c0[7] + B[7] - 2, 'out', p)]) for p in range(T.NZ % 64, 64)}
    return w | string(T.chd, 4, 496, 0x15, False) | one(T.chd + 4, 0x16) | half(T.chd + 3, T.chd + 4, 0) | half(c0[0] + B[0] - 1, T.chd + 4, 1)

def novel(m, points):      # the sums over these points of the basis polynomials X_0 .. X_(m-1); the points are those of the subspace with the Cantor basis
    basis = [1]
    while len(basis) < 8: basis.append(next(x for x in range(2, 256) if mul(x, x) ^ x == basis[-1]))
    W = lambda i: __import__('functools').reduce(int.__xor__, [b for j, b in enumerate(basis) if i >> j & 1], 0); out = [0] * m
    for x in points:
        for i in range(m):
            y = 1
            for b in range(8): y = mul(y, W(x >> b)) if i >> b & 1 else y
            out[i] ^= y if i < 256 else 0
    return out
def node_tests(T):      # the table of tests in S2. Element w of message i is eight symbols
    want, c0, B, ms = collections.defaultdict(dict), [T.shape['string%d' % i] for i in range(8)], [T.shape['blocks%d' % i] for i in range(8)], 244; s = lambda k: ('c.10.%d.%d' % (7 + k // 64, k % 64),)
    def element(l, i, w, *r, c=1):
        for j in range(8):
            for p in symbol(c0[i], B[i], 8 * w + j, True): add(want[l], (p, r), mul(c, tau(2 * j))) if c else None
    def form(l, i, at, n, name): [element(l, i, at + e, '%s.%d' % (name, e)) for e in range(n)]
    def total(l, i, at, n, points): [element(l, i, at + e, c=x) for e, x in enumerate(novel(n, points))]
    for c in range(4):
        element(s(64 + 5 * c), 2, 316 * c + 63); form(s(66 + 5 * c), 2, 316 * c, 316, 'n.x1'); total(s(66 + 5 * c), 3, T.N2 * c, T.N2, range(127))
        form(s(67 + 5 * c), 3, T.N2 * c, T.N2, 'n.x2'); element(s(67 + 5 * c), 4, (2 * ms - 1) * c + ms - 1); form(s(68 + 5 * c), 4, (2 * ms - 1) * c, 2 * ms - 1, 'n.pw')
        for e, x in enumerate(novel(13, [c])): element(s(68 + 5 * c), 5, e, 'sw.nv.%d' % c, c=x)
    form(s(104), 2, 1264, 64, 'n.a'); add(want[s(104)], (None, ('sw.omega',))); element(s(84), 2, 1328); add(want[s(84)], (None, ('sw.omega',)))
    form(s(105), 2, 1264, 64, 'n.la'); total(s(105), 3, 4 * T.N2, T.NQ, range(0, 124, 4)); total(s(106), 5, 13, 7, range(4)); form(s(106), 3, 4 * T.N2, T.NQ, 'n.x2'); form(s(107), 5, 13, 7, 'n.x3'); form(s(107), 6, 0, 1640, 'n.packs')
    form(s(62), 5, 0, 13, 'n.x3'); form(s(62), 6, 0, 1640, 'n.uv'); [add(want[s(62)], (('gate', g), ('n.pw.%d' % g,))) for g in range(242)]; add(want[s(62)], (None, ('n.pw.242',))); form(s(63), 6, 0, 1640, 'n.xt')
    z = lambda y: symbol(c0[7], B[7], y, True)
    for e in range(1640):      # the wide row holds v, and the hints of the form on the bits of z
        l = mono('c.10.1.%d' % (32 + e // 64), 'c.10.2.%d' % (e % 64), 'c.10.20.20')
        if e < 1604 or 1620 <= e < 1624: element(l, 6, e)
        elif e < 1620: [add(want[l], (p, ('n.hint.%d.%d' % (e - 1604, y),))) for y in range(1792) for p in z(64 * T.za + y)]
    for q in range(32):
        l = 'c.10.6.%d' % q,
        for b in range(16): [add(want[l], (p, ('n.column.%d.%d.%d' % (q, b, i),))) for i in range(64) for p in (symbol(q * T.cb, T.cb, 64 * b + i, False) if 64 * b + i < 64 * T.cb + 4 * (T.cb - 1) else [])]
        for e in range(T.ng): [add(want[l], (p, ('n.X.%d.%d' % (q, e),)), tau(2 * j)) for j in range(2) for p in symbol(c0[1], B[1], 2 * e + j, True)]
        for e in range(2 * T.NZ): [add(want[l], (p, ('n.X.%d.%d' % (q, e),)), tau(8)) for p in z(64 * T.za + e // 2 if e % 2 else e // 2 + 1792 * (e >= 128 * T.za))]
    return {k: v for k, v in want.items() if v}

def census(T, eqs):
    """Goes through the calls in an order in which each input symbol is free or fixed by one equation on earlier outputs, whatever the bits of the record. Returns the free symbols and the tests."""
    picks = {e for e in eqs if any(r and 'subroot' in r[0] for p, r in e)}      # each fixes a symbol of the subroot that the record picks
    done, users, free = set(), collections.defaultdict(list), -len(picks); eqs = list(eqs - picks); used = [False] * len(eqs)
    for n, e in enumerate(eqs):
        for c in {p[0] for p, r in e if isinstance(p, tuple) and p[1] == 'in'}: users[c].append(n)
    ready = lambda e, c: all(p[0] in done or p[0] == c and p[1] == 'in' for p, r in e if isinstance(p, tuple) and p[1] in ('in', 'out'))
    todo = set(range(len(T.ints['cells'])))
    while todo:
        now = [c for c in todo if all(ready(eqs[n], c) or used[n] or max(p[0] for p, r in eqs[n] if isinstance(p, tuple) and p[1] == 'in') > c for n in users[c])]; need(now, 'the calls depend on one another in a cycle')
        for c in now:
            mine = [n for n in users[c] if not used[n] and ready(eqs[n], c)]; sides = [frozenset(p[2] for p, r in eqs[n] if isinstance(p, tuple) and p[:2] == (c, 'in')) for n in mine]
            need(len(set().union(*sides)) == sum(map(len, sides)) and {68, 69, 70, 71} <= set().union(*sides), 'an input is fixed twice, or a capacity is free'); free += 68 - len(mine) + 4
            for n in mine: used[n] = True
        done |= set(now); todo -= set(now)
    return free, [e for n, e in enumerate(eqs) if not used[n] and not any(isinstance(p, tuple) and isinstance(p[0], tuple) for p, r in e)]
def lifted(C, base):
    """The content is that of the logged design with one more call, af, between the root of the octet's tree and d1. Its right half is the port ca."""
    top = C.string12 + 5 + 2; af = top + 25; tag = 18 << 40 | 31 << 51 | 0x9f << 56; move = lambda p: (p[0] + (p[0] >= af),) + p[1:] if isinstance(p, tuple) and isinstance(p[0], int) else p
    busy = lambda e: not any(isinstance(p, tuple) and isinstance(p[0], tuple) for p, r in e); (a, ra), (b, rb) = equations(C), equations(base)
    a, b = set(filter(busy, symbols(a))), {frozenset((move(p), r) for p, r in e) for e in symbols(b) if busy(e)}; digest = lambda c, n: {frozenset([((c, 'out', i), ()), (None, ('g.digest.0.%d' % i,))]) for i in range(n)}
    new = {fixed([(top, 'in', 64 + i)]) for i in (0, 1)} | half(top, af, 0) | lane16(af, False, tag, 2) | capacity(af, False) | digest(af, 31)
    need(a - b == new and b - a == digest(top, 30), 'the calls of a content differ from the logged design in other places (%d, %d)' % (len((a - b) ^ new), len((b - a) ^ digest(top, 30))))
    port = lambda r: ('g.ports.%d' % (int(r[0][8:]) + 4),) if r and r[0].startswith('g.ports.') and int(r[0][8:]) >= 24 else r; rb = {l: {(move(p), port(r)): c for (p, r), c in e.items()} for l, e in rb.items()}
    rb['c.10.8.0',].update({((af, 'in', 32 + 8 * k + j), ('g.ports.%d' % (24 + k),)): tau(2 * j) for k in range(4) for j in range(8)})
    need(ra == rb, 'the tests of a content differ from the logged design in other places'); return len(a - b), len(b - a)

def main():
    V, C, N, base = map(Tables, sys.argv[1:5]); print('(ML) distinct weights, each a product of one entry of x1, x2 and x3: void %d, content %d, node %d; linear in sw, with constants as coefficients' % tuple(map(multilinear, (V, C, N))))
    local, rest = equations(V); need(symbols(local) == idle(V) and not rest, 'a void slot'); print('(Fo) void: only the capacities of idle calls are fixed')
    local, rest = equations(N); have, want = symbols(local), node_calls(N); need(have == want, 'the calls of a node are not those of Check (%d, %d)' % (len(have - want), len(want - have)))
    want = node_tests(N); need(set(rest) == set(want), 'the tests of a node have other weights'); last = N.string7 + N.blocks7 - 1
    for e in list(rest.values()) + list(want.values()):      # symbols that a local equation sets to 0 may carry any weight
        for (p, r), c in list(e.items()):
            if p and p[:2] == (last, 'in') and N.NZ % 64 <= p[2] < 64 and e.get(((last - 1, 'out', p[2]), r)) == c: del e[p, r], e[(last - 1, 'out', p[2]), r]
    need(rest == want, 'a test of a node is not that of Check'); print('(Fo) node: %d calls, %d equations on symbols and %d others, all as Check has them' % (len(N.ints['cells']), len(have), len(rest)))
    local, rest = equations(C); have = symbols(local); free, tests = census(C, have)
    # the two wires, five calls of hints, rk, and what unpacking computes: 20 words of the approval's messages, and a word and 26 symbols a column
    need(free == C.group_wire // 2 + 340 + C.approval_wire // 2 + 56 + 160 + 37 * 34 and len(tests) == 301, 'a content has other free symbols or tests than its bodies and digests')
    print('(Fo) content: %d calls, %d equations on symbols and %d others; %d free symbols, as its bodies have; 301 symbols of digests; %d equations on symbols added to the logged design and %d dropped' % (len(C.ints['cells']), len(have), len(rest), free, *lifted(C, base)))
try: main()
except Refused as e: print('refused:', e); raise SystemExit(1)
