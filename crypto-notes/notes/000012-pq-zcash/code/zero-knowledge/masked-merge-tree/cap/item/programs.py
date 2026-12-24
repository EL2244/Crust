# programs.py DIR: the programs of the items against the tests that they stand for. DIR holds what items.cpp and programs.cpp write.
import os, sys, copy, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../formal')
import tables
from wires import *
D = sys.argv[1]; raw = open(D + '/basis', 'rb').read(); beta = tuple(int.from_bytes(raw[i:i + 16], 'little') for i in range(0, 2048, 16)); ALL = 2**64 - 1
class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)
phi = lambda a: functools.reduce(int.__xor__, (beta[i] for i in bits(a)), 0)
frame = lambda t, w: w | t << 51 | 0x9f << 56; I = lambda c, l: (c, 2 * l); O = lambda c, l: (c, 2 * l + 1)
lane = lambda s, j: frozenset([I(s + j // 17, j % 17)] + [O(s + j // 17 - 1, j % 17)] * (j > 16))      # lane j of the string that starts at call s

def expand(P, i):      # {(public words, views): coefficient}
    w = P.wires[i]
    if w[0] == 'view': return {((), ((P.maps[w[1]], w[2], w[3]),)): 1}
    if w[0] != 'sum': return {((tuple(w),), ()): 1}
    o = collections.defaultdict(int); o[(), ()] = w[1]
    for u, c in [(u, 1) for u in w[2]] + w[3]:
        for k, x in expand(P, u).items(): o[k] ^= mul(c, x)
    for u, v in w[4]:
        for (a, b), x in expand(P, u).items():
            for (c, d), y in expand(P, v).items(): o[tuple(sorted(a + c)), tuple(sorted(b + d, key=hash))] ^= mul(x, y)
    return {k: c for k, c in o.items() if c}
def on_lanes(e):
    """A row that only compares bytes, as two equations on 64 bits: (terms, mask, constant). A term is (public bits, a lane or half a public word). None for any other row."""
    out = []
    for h in 0, 1:
        terms, masks, const = set(), set(), e.get(((), ()), 0) >> 64 * h & ALL
        for (words, views), c in e.items():
            if views:
                if c != 1 or len(views) > 1 or any(x not in (0, 1 << i) for i, x in enumerate(views[0][0])): return None
                m = sum(views[0][0][64 * h:64 * h + 64]) >> 64 * h
                if m and views[0][1 + h]: masks.add(m); terms ^= {(words, l) for l in views[0][1 + h]}
            elif words:
                if c != 1: return None
                terms ^= {(words[:-1], (words[-1], h))}
        if len(masks) > 1: return None
        if terms or const: out.append((frozenset(terms), masks.pop() if masks else 0, const))
    return out
def sort(P, skip=()):      # the equations on lanes, and the other rows
    hashed, other = [(frozenset(((), l) for l in ls), ALL, c) for ls, c in P.fixed], []
    for r in P.rows:
        if r in skip: continue
        e = expand(P, r); x = on_lanes(e); hashed += x or []; other += [e] * (x is None)
    need(len(set(hashed)) == len(hashed), 'an equation stands twice'); return set(hashed), other
W = lambda k: ('word', k)
def same(lanes, const=0, mask=ALL, word=None, gate=()): return frozenset([(gate, l) for l in lanes] + ([(gate, word)] if word else [])), mask, const
def framed(s, n, t, w): b = n // 17; return {same(lane(s, 17 * k) and frozenset([I(s + k, l)] + [O(s + k - 1, l)] * (k > 0))) for k in range(b + 1) for l in range(17, 25)} | {same(lane(s, j)) for j in range(n, 17 * b + 16)} | {same(lane(s, 17 * b + 16), frame(t, w))}
def public(lanes, k, mask=ALL): return {same(l, 0, ALL if i < len(lanes) - 1 else mask, (W(k + i // 2), i % 2)) for i, l in enumerate(lanes)}      # these lanes are the bytes of the words from k on
outs = lambda c, n=8: [{O(c, l)} for l in range(n)]
def step(a, c, bit): return {(frozenset([((), O(a, l)), ((), I(c, l)), ((W(bit),), I(c, l)), ((W(bit),), I(c, 8 + l))]), ALL, 0) for l in range(8)}
def view(m, lo, hi=frozenset()): return tuple(m), frozenset(lo), frozenset(hi)
symbol_map = [tuple(beta[i % 16] * (i // 16 == j) for i in range(128)) for j in range(4)]
def compare(have, want, what): need(have == want, '%s: %d rows too many, %d missing' % (what, len(have - want), len(want - have)))
def gate_row(P, row, v, gate, rest, F):
    G = gates(F, [F.variable(x) if x else {} for x in v], beta); want = {(W(gate + g),): G[g] for g in range(242)}
    for words, x in rest: want[words] = F.add(want.get(words, {}), F.variable(x) if x else {1: 1})
    have = F.wire(P, row); need({k: F.flat(f) for k, f in have.items() if F.flat(f)} == {k: F.flat(f) for k, f in want.items()}, 'the gates are not those of S2')
def largest(P): return max(P.rows, key=lambda r: max([u for p in P.wires[r][4] for u in p if P.wires[u][0] == 'sum' and len(P.wires[u][3]) == 128], default=-1) if P.wires[r][0] == 'sum' else -1)

def cap(P, N, with_gates=True):
    n, size, groups = lambda k: N['cap.' + k + 'At'], [N['cap.bytes%d' % i] for i in range(16)], N['cap.f.groups']; lanes = 18 + (groups + 3) // 4; blocks = lanes // 17 + 1; want, c = set(), 0; roots = 44 * (blocks + 10); column = []
    for q in range(44):      # salt | symbols 8 .. 62 of the first block | one symbol for each polynomial
        column.append(c); want |= framed(c, lanes, 28, 0) | {same(lane(c, 17), 0, ALL >> 48 << 48)} | ({same(lane(c, lanes - 1), 0, ALL >> 16 * (groups % 4) << 16 * (groups % 4))} if groups % 4 else set()); c += blocks
        for d in range(10): want |= framed(c, 16, 29, d + 1) | step(c - 1, c, n('bit') + 10 * q + d); c += 1
        want |= {(frozenset([((), O(c - 1, l))] + [((W(n('pick') + 21 * q + j),), x) for j in range(21) for x in lane(roots, 8 * (q + j) + l)]), ALL, 0) for l in range(8)}
    want |= framed(roots, 512, 31, 5 << 40); c += 31; ports = (size[0] - 32 + 7) // 8; start = [c]
    want |= framed(c, 16 + ports, 30, 1 << 32) | public([lane(c, 4 + l) for l in range(4)], n('statement')) | {same(lane(c, 8 + ports + l) | {O(roots + 30, l)}) for l in range(8)}
    if size[0] % 8: want.add(same(lane(c, 7 + ports), 0, ALL >> 8 * (size[0] % 8) << 8 * (size[0] % 8)))
    c += (16 + ports) // 17 + 1; want |= public(outs(c - 1), n('digest'))
    for i in range(1, 16):
        start.append(c); k = 4 + size[i] // 8; want |= framed(c, k, 31, 6 << 40 | i + 1) | public([lane(c, l) for l in range(4)], n('statement')); c += k // 17 + 1
        want |= framed(c, 16, 30, i + 1 << 32) | public([{I(c, l)} for l in range(8)], n('digest') + 4 * i - 4) | {same({I(c, 8 + l), O(c - 1, l)}) for l in range(8)} | public(outs(c), n('digest') + 4 * i); c += 1
    need(c == P.calls, 'the number of calls'); third = largest(P); have, other = sort(P, [third]); compare(have, want, 'the hashing of a cap')
    element = lambda i, j: view(beta, lane(start[i], 4 + 2 * j), lane(start[i], 5 + 2 * j)); sym = lambda s, j: view(symbol_map[j % 4], lane(s, 4 + j // 4)); form = lambda i, at, m, k: {((W(k + j),), (element(i, at + j),)): 1 for j in range(m)}
    total = lambda i, m: {((), (element(i, j),)): 1 for j in range(m)}; both = lambda a, b: tuple(sorted((a, b), key=hash)); first, k, e = total(11, 64), n('sent'), size[4] // 16 - 2
    for i in range(2, 11): first.update(form(i, 0, size[i] // 16, k)); k += size[i] // 16
    for b in range(0, ports, 17):
        for j in range(0, min(17, ports - b), 2): first[(W(n('port') + 9 * (b // 17) + j // 2),), (view(beta, lane(start[0], 8 + b + j), lane(start[0], 9 + b + j) if j < 16 and b + j + 1 < ports else ()),)] = 1
    first.update({((W(n('target')),), ()): 1, ((W(n('product')),), both(element(4, e), element(4, e + 1))): 1, ((W(n('product') + 1),), both(element(10, 0), element(10, 1))): 1})
    delta = size[14] // 16 - 1624; bit = tuple(int(i == 48) for i in range(128)); read = {((W(n('theta') + i),), (view(bit, lane(start[15], 4 + i)),)): 1 for i in range(1752)} | form(14, 0, 1624, n('theta')) | form(14, 1624, delta, n('xi'))
    m = lanes * 4 - 16; rows = [first, total(12, 32) | form(11, 0, 316, n('x1')), total(13, N['cap.f.m3']) | form(12, 0, 156, n('x2')), read] + [{((W(n('column') + m * q + j),), (sym(column[q], j),)): 1 for j in range(m)} for q in range(44)]
    rows.append({((('late', i),), (sym(start[15], i),)): 1 for i in range(7008)} | {((('late', 7008 + i),), (sym(start[1], i),)): 1 for i in range(5120)}); need(other == rows, 'the sums of a cap')
    # entry i of the gates is entry i + 64 of the row for i < 1560. The last 40 of the state are entries 12-51, the selectors 52-55 and the factors 56-59. The masks 0-10, 11 and 60-63 are read by no gate
    entry = {**{i: i + 64 for i in range(1560)}, **{1560 + i: 12 + i for i in range(40)}, **{1600 + i: 52 + i for i in range(4)}, **{1620 + i: 56 + i for i in range(4)}, **{1640 + i: i for i in range(12)}, **{1652 + i: 60 + i for i in range(4)}}
    rest = [((W(n('entry') + i),), element(14, j)) for i, j in entry.items()] + [(w, x) for (w, (x,)) in form(13, 0, size[13] // 16, n('x3')) | form(14, 1624, delta, n('psi'))]
    if with_gates: gate_row(P, third, [element(14, entry[i]) if i in entry else None for i in range(1640)], n('gate'), rest, Forms())
    return '%d calls, %d equations on lanes, %d sums' % (c, len(have), len(rows) + 1)

def head(P, j):
    p, g, anchored = (j // 8, j % 8, 0) if j < 16 else (j % 2, 0, 1); want = framed(0, 64, 30, 1 << 32) | public([lane(0, 4 + l) for l in range(4)], 4) | ({same(lane(0, l)) for l in range(24, 40)} if not p else set())      # key | nx | 48 lanes of ports | cr
    for h in range(3): want |= framed(4 + h, 16, 31, 7 << 40 | 1 << 34 | h + 1 << 32) | {same({O(3 + h, l), I(4 + h, 8 * (g >> h & 1) + l)}) for l in range(8)}
    want |= {same({I(7, l)}) for l in range(17, 25)} | {same({I(7, 16)}, frame(31, 18 << 40), ALL >> 32 << 32)} | {same({O(6, l), I(7, l)}) for l in range(8)} | public(outs(7), 0, 2**48 - 1)
    names, c = [], 8; named = (0, 3) + tuple(1 << i for i in range(2, 128))
    for t in (0, 1, 2, 3, 4, 5) if p else (0, 1, 4, 5):
        want |= framed(c, 8, 12, 0) | {same(lane(0, 8 + 8 * t + l) | {I(c, l)}) for l in range(8)} | public([{O(c, 2)}, {O(c, 3)}], 7 + 2 * t); names.append({((), ()): 1, ((), (view(named, {O(c, 0)}, {O(c, 1)}),)): 1, ((W(6 + 2 * t),), ()): 1}); c += 1
    if anchored: want |= anchor_call(c, 18, 19) | {same({O(c, l), I(7, 8 + l)}) for l in range(8)}; c += 1
    have, other = sort(P); compare(have, want, 'a head'); need(other == names and c == P.calls, 'the names of a head'); return len(have) + len(other)
def anchor_call(c, l, rt): return {same({I(c, k)}) for k in (4, 5, 6, 7, *range(17, 25))} | public([{I(c, 8 + k)} for k in range(8)], rt) | {same({I(c, 16)}, frame(31, 16 << 40), ALL, (W(l), 0)), same((), 0, 0, (W(l), 1))}

def full(P, B, at, base):
    """The rows are those of the logged design's item, but for the port, the call af and the anchor check"""
    moved = lambda ls: frozenset((c + 2 * (c >= base['calls']), l) for c, l in ls)      # the approval's calls follow the two new ones
    def names(Q, lanes, word, limit):
        out = []
        for i, w in enumerate(Q.wires): out.append(hash((Q.maps[w[1]], lanes(w[2]), lanes(w[3])) if w[0] == 'view' else (w[0], word(w[1], i)) if w[0] != 'sum' else (w[1], tuple(sorted(out[u] for u in w[2])), tuple(sorted((out[u], c) for u, c in w[3])), tuple(sorted((out[u], out[v]) for u, v in w[4])))))
        return {out[r]: r for r in Q.rows}
    a = names(P, lambda l: l, lambda k, i: k, 0); b = names(B, moved, lambda k, i: k + 4 * (1447 + 24 <= k < 1447 + 31 and B.wires[i][0] == 'word'), 0)
    new, gone = copy.copy(P), copy.copy(B); new.rows, gone.rows = [r for h, r in a.items() if h not in b], [r for h, r in b.items() if h not in a]; fa, fb = set(P.fixed), {(moved(l), c) for l, c in B.fixed}; new.fixed, gone.fixed = fa - fb, fb - fa
    operands = lambda Q, r: Q.wires[r][2] + [u for u, _ in Q.wires[r][3]] + [u for p in Q.wires[r][4] for u in p] if Q.wires[r][0] == 'sum' else []
    need(all(len(operands(Q, r)) < 200 and not any(operands(Q, u) for u in operands(Q, r)) for Q in (new, gone) for r in Q.rows), 'a long row of a full item differs')
    (have, other), (dropped, old) = sort(new), sort(gone); top, af, ac, on = at['first'] + 6, at['names'] + 6, at['names'] + 7, (W(1547),)
    want = {same({I(top, 16)}, frame(31, 7 << 40 | 1 << 34 | 3 << 32))} | {same({I(af, l)}) for l in range(17, 25)} | {same({I(af, 16)}, frame(31, 18 << 40), ALL >> 32 << 32)} | {same({O(top, l), I(af, l)}) for l in range(8)}
    want |= public(outs(af), 0, 2**48 - 1) | anchor_call(ac, 1548, 1549) | {same({O(ac, l), I(af, 8 + l)}, gate=on) for l in range(8)} | {(frozenset([((), I(ac, l)), (on, I(ac, l))]), ALL, 0) for l in range(4)}
    compare(have, want, 'rows added to a full item')
    compare(dropped, {same({I(top, 16)}, frame(31, 7 << 40 | 1 << 34 | 3 << 32), ALL >> 32 << 32)} | public(outs(top), 0, 2**32 - 1), 'rows dropped from a full item')
    need(len(other) == len(old) == 1, 'sums of a full item'); shift = lambda w: tuple(W(x[1] + 4 * (1471 <= x[1] < 1478)) for x in w)
    need(other[0] == {(shift(w), tuple((m, moved(x), moved(y)) for m, x, y in v)): c for (w, v), c in old[0].items()} | {((W(1447 + k),), (view(beta, {I(af, 2 * k - 40)}, {I(af, 2 * k - 39)}),)): 1 for k in range(24, 28)}, 'the first sum of a full item')
    return len(have) + 1, len(dropped) + 1

def node(P, row, with_gates):      # a keyed four-slot node, for climbs of up to cl steps
    cl, bit, side, off, sel, root, gate, y, keyed, one, t, dep, cb, NL, mu, *LB = row; L, B, want = LB[::2], LB[1::2], set(); pad = lambda d: d | 0x80 << 56
    io = lambda c, l, ch: frozenset([I(c, l)] + [O(c - 1, l)] * bool(ch)); at = lambda c0, n, j, ch: io(c0 + (j // 16 if j < 16 * n else j - 16 * n), j % 16 if j < 16 * n else 16, ch or (j > 15 and j != 16 * n))
    def string(c0, n, length, d, ch):
        extra = max(0, (length - 128 * n) // 8)
        return {same(io(c0 + b, l, b or ch)) for b in range(n) for l in range(17, 25)} | {same(io(c0 + b, 16, b or ch), pad(d) * (b == n - 1)) for b in range(n) if b == n - 1 or b >= extra} | {same(at(c0, n, j, ch)) for j in range(length // 8, 16 * n)}
    single = lambda c, d: {same({I(c, l)}, pad(d) * (l == 16)) for l in range(16, 25)}; c, late = t * cb, []
    for q in range(t):
        want |= string(q * cb, cb, 8 * NL, 0x11, 0)
        for d in range(dep): want |= single(c, 0x12) | step(c - 1 if d else q * cb + cb - 1, c, bit + q * dep + d); c += 1
        late += [{((), (view([1 << i for i in range(128)], {O(c - 1, 2 * k)}, {O(c - 1, 2 * k + 1)}),)): 1} for k in range(4)]
    start = [c + sum(B[:i]) for i in range(8)]; c += sum(B); header = c + 8 + 7 * cl
    want |= {same({I(start[0], l)}) for l in range(4, 16)} | string(header, 4, 496, 0x15, 0) | single(header + 4, 0x16) | {same({O(header + 3, l), I(header + 4, l)}) for l in range(8)} | {same({O(start[1] - 1, l), I(header + 4, 8 + l)}) for l in range(8)}
    for i in range(8):
        want |= string(start[i], B[i], L[i], 0x13, i); levels = [start[i] + B[i] - 1 if i else header + 4]
        for e in range(cl if i else 8): want |= single(c, 0x14) | step(levels[-1], c, side) | ({same({I(c, l)}, gate=(W(off + e),)) for l in range(8, 16)} if i else set()); levels.append(c); c += 1; side += 1
        want |= {(frozenset([((), (W(root + 4 * i + l // 2), l % 2))] + [((W(sel + e),), O(x, l)) for e, x in enumerate(levels)]), ALL, 0) for l in range(8)} if i else public(outs(levels[8]), root)
    want |= {same(io(start[7] + B[7] - 1, l, 1)) for l in range(10, 16)}; third = largest(P); have, other = sort(P, [third]); element = lambda i, j: view(beta, at(start[i], B[i], 2 * j, i), at(start[i], B[i], 2 * j + 1, i))
    strata = {e for r in late for e in on_lanes(r)}; alone = {same((), 0, 0, (W(y), h)) for h in (0, 1)}; compare(have, want | strata | alone, 'the hashing of a node'); need(header + 5 == P.calls, 'the number of calls')
    need(other[:5] == [{((), (element(2, 316 * k + 63),)): 1} for k in range(4)] + [{((), (element(2, 1328),)): 1, ((W(y),), ()): 1}] and len(other) == 6, 'the sums of a node')
    # the other linear tests share one row, in which each element or symbol of the body has a weight of its own
    k, row, za, NZ = 0, {}, B[7] - 28, 1768; late = lambda k, v: row.update({((('late', k),), (v,)): 1}); part = lambda m, w: [[m[i % w] * (i // w == j and i < 64) for i in range(128)] for j in range(64 // w)]
    for i in (0, 2, 3, 4, 5, 6):
        for j in range(L[i] // 16): late(k, element(i, j) if i else view([1 << b for b in range(128)], at(start[0], B[0], 2 * j, 0), at(start[0], B[0], 2 * j + 1, 0))); k += 1
    z = lambda m, y: view(m[y % 4], at(start[7], B[7], y // 4, 1)); high, trace = part([mul(b, beta[64]) for b in beta[:16]], 16), part([functools.reduce(lambda a, _: mul(a, a) ^ b, range(15), b) for b in beta[:16]], 16)
    for e in range(L[1] // 4): late(k + e, view(part(beta, 32)[e % 2], at(start[1], B[1], e // 2, 1)))
    for e in range(2 * NZ): late(k + e, z(high, 64 * za + e // 2 if e % 2 else e // 2 + 1792 * (e >= 128 * za)))
    k += L[1] // 4; [late(k + e, z(trace, 64 * za + e)) for e in range(NZ)]; k += NZ
    for q in range(t): [late(k + 4 * NL * q + j, view(symbol_map[j % 4], at(q * cb, cb, j // 4, 0))) for j in range(4 * NL)]
    need(other[5] == row, 'the row of late words of a node')
    if with_gates: gate_row(P, third, [element(6, j) for j in range(1640)], gate, [((W(gate + 242),), None)], Forms())
    return len(have)

def main():
    N, rows = {}, {}
    for line in open(D + '/numbers'):
        w = line.split()
        if len(w) > 2: rows[w[0]] = list(map(int, w[1:]))
        else: N[w[0]] = int(w[1])
    at, base = ({l.split()[0]: int(l.split()[1]) for l in open(D + '/%s/numbers' % k)} for k in ('lifted', 'base')); load = lambda f: Program(D + '/' + f)
    print('the basis gives an isomorphism of fields:', all(mul(beta[i], beta[j]) == phi(tables.mul(1 << i, 1 << j)) for i in range(128) for j in range(i + 1)), '| Iv inverts chi on bits:', chi_is_inverted())
    checks = [('cap', lambda P, g=True: cap(P, N, g)), ('node0', lambda P, g=True: node(P, rows['node0'], g)), ('node3', lambda P, g=False: node(P, rows['node3'], g)), ('head17', lambda P, g=0: head(P, 17)), ('lifted/pair', lambda P, g=0: full(P, load('base/pair'), at, base))]
    print('cap:', checks[0][1](load('cap')), '| the gates are those of S2'); print('four-slot node, equations on lanes at depths 0, 2, 4, 8:', *(node(load('node%d' % j), rows['node%d' % j], True) for j in range(4)), '| the gates are those of S2')
    print('heads, equations of the 18 types:', *(head(load('head%d' % j), j) for j in range(18))); print('full items, rows added and dropped: group alone %s, with approval %s' % tuple(full(load('lifted/' + k), load('base/' + k), at, base) for k in ('full', 'pair')))
    print("one-slot tops are the logged design's:", all(open(D + '/node%d' % j, 'rb').read() == open(D + '/base/node%d' % j, 'rb').read() for j in range(4, 8)))
    import random; R = random.Random(1)
    for name, check in checks:      # leave out a row, or alter a lane, a word, a term or a constant
        P, refused = load(name), 0
        for k in range(12):
            Q = copy.copy(P); Q.rows, Q.fixed, Q.wires = list(P.rows), list(P.fixed), list(P.wires); kind = k % 6; pick = lambda t: R.choice([i for i, w in enumerate(P.wires) if w[0] == t and (t != 'sum' or w[2] + w[3] + w[4])])
            if kind == 0: Q.rows.remove(R.choice([r for r in P.rows if P.wires[r][0] != 'sum' or any(P.wires[r][1:])]))
            if kind == 1: Q.fixed.pop(R.randrange(len(P.fixed)))
            if kind == 2: i = R.randrange(len(P.fixed)); Q.fixed[i] = P.fixed[i][0], P.fixed[i][1] ^ 1 << R.randrange(64)
            if kind == 3: i = pick('view'); w = P.wires[i]; Q.wires[i] = w[:2] + [frozenset((c, l ^ 2) for c, l in w[2]), w[3]]
            if kind == 4: i = pick('word'); Q.wires[i] = ['word', P.wires[i][1] ^ 1]
            if kind == 5: i = pick('sum'); w = list(P.wires[i]); j = next(j for j in (4, 3, 2) if w[j]); w[j] = w[j][1:]; Q.wires[i] = w
            try: check(Q, kind > 2)
            except (Refused, AssertionError): refused += 1
        print('planted faults in %s: refused %d of 12' % (name, refused), flush=True)
try: main()
except Refused as e: raise SystemExit('refused: %s' % e)
