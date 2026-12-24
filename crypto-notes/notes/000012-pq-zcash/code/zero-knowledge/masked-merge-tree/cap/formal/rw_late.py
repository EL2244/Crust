# rw_late.py: the late equations against Section 5, the pads and masks, the top's slot against the slot of a node, and the sizes
import collections
from tables import mul, tau
from equations import need, join, split
NODE = None      # the tables of a slot that holds a node
def add(d, k, c=1):
    d[k] = d.get(k, 0) ^ c
    if not d[k]: del d[k]
mono = lambda *v: tuple(sorted(x for y in v for x in ((y,) if isinstance(y, str) else y)))

def run(E, late, slot):
    T = E.T; n, N, d0, d, J = T.contents, T.cards, T.d0, T.d, T.batches; L = [T.shape['length%d' % k] for k in range(6)]
    sigma = lambda i: 's.%d.1.0' % i; power = lambda i, e: ('pow.%s.%d' % (sigma(i), e),) * (e > 0); lag = lambda i, m, x: 'lag.%s.%d.%d' % (sigma(i), m, x)
    chi = [None, 's.7.1.1', 's.7.1.2', 's.7.1.3', 's.7.2.0', 's.7.2.1', 's.7.2.2']; m = ['c.1.2.%d' % j for j in range(10)]
    # ---- a claim is scale x (its first value) + the sum of weight x (value sent + pad). Message i answers challenge i - 1 and is answered by sigma(i)
    class Claim:
        def __init__(s): s.scale, s.sent = (), {}
        def move(s, scale, weights): s.scale = mono(s.scale, scale); s.sent = {k: [mono(x, scale) for x in v] for k, v in s.sent.items()}; s.sent.update(weights)
        def grid(s, i, at, side): l = lambda x: lag(i, 2 * side - 1, x); s.move(l(0), {'sent.%d.%d' % (i, at + x - 1): [(l(x),)] + [(l(0),)] * (x < side) for x in range(1, 2 * side - 1)})
        def product(s, i, length): s.move(power(i, length - 1), {'sent.%d.%d' % (i, e - (e >= length)): [power(i, e)] for e in range(2 * length - 1) if e != length - 1})
    c1, c2, c3, c4 = Claim(), Claim(), Claim(), Claim()
    for k in range(6): c1.product(k + 2, L[k]) if k < 4 else c1.grid(k + 2, 0, L[k])
    c2.grid(2, 2 * L[0] - 2, d0); c2.grid(3, 2 * L[1] - 2, d0); c3.grid(7, 2 * L[5] - 2, 64); c4.grid(8, 0, d); c4.grid(9, 0, d)
    E1, E2, E3, E4 = 'sent.4.%d' % (2 * L[2] - 2), 'sent.4.%d' % (2 * L[2] - 1), 'sent.10.0', 'sent.10.1'
    at0 = lambda p: (lag(2, d0, p // d0), lag(3, d0, p % d0)); k4 = c4.scale; k1, k3 = mono(k4, c1.scale), mono(k4, chi[2], c3.scale)
    gamma = lambda b: tuple('tilde.%s.%d.%d' % (sigma(k + 2), k, b) for k in range(6))
    # ---- what stands in the tables
    def words(terms):      # word number -> weight; each word is read whole, against the basis
        out = collections.defaultdict(dict)
        for (u, at, *_), f, r, c in terms:
            if u != 'words': continue
            t = E.forms[f][1]; k = t[0][0] // 128; need(t == tuple((128 * k + b, (), 1 << b) for b in range(128)) and k < 12, 'a pad or mask is not a word of its own'); add(out[768 * at[0] + 64 * k + at[1]], r, c)
        return out
    theta, pairs = {}, collections.defaultdict(set); grid = lambda v, i, side: v.startswith('lag.%s.%d.' % (sigma(i), side)); index = lambda v: int(v.split('.')[-1])
    def relative(u, r):
        th = tuple(v for v in r if v.startswith(('c.1.0.', 'c.1.1.'))); a = [index(v) for i in (2, 3) for v in r if grid(v, i, d0)]; b = [index(v) for i in (8, 9) for v in r if grid(v, i, d)]
        rest = [v for v in r if v not in th and not any(grid(v, i, s) for i, s in ((2, d0), (3, d0), (8, d), (9, d)))]
        if th: need(len(th) == 2 and th[0][4] != th[1][4] and theta.setdefault(u, th) == th, 'a child has two weights theta'); rest.append('theta')
        if a: need(len(a) == 2 and u[0] == 'card' and 0 <= a[0] * d0 + a[1] - 4 * u[1] < 4, 'a slot is not at its position'); rest.append('slot.%d' % (a[0] * d0 + a[1] - 4 * u[1]))
        if b: need(len(b) == 2, 'a pair has no position'); pairs[u].add(b[0] * d + b[1]); rest.append(b[0] * d + b[1])
        return [v.rsplit('.', 1)[0] if isinstance(v, str) and v in ('listed.%d' % u[1], 'named.%d' % u[1], 'fold.content.%d' % u[1]) else v for v in rest]
    units = {}
    for l, terms in late.items():
        units[l] = collections.defaultdict(list)
        for (u, i, where, which), f, r, c in terms:
            if u in ('card', 'content', 'stream'): units[l][u, i].append((where, which, f, relative((u, i), r), c))
    flat = {}
    def expand(u, v):
        rank = {p: 'pair.%d' % i for i, p in enumerate(sorted(pairs[u]))}; key = u[0], tuple(sorted((w, str(x), x, f, mono(*[rank.get(y, y) for y in r]), c) for w, x, f, r, c in v))
        if key not in flat:
            out = flat[key] = {}; table = [(T.oF, J), (T.oP, J)] if u[0] == 'card' else [(T.cP, J)]
            for where, _, which, f, r, c in key[1]:
                for w, p, (bit,) in E.bits(where, which, f):
                    if not (bit[0] == 'a' and any('past.%d' % (bit[1] - o) in p for o, _ in table)): add(out, (bit, mono(p, r)), mul(w, c))
        return flat[key]
    # ---- Section 5
    def word(o, k, w):
        for b in range(128): add(o, (('word', k, b), mono(w)), 1 << b)
    def small(o, a, b, w):
        for i in range(a, b): add(o, (('small', i), mono(w)), 1 << i)
    def vector(o, at, count, f):
        for i in range(count):
            for w, c in f(i): add(o, (('a', at + i), mono(w)), c)
    def header(o, y, w, c):      # symbol y of the string that the card's first four calls absorb
        for j in range(16):
            for side, k in [('in', y // 64)] + [('out', y // 64 - 1)] * (y > 63): add(o, ((side, k, 16 * (y % 64) + j), mono(w)), mul(c, 1 << j))
    number = lambda w: lambda b: [(w, b << 20)] * (b > 0); on = T.oFinal
    def slots(u):      # cl2
        o, w = {}, lambda j: (c2.scale, 'theta', m[j])
        if u[0] == 'content': word(o, 0, mono(*w(8))); small(o, 16, 20, mono(*w(9))); vector(o, T.cP, J, number(mono(*w(9)))); return o
        add(o, (('a', on), mono(*w(0)))); vector(o, T.oPosition, 8, lambda i: [(mono(*w(0)), 256 << i)]); vector(o, T.oF, J, lambda b: [(mono(*w(1 + h), 'lab.%d.%d' % (b, h)), 1) for h in (0, 1)])
        word(o, 4, mono(*w(3))); [word(o, c, mono(*w(4 + c))) for c in range(4)]; word(o, 5, mono(*w(8))); small(o, 0, 20, mono(*w(9))); vector(o, T.oP, J, number(mono(*w(9)))); add(o, (('a', on), mono(*w(9))), 1 << 29); return o
    def last(u):      # cl4
        o = {}; word(o, 5 * (u[0] == 'card'), mono(k1, 'theta'))
        if u[0] == 'content':
            vector(o, T.cP, J, lambda b: [(mono(k4, 'theta', 'listed', 'fold.content', gamma(b)), 1)])
            for i in range(544): add(o, (('in', 0, 512 + i), mono(k3, 'named', 'theta', m[i // 128])), 1 << i % 128)
        return o
    def end2(u):
        o = {}
        for c in range(4):
            s = 'slot.%d' % c; header(o, 16 + c, (s, m[0]), 1); [header(o, 24 + 56 * c + p, (s, m[1 + p // 8]), tau(2 * (p % 8))) for p in range(56)]; word(o, c, (s, m[8]))
            vector(o, T.oF, J, lambda b: [((s, m[9], 'pattern.%d.%d' % (b, c)), 1)] + number((s, m[9]))(b)); add(o, (('a', on), mono(s, m[9])), 1 << 29)
        return o
    def end3(u):
        o, card = {}, u[0] == 'card'; vector(o, T.oU, d0, lambda i: [(('theta', chi[1], 'pair.%d' % card, lag(2, d0, i)), 1)])
        if not card: vector(o, T.cG, 64, lambda i: [(('theta', chi[2], 'pair.1', lag(7, 64, i)), 1)]); return o
        w = 'theta', 'pair.0'; vector(o, T.oF, J, lambda b: [(w + ('fold.batch.%d' % b,), 1)]); [word(o, c, w + ('fold.sw.%d' % c,)) for c in range(5)]; vector(o, T.oPosition, 8, lambda i: [(w + ('fold.sw.%d' % (5 + i),), 1)]); return o
    def end4(u):
        o, card = {}, u[0] == 'card'; vector(o, T.oV, d0, lambda i: [(('pair.%d' % card, lag(3, d0, i)), 1)])
        if card: vector(o, T.oP, J, lambda b: [(('pair.0',) + gamma(b), 1)])
        else: vector(o, T.cH, 64, lambda b: [(('pair.1', lag(7, 64, a), m[k], 'window.%d.%d' % (64 * a + b, k) if k < 4 else 'anchor.%d' % (64 * a + b)), 1) for a in range(64) for k in range(5)])
        return o
    children = [('card', i) for i in range(1, N)] + [('content', i) for i in range(n)]; found, pads, masks, cells = {}, {}, {}, {}
    for l, terms in late.items():
        need(len(l) == 1, 'a late equation has a product as its weight'); const = {}; [add(const, r, c) for r, c in E.constant[l]]; w = words(terms); cells[l] = [t for t in terms if t[0][0] in ('slot', 'wide')]
        key = next((v for r in const for v in r if v.startswith('ey.')), None)
        if key:
            i, h = map(int, key.split('.')[1:]); need(const == {(key,): 1} and list(w.values()) == [{('ex.%d' % i,): 1}] and list(units[l]) == [('stream', 0)] and not cells[l] and expand(('stream', 0), units[l]['stream', 0]) == {(('in', 0, 128 * h + b), ()): 1 << b for b in range(128)}, 'the equation of a key point')
            found[key] = l; masks['slope', i, h] = next(iter(w)); continue
        name = next((k for k, r in dict(cl2=mono(E1, E2), cl4=mono(E3, E4), E2=(E2,), E3=(E3,), E4=(E4,)).items() if r in const), None); need(name and name not in found, 'a late equation that Section 5 does not have'); found[name] = l
        claims = dict(cl2=[(c2, ())], cl4=[(c4, ()), (c1, k4), (c3, mono(k4, chi[2]))]).get(name, []); want = {dict(cl2=mono(E1, E2), cl4=mono(E3, E4), E2=(E2,), E3=(E3,), E4=(E4,))[name]: 1}
        by_weight = {frozenset(v.items()): k for k, v in w.items()}; need(len(by_weight) == len(w), 'two pads have one weight')
        for claim, scale in claims:
            for s, v in claim.sent.items():
                [add(want, mono(x, scale, s)) for x in v]; p = by_weight.pop(frozenset((mono(x, scale), 1) for x in v), None); need(p is not None, 'a value sent has no pad'); pads[s] = p
        if name == 'cl2':
            for i in range(n): w_ = mono(c2.scale, theta['content', i], 'listed.%d' % i); add(want, mono(w_, m[9]), 8 | 1 << 29); [add(want, mono(w_, m[1 + h], 'label.%d.%d' % (i, h))) for h in (0, 1)]
        if name == 'cl4': add(want, mono(k4, chi[1], E1))
        need(const == want, 'the target of %s is not that of Section 5' % name); need(len(by_weight) == (name != 'cl2'), 'the mask of ' + name)
        if by_weight: (weight, p), = by_weight.items(); masks[name] = p; masks[name, 'weight'] = weight
    need(len(found) == 19, 'a late equation is missing'); top = {}
    for name, f in dict(cl2=slots, cl4=last, E2=end2, E3=end3, E4=end4).items():
        have = units[found[name]]; want = children if name != 'E2' else [('card', i) for i in range(N)]; memo = {}
        if name == 'E3':
            o = expand(('card', 0), have.pop(('card', 0), []))
            for c in range(4): r = next((r for b, r in o if b == ('word', c, 0)), ()); a = [index(v) for i in (8, 9) for v in r if grid(v, i, d)]; need(len(a) == 2, "the top's products"); top[c] = a
            w = {}; [word(w, c, (chi[3 + c], lag(8, d, top[c][0]), lag(9, d, top[c][1]))) for c in range(4)]; need(o == w, "the top's native values in E3")
        need(sorted(have) == sorted(want), name + ' reads other rows than those of Section 5')
        for u in want:
            o = expand(u, have[u])
            if (id(o), u[0]) not in memo: memo[id(o), u[0]] = 1; need(o == f(u), '%s does not read a %s as Section 5 says' % (name, u[0]))
    need(len(set(theta.values())) == len(children), 'two children share theta')
    one = lambda *v: frozenset([(mono(*v), 1)]); need(masks['cl4', 'weight'] == one(k4, chi[1], at0(4 * N)) and masks['E2', 'weight'] == one(at0(4 * N + 1)) and 4 * N + 2 <= d0 * d0, 'eta_1 and eta_2 are not at idle positions')
    idle = [[index(v) for i in (8, 9) for v in next(iter(masks[k, 'weight']))[0] if grid(v, i, d)] for k in ('E3', 'E4')]; need(all(masks[k, 'weight'] == one(lag(8, d, a), lag(9, d, b)) for k, (a, b) in zip(('E3', 'E4'), idle)), 'eta_3 and eta_4')
    places = [p for u in children for p in pairs[u]] + [a * d + b for a, b in idle + list(top.values())]; need(len(set(places)) == len(places) == 2 * len(children) + 6, 'two pairs share a position')
    own = list(pads.values()) + [v for k, v in masks.items() if k[-1] != 'weight']; need(len(set(own)) == len(own) and min(own) >= 32, 'a pad, mask or slope shares its entries')
    n_slot = top_slot(E, slot, cells, found, k4, chi, {c: (lag(8, d, a), lag(9, d, b)) for c, (a, b) in top.items()})
    read = {p for kind, t in E.forms if kind == 'entry' for p, *_ in t} | {i for (i,), _ in T.t['wide']} | set(range(1604)) | set(range(1620, 1624))      # the gates read entries 0-1603 and 1620-1623
    need(all(T.entries[p] >= 11 for p in read) and sorted(x for x in T.entries if x >= 0) == list(range(1624)), 'a masked entry is read'); side = max(L[4], L[5], d0, d, 64)
    need(max(side, *L) <= 244 and T.m3 <= 1081, 'a grid is too large')
    # polynomial s packs group s. The first two hold the wide cell, and the others take the weights of group s - 2 of the grid. After 64 places for masks, they form sets of eight
    g = T.groups + 2; need(T.ints['data'] == list(range(g)) and T.ints['weight'][2:] == list(range(g - 2)) and min(T.ints['weight'][:2]) > T.groups and (64 + g + 7) // 8 <= 255, 'positions of the polynomials')
    return '%d in the slot; %d pads; %d polynomials; sides at most %d, lengths at most %d' % (n_slot, len(pads), g, side, max(L))

def top_slot(E, slot, cells, found, k4, chi, pair):
    """The top's slot has the equations of a node's slot at depth 0 and position 0. Omega is read from card 0, and the four products move to cl4 and E4."""
    want = collections.defaultdict(dict); product = {'c.10.8.%d' % (5 * c + 4): c for c in range(4)}
    for kind in 'cell', 'wide', 'target':
        for i, poly in NODE.t[kind]:
            place = ('slot', i[0], 'out' if i[1] else 'in', i[2]) if kind == 'cell' else ('wide', 0, 'gate', i[0]) if i else None
            for m, c in poly:
                if any(v.startswith('sw.position') or v.startswith('n.depth') and v != 'n.depth.0' for v in m): continue
                l, r = split(tuple(v for v in m if v != 'n.depth.0'))
                if not place and l[-1] in ('c.10.7.48', 'c.10.7.49', 'c.10.7.50', 'c.10.7.51'): continue      # selectors of rounds
                if r == ('sw.omega',):
                    for b in range(128): add(want[l], (('card', 0, 'word', 4, b), ()), mul(c, 1 << b))
                elif l[0] in product:
                    k = product[l[0]]
                    if r == ('sw.nv.%d' % k,): add(want[found['E4']], (place, mono(pair[k])), c)
                    else: add(want[found['cl4']], (place, mono(r, k4, chi[3 + k])), c)
                else: add(want[l], (place, r), c)
    # U: each entry of the wide row is tied, and the hints are words whose bits are read under powers of squaring
    for e in range(1640):
        l = mono('c.10.1.%d' % (32 + e // 64), 'c.10.2.%d' % (e % 64), 'c.10.20.20'); hint = e - 1604 if 1604 <= e < 1620 else e - 1608 if e >= 1624 else None
        if hint is None: add(want[l], (('wide', 0, 'entry', e), ()))
        else:
            for b in range(128):
                add(want[l], (('word', hint, b), ()), 1 << b); x = 1 << b
                for _ in range(e % 16): x = mul(x, x)
                add(want['c.10.7.63' if hint < 16 else 'c.10.7.54',], (('word', hint, b), ()), x)
    have = collections.defaultdict(dict)
    for l, terms in list(slot.items()) + list(cells.items()):
        for p, f, r, c in terms:
            if f is None: add(have[l], (p, r), c)
            elif p[0] == 'words':
                for e, s, w in E.forms[f][1]: need(e < 128 and p[1][0] == 0, "the slot reads a pad"); add(have[l], (('word', p[1][1], e), join(r, s)), mul(w, c))
            else:
                for w, s, bits in E.bits(p[2], p[3], f): add(have[l], (p[:2] + bits[0], join(r, s)), mul(w, c))
        if l in slot: [add(have[l], (None, r), c) for r, c in E.constant.get(l, [])]
    have, want = ({k: v for k, v in x.items() if v} for x in (have, want)); need(have == want, "the top's slot is not the slot of a node"); return len(slot)
