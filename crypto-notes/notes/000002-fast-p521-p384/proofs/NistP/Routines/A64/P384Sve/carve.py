"""A function on whole words, cut into parts: products in one lane, sums of limbs, and what the general registers do (not trusted)."""
import collections, itertools, sys
import outline as O

p, M64, U = 2**384 - 2**128 - 2**96 + 2**32 - 1, 2**64 - 1, 2**48
LIMB, WORD = [U**i for i in range(8)], [2**(64 * i) for i in range(6)]
signed = lambda v, w=64: (v & (1 << w) - 1 ^ 1 << w - 1) - (1 << w - 1)
slices = lambda w: [(a, int(b), int(c)) for a, b, c in (x.split(':') for x in w[1:])]
const = lambda a: a[0] == '0'


def fold(w):
    """the value of a statement on constants"""
    if w[0] == 'cat':
        v, pos = 0, 0
        for a, lo, n in slices(w):
            v, pos = v | (int(a, 16) >> lo & (1 << n) - 1) << pos, pos + n
        return v & M64
    o, a, b, c = w[1], *(int(x, 16) for x in w[2:5])
    s = signed(a) + signed(b) + c % 2
    return {'add': a + b, 'sub': a - b, 'mul': a * b, 'sar': signed(a) >> min(b, 63), 'smulh': signed(a) * signed(b) >> 64, 'umulh': a * b >> 64, 'xor': a ^ b, 'or': a | b, 'and': a & b,
            'adc': a + b + c % 2, 'sbb': a - b - c % 2, 'carry:64': a + b + c % 2 >> 64, 'borrow:64': int(a < b + c % 2), 'ltu': int(a < b), 'eqz': int(a == 0), 'mux': b if a else c,
            'ovfAdd:64': int(not -2**63 <= s < 2**63)}[o] & M64


def simple(w):
    """an atom for the statement, where a constant decides it"""
    if w[0] != 'op':
        return None
    o, a, b, c = w[1:5]
    if o in ('mul', 'smulh', 'umulh', 'and') and '0x0' in (a, b) or o == 'carry:64' and c == '0x0' and '0x0' in (a, b):
        return '0x0'
    if o in ('add', 'sub', 'xor', 'or') and b == '0x0':
        return a
    if o in ('add', 'xor', 'or') and a == '0x0':
        return b
    if o == 'mux' and const(a):
        return b if int(a, 16) else c


def flat(f, table, keep=()):
    """f with its calls put in; constants are folded and equal statements joined.  g.sites: (function, arguments, results) of the outer calls"""
    g, seen = O.Fn(f.name, f.n), {}
    g.sites = []

    def put(h, args, top=False):
        m = dict(zip(h.ins(), args))
        for b, w in sorted({b: w for b, w in h.at.values()}.items()):
            w = O.rename(w, m)
            if w[0] == 'cat':
                w = w[:1] + ['%s:0:%d' % (hex(int(a, 16) >> lo & (1 << n) - 1), n) if const(a) else '%s:%d:%d' % (a, lo, n) for a, lo, n in slices(w)]
                while len(w) > 2 and w[-1].startswith('0x0:'):
                    w = w[:-1]
            if w[0] == 'app' and table[int(w[1])].name in keep:
                new = g.add(w)
            elif w[0] == 'app':
                new = put(table[int(w[1])], w[3:])
                g.sites.append((table[int(w[1])].name, w[3:], new))
            elif not O.nodes(w):
                new = [hex(fold(w))]
            elif x := simple(w):
                new = [x]
            else:
                new = seen.get(tuple(w)) or seen.setdefault(tuple(w), g.add(w))
            m.update(('n%d' % (b + j), a) for j, a in enumerate(new))
        return [m.get(a, a) for a in h.outs]
    g.outs = put(f, g.ins())
    return g


class Element:
    def __init__(s, nodes, weights, ranges=None, kind=''): s.nodes, s.weights, s.ranges, s.made, s.kind, s.local, s.total = nodes, weights, ranges, None, kind, {}, None


class Carve:
    def __init__(s, f, ins, factors=lambda name, args, res: [], leaf=None):
        """ins: the elements among the inputs.  factors: for a call, pairs (results, lists of arguments that are elements)"""
        s.f, s.of, s.calls, s.sums = f, {}, [], {}
        for e in ins:
            e.made = True
            s.own(e)
        for a, w in s.all():      # calls that stay: leaf has the ranges of their operands and results
            if w[0] == 'app':
                res = [s.own(Element(['n%d' % (int(a[1:]) + j + i) for i in range(8)], LIMB, leaf[1], 'call')) for j in range(0, int(w[2]), 8)]
                for e in res:
                    e.site = (w, res)
        s.leaf = leaf
        s.lins, s.upper = {}, {frozenset(w[2:4]) for w in f.body if w[:2] == ['op', 'smulh']}
        s.products()
        s.words()
        for site in f.sites:
            for res, args in factors(*site):
                if (e := s.of.get(res[0])) and e.nodes == res and not e.local:
                    for a in args:
                        if not any(map(const, a)):
                            x = s.sum(a, LIMB)
                            e.local.update((n, x) for n in a)

    def own(s, e):
        for a in e.nodes:
            if not const(a):
                s.of.setdefault(a, e)
        return e

    def all(s): return [('n%d' % b, w) for b, w in sorted({b: w for b, w in s.f.at.values()}.items())]

    def products(s):
        join, upper, nxt, used = {}, {}, {}, set()
        for a, w in s.all():
            if w[0] == 'cat' and len(l := slices(w)) >= 2 and l[0][1:] == (0, 32) and l[1][1:] == (0, 16) and not const(l[0][0]) and not const(l[1][0]) \
                    and sum(x[2] for x in l) in (48, 64) and l[1][0] not in join.values():
                join[a] = l[1][0]
            elif w[:2] == ['op', 'sar'] and w[3] == '0x10' or w[0] == 'cat' and len(w) == 2 and w[1].endswith(':16:48'):
                upper[a] = w[2] if w[0] == 'op' else w[1].split(':')[0]
            elif w[:2] == ['op', 'add']:
                for x, y in (w[2:4], w[3:1:-1]):
                    if x in join and y in upper:
                        nxt[upper[y]] = (a, join[x])
                        used.add(x)
        bits = lambda w: [(x, lo + i) if not const(x) else ('0x0', int(x, 16) >> lo + i & 1) for x, lo, n in slices(w) for i in range(n)]
        for a, w in s.all():      # a lowest limb that occurs only shifted
            if w[0] == 'cat':
                l = slices(w)
                for x, y, z in zip(l, l[1:], l[2:] + [None]):
                    if x[1:] == (0, 32) and y[1:] == (0, 16) and y[0] in nxt and y[0] not in join.values() and not const(x[0]):
                        join[s.f.add(['cat', x[0] + ':0:32', y[0] + ':0:16'] + [y[0] + ':56:8'] * 2 * (z is not None and z[:2] == (y[0], 56)))[0]] = y[0]
        low = {}
        for a, v in join.items():
            if a not in used:
                low.update((b, (a, i)) for i, b in enumerate(bits(s.f.stmt(a))[:48]))
        for a, w in s.all():
            if w[0] == 'cat' and a not in join and any(b in low for b in bits(w)):
                b, out, i = bits(w), [], 0
                while i < len(b):
                    j = i + 1
                    if b[i] in low:
                        x, at = low[b[i]]
                        mine = bits(s.f.stmt(x)) + [('0x0', 0)] * 64
                        while j < len(b) and at + j - i < 64 and b[j] == mine[at + j - i]:
                            j += 1
                        out.append('%s:%d:%d' % (x, at, (64 - i if j == len(b) and all(t == ('0x0', 0) for t in mine[at + j - i:at + 64 - i]) else j - i)))
                    else:
                        while j < len(b) and b[j] not in low and (b[j] == (b[i][0], b[i][1] + j - i) if b[i][0] != '0x0' else b[j] == b[i]):
                            j += 1
                        out.append('%s:%d:%d' % (b[i] + (j - i,)) if b[i][0] != '0x0' else '%s:0:%d' % (hex(b[i][1] * (2**(j - i) - 1)), j - i))
                    i = j
                w[1:] = out
        for a, v in join.items():
            if a not in used:
                l = [a]
                while v in nxt:
                    x, v = nxt[v]
                    l.append(x)
                if len(l) == 8:
                    s.own(Element(l, LIMB, kind='product'))

    def chain(s, a):
        """(chain of carries or element, place in it)"""
        if a in s.of and s.of[a].weights == WORD:
            return id(s.of[a]), s.of[a].nodes.index(a)
        w = s.f.stmt(a)
        if w and w[:2] == ['op', 'ltu'] and w[3] == '0x1':      # a carry turned into a borrow
            return s.chain(w[2])
        if w and w[0] == 'op' and w[1] in ('add', 'adc', 'carry:64', 'sub', 'sbb', 'borrow:64'):
            k = int(w[1][-2:] == '64')
            if w[1] in ('add', 'sub') or w[4] == '0x0':
                return (frozenset(w[2:4]), k) if frozenset(w[2:4]) in s.starts else None
            c = s.chain(w[4])
            return c and (c[0], c[1] + k)

    def words(s):
        st = s.all()
        s.starts = {frozenset(w[2:4]) for a, w in st if w[0] == 'op' and w[1] in ('carry:64', 'borrow:64') and w[4] == '0x0'}
        high, groups = set(), collections.defaultdict(dict)
        for a, w in st:
            if w[:2] == ['op', 'umulh'] or any(x in high for x in O.nodes(w)) and not (w[0] == 'op' and w[1] in ('smulh', 'sar')):
                high.add(a)
            if w[:2] == ['op', 'umulh']:
                for x in w[2:4]:
                    if not const(x) and x not in s.of:
                        c = s.chain(x)
                        assert c, (s.f.name, x, s.f.stmt(x))
                        groups[c[0]][c[1]] = x
        for d in groups.values():
            assert sorted(d) == list(range(6)), (s.f.name, d)
            s.own(Element([d[i] for i in range(6)], WORD, [(0, M64)] * 6, 'number'))
        groups = collections.defaultdict(dict)
        for a, w in st:      # a product that is negated under a mask lies below p
            if w[:2] == ['op', 'xor'] and len(x := [y for y in w[2:4] if y in high and y not in s.of]) == 1 and not any(map(const, w[2:4])) and (c := s.chain(x[0])):
                groups[c[0]][c[1]] = x[0]
        for d in groups.values():
            if sorted(d) == list(range(6)):
                s.own(Element([d[i] for i in range(6)], WORD, [(0, M64)] * 6, 'number')).total = (0, p)
        begins, wordy = {}, lambda x: x in high or x in s.of and s.of[x].weights == WORD
        for a, w in st:
            if w[0] == 'cat' and a not in s.of:
                l = slices(w)
                n = [x for x in l if not const(x[0])]
                if (sum(x[2] for x in l) == 48 or n[0][1:] == (13, 51)) and all(wordy(x[0]) for x in n):
                    begins[n[0][:2]] = a, (n[-1][0], n[-1][1] + n[-1][2])
        place = {s.chain(x): x for x, lo in begins if not lo}
        after = lambda x, e: (x, e) if e < 64 else (place.get((c := s.chain(x)) and (c[0], c[1] + 1)), 0)
        later = {after(*e) for _, e in begins.values()}
        for k in begins:
            l = []
            while k in begins and (l or k not in later) and len(l) < 8:
                l.append(begins[k][0])
                k = after(*begins[k][1])
            if len(l) == 8:
                top = sum(x[2] for x in slices(s.f.stmt(l[7])))
                s.own(Element(l, LIMB, [(0, U - 1)] * 7 + [(0, U - 1 if top == 48 else 16 * U - 1)], 'limbs'))
                shape = {tuple(s.f.stmt(a)[1:]): a for a in l}
                for a, w in st:      # a shifted limb is read off the limb
                    if w[0] == 'cat' and w[1].startswith('0x0:') and tuple(w[2:]) in shape:
                        w[2:] = ['%s:0:%d' % (shape[tuple(w[2:])], 64 - slices(w)[0][2])]
                    elif w[0] == 'cat' and w[1].startswith('0x0:') and const(w[-1]) and tuple(w[2:-1]) in shape:
                        w[2:-1] = ['%s:0:%d' % (shape[tuple(w[2:-1])], sum(x[2] for x in slices(w)[1:-1]))]

    def sum(s, nodes, weights, ranges=None):
        """the element with these words"""
        e = s.of.get(nodes[0])
        if e and e.nodes == nodes and e.weights == weights:
            return e
        return s.sums.setdefault((tuple(nodes), str(ranges)), Element(nodes, weights, ranges, 'sum'))

    def lin(s, a):
        """(place of the limb, {element: factor}) for a sum of limbs of one place; None for anything else"""
        if a not in s.lins:
            w, e, r = s.f.stmt(a), s.of.get(a), None
            if e:
                r = (e.nodes.index(a), {id(e): 1}) if e.weights == LIMB else None
            elif w[:2] == ['op', 'sext:8']:
                r = (None, {w[2]: 1})
            elif w[0] == 'cat' and len(w) == 9 and len(set(w[1:])) == 1:      # a mask from a byte
                r = (None, {w[1].split(':')[0]: 1})
            else:
                t = [(w[2], 1), (w[3], 1 if w[1] == 'add' else -1)] if w[0] == 'op' and w[1] in ('add', 'sub') else \
                    [(w[2], int(w[3], 16))] if w[:2] == ['op', 'mul'] and const(w[3]) else [(w[3], int(w[2], 16))] if w[:2] == ['op', 'mul'] and const(w[2]) else \
                    [(l[1][0], 1 << l[0][2])] if w[0] == 'cat' and len(l := slices(w)) == 2 and l[0][0] == '0x0' and l[1][1] == 0 and l[0][2] + l[1][2] == 64 else None
                t = t and [(s.lin(x), c) for x, c in t if not const(x)]
                if t and all(x for x, c in t) and len(at := {x[0] for x, c in t} - {None}) <= 1:
                    d = collections.Counter()
                    for x, c in t:
                        for k, v in x[1].items():
                            d[k] = (d[k] + c * v) % 2**64
                    r = (next(iter(at), None), {k: v for k, v in d.items() if v})
            s.lins[a] = r
        return s.lins[a]

    def factors(s, e):
        """the factors of a product that are sums of several elements become elements"""
        seen, todo, groups = set(), list(e.nodes), collections.defaultdict(dict)
        while todo:
            a = todo.pop()
            if a not in seen and not const(a) and s.of.get(a, e) is e:
                seen.add(a)
                w = s.f.stmt(a)
                todo += O.nodes(w)
                if w[:2] == ['op', 'mul'] and frozenset(w[2:4]) not in s.upper and not const(w[2]) and not const(w[3]):
                    for x in w[2:4]:
                        if (l := s.lin(x)) and len(l[1]) > 1:
                            groups[frozenset(l[1].items())][l[0]] = x
        for d in groups.values():
            if len(d) == 8:
                x = s.sum([d[i] for i in range(8)], LIMB)
                e.local.update((n, x) for n in x.nodes)

    def make(s, e):
        """the call of a part that gives e, after those that give its arguments"""
        if e.made:
            return
        if e.kind == 'call':
            w, res = e.site
            ins = [x if all(map(const, x)) else s.sum(x, LIMB, s.leaf[0][k % 3]) for k in range(len(w[3:]) // 8) for x in [w[3 + 8 * k:11 + 8 * k]]]
            for x in res:
                x.made = (None, [y for y in ins if isinstance(y, Element)])
            for x in res[0].made[1]:
                s.make(x)
            res[0].args = ins
            s.calls.append(res[0])
            return
        if e.kind == 'product' and not e.local:
            s.factors(e)
        at = lambda a: e.local.get(a) or (s.of.get(a) if s.of.get(a) is not e else None)
        need, todo, ins = set(), [a for a in e.nodes if not const(a)], []
        while todo:
            a = todo.pop()
            if x := at(a):
                if x not in ins:
                    ins.append(x)
            elif a not in need:
                w = s.f.stmt(a)
                assert w, '%s: an element needs the input %s' % (s.f.name, a)
                need.add(a)
                todo += O.nodes(w)
        order, seen = [], set()

        def visit(a):       # in an order that does not depend on the order of the code
            stack = [(a, False)]
            while stack:
                a, done = stack.pop()
                if done:
                    order.append(a)
                elif a in need and a not in seen:
                    seen.add(a)
                    stack.append((a, True))
                    stack += [(x, False) for x in reversed(O.nodes(s.f.stmt(a)))]
        for a in e.nodes:
            visit(a)
        first = {}
        for a in order:
            for x in O.nodes(s.f.stmt(a)):
                if x not in need:
                    first.setdefault(id(at(x)), len(first))
        ins.sort(key=lambda x: first.get(id(x), 99))
        start = dict(zip(map(id, ins), itertools.accumulate([0] + [len(x.nodes) for x in ins])))
        g, m = O.Fn('part', sum(len(x.nodes) for x in ins)), {}
        word = lambda a: m[a] if a in m else a if const(a) else 'n%d' % (start[id(at(a))] + at(a).nodes.index(a))
        for a in order:
            w = s.f.stmt(a)
            m[a] = g.add(O.rename(w, {b: word(b) for b in O.nodes(w)}))[0]
        g.outs = list(map(word, e.nodes))
        e.made = (g, ins)
        for x in ins:
            s.make(x)
        s.calls.append(e)

    def sequence(s, outs):
        """outs: for each result element its slots, weights and ranges"""
        s.results = []
        for at, ws, rs in outs:
            l = [(s.f.outs[j], w, r) for j, w, r in zip(at, ws, rs) if not const(s.f.outs[j])]
            if l:
                e = s.sum(*map(list, zip(*l)))
                s.make(e)
                s.results.append(e)

    def text(s, number):
        """the function as calls; number gives the number of the part that makes an element"""
        g, at = O.Fn(s.f.name + '_calls', s.f.n), {}
        word = lambda e: [a if e.made is True else at[id(e), i] for i, a in enumerate(e.nodes)]
        for c in s.calls:
            if c.kind == 'call':
                new = g.add(c.site[0][:3] + [a for x in c.args for a in (word(x) if isinstance(x, Element) else x)])
                at.update(((id(x), i), new[8 * k + i]) for k, x in enumerate(c.site[1]) for i in range(8))
                continue
            new = g.add(['app', str(number(c)), str(len(c.nodes))] + [a for x in c.made[1] for a in word(x)])
            at.update(((id(c), i), a) for i, a in enumerate(new))
        m = {a: b for e in s.results for a, b in zip(e.nodes, word(e))}
        g.outs = [m.get(a, a) for a in s.f.outs]
        assert all(const(a) or a in m or int(a[1:]) < s.f.n for a in s.f.outs), s.f.name
        return g
