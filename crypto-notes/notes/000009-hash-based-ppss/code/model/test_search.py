#!/usr/bin/env python3
"""Tests of search.py: values, knowledge, worlds and the search on small models with known answers, then the quick lines of verdicts.txt.  Standard library only."""
import contextlib, importlib.util, io, pathlib, random, re, unittest
from search import *
import search

a, b, c, d = (sym(n) for n in 'abcd')
x, y = sym('x', 2), sym('y', 2)
def know(*view): k = Know(); k.add(view); return k


class Values(unittest.TestCase):
    def test_field(t):
        t.assertEqual((a + b) * c, a * c + b * c); t.assertEqual(((a + b) * c).g, (a * c + b * c).g)
        t.assertEqual((a * b).g, {min(a.g): b.v, min(b.g): a.v})
        t.assertEqual(((a - a).v, (a - a).g), (0, {})); t.assertEqual((a + 1 - a, (a + 1).g), (1, a.g))
        t.assertEqual(((a * 0).v, (a * P).g), (0, {})); t.assertEqual((a * -1 + a).g, {}); t.assertEqual((a * (b - b)).g, {}); t.assertEqual((a * 3).g, {min(a.g): 3})
        t.assertEqual((const(2) * a).g, {min(a.g): 2}); t.assertEqual((a * const(2)).g, {min(a.g): 2}); t.assertEqual((const(1) + a).g, a.g)
        t.assertEqual((const(0) - a).g, {min(a.g): P - 1}); t.assertEqual((a - const(1)).g, a.g); t.assertEqual((a - b + b).g, a.g)
        t.assertEqual(const(P + 1), 1); t.assertEqual(const(1), P + 1); t.assertNotEqual(a, b); t.assertNotEqual(a, 'a'); t.assertEqual(hash(a + 0), hash(a))
        t.assertTrue(all(SMALL <= sym(('s', i)).v < P for i in range(50)))
    def test_bits(t):
        t.assertEqual(((x + x).v, (x + x).g), (0, {})); t.assertEqual(x - y, x + y); t.assertEqual((x + y).v, x.v ^ y.v); t.assertEqual((x + 3).v, x.v ^ 3)
        t.assertEqual(const(5, 2).v, 5); t.assertEqual(const(5, 2), 5); t.assertNotEqual(const(5, 2), 1); t.assertEqual((x + y).m, 2)
        for f in (lambda: x * y, lambda: x * 1, lambda: a * x, lambda: a + x, lambda: a - x, lambda: x - a, lambda: leaves(1.5), lambda: leaves((1.5,))): t.assertRaises(ModelError, f)
    def test_symbols(t):
        t.assertEqual(bool(search._C), bool(importlib.util.find_spec('fast')))
        t.assertIs(sym('a'), a); t.assertNotEqual(sym('a', 2), a); t.assertIs(H(a, 1), H(a, 1))
        t.assertEqual(len({H(a), H(b), prf(a), tag(a), commit(a, b), commit(b, a), H(a, b), prf(a, b), tag(a, b), prf(a, m=2), tag(a, m=2)}), 11)
        t.assertEqual([v.m for v in (H(a), prf(a), prf(a, m=2), tag(a), tag(a, m=2), commit(a, b))], [P, P, 2, P, 2, P])
        t.assertEqual(leaves((a, [b, (None, 1, 's')], frozenset({c}))), [a, b, c]); t.assertEqual(leaves(a), [a]); t.assertEqual(leaves(None) + leaves(1) + leaves('s'), [])
        t.assertEqual([repr(v) for v in (a, const(7), H(a, 1), a * 2)], ['a', '<7>', 'H.a.1', '<#%04x>' % ((a * 2).v & 0xffff)]); t.assertEqual(repr(sym('ab')), 'ab')
        for n in (59, 60, 61): v = sym('x' * n); t.assertEqual(repr(v), 'x' * n if n < 60 else 'x' * 50 + '~%x' % min(v.g))
    def test_sharing(t):
        t.assertEqual(peval([a, b, c], 2), a + b * 2 + c * 4)
        for deg in (0, 1, 2):
            s = {i: share('n', a, deg, i) for i in (1, 2, 3, 5)}
            for pts in subsets(s, 1):
                t.assertEqual(know(*[s[i] for i in pts]).knows(a), len(pts) > deg); t.assertEqual(interp({i: s[i] for i in pts}, 0) == a, len(pts) > deg)
            t.assertEqual(interp(s, 4), share('n', a, deg, 4)); t.assertEqual(interp(s, 4).g, share('n', a, deg, 4).g)
        t.assertNotEqual(share('n', a, 1, 1), share('o', a, 1, 1)); t.assertEqual(lag((1, 2)), {1: 2, 2: P - 1}); t.assertEqual(lag((1, 2), 3), {1: P - 1, 2: 2})


class Knowledge(unittest.TestCase):
    def test_span(t):
        k = know(a + b * 2, b * 3 + c)
        t.assertTrue(k.knows(a * 3 - c * 2)); t.assertTrue(k.knows(const(1)))
        for v in (a, b, c, a + b, d, a * b): t.assertFalse(k.knows(v))
        k.add(c); t.assertTrue(k.has((a, [b, c], a * b))); t.assertFalse(k.has((a, d))); t.assertFalse(k.knows(a + d)); t.assertFalse(k.knows(a * d))
        t.assertTrue(know(x + y, y).knows(x)); t.assertFalse(know(x + y).knows(x)); t.assertTrue(know(a, a + d).knows(d))
    def test_oracles(t):
        t.assertTrue(know(a, b).knows(H(a, b))); t.assertFalse(know(a).knows(H(a, b))); t.assertFalse(know(b).knows(H(a, b))); t.assertFalse(know(H(a)).knows(a))
        t.assertTrue(know().knows(H(1, const(2)))); t.assertTrue(know(a).knows(H(H(a)))); t.assertTrue(know(H(a)).knows(H(H(a)))); t.assertTrue(know(H(a)).knows(H(a)))
        t.assertTrue(know(a, c).knows(H(a) + c)); t.assertFalse(know(a).knows(H(a) + c)); t.assertFalse(know(a).knows(H(a) + H(b)))
        for order in itertools.permutations([c + H(a, b), a + d, d, b]): t.assertTrue(know(*order).knows(c))      # a mask comes off once its input is known
        for order in itertools.permutations([c + H(a, b), a + d, d]): t.assertFalse(know(*order).knows(c))
        k = know(c + H(d + H(a))); k.add(d); t.assertFalse(k.knows(c)); k.add(a); t.assertTrue(k.knows(c))
        k = know(c + H(a), d + prf(a)); k.add(a); t.assertTrue(k.has((c, d)))
        t.assertTrue(know(x + prf(a, m=2), a).knows(x)); t.assertTrue(know(c + H(x + y), x + y).knows(c))
    def test_copies(t):
        k = know(c + H(a)); q = k.copy(); q.add((a, d + H(b))); t.assertTrue(q.knows(c)); t.assertFalse(k.has(a) or k.has(c))
        k.add(b); k.add(d + H(b)); t.assertTrue(k.knows(d)); t.assertFalse(q.knows(d))
        k.track = []; t.assertIsNone(k.copy().track); g = dict((a + b).g); s = a + b; know(a).knows(s); know(a + d).knows(s); t.assertEqual(s.g, g)
    def test_guesses(t):
        def tested(view, guess): k = know(*view).recomputing(); k.track = []; k.add(guess); return bool(k.track)
        t.assertTrue(tested([H(a, b), b], a)); t.assertFalse(tested([H(a, b)], a)); t.assertTrue(tested([a], a)); t.assertFalse(tested([b], a))
        t.assertTrue(tested([prf(a, m=2)], a)); t.assertTrue(tested([c + H(a), c], a)); t.assertFalse(tested([c + H(a)], a)); t.assertFalse(tested([], const(1)))
        t.assertTrue(tested([a, prf(a), c + H(prf(a), b), c], b)); k = know(H(a) + b, H(a)); k.add(a); k = k.recomputing(); t.assertEqual(k.rows, k.recomputing().rows)
        def both(h, m): k = Know(); k.add((h, h + sym('later', m))); k = k.recomputing(); k.track = []; k.add(a); return bool(k.track)
        for m in (P, 2): t.assertTrue(both(prf(a, 'then', m=m), m))
        k = know(H(a)); k.track = []; k.add(a); t.assertEqual(k.track, [])      # without recomputing, a shown output has no rule


class Worlds(unittest.TestCase):
    def test_hash(t):
        terms = ['', 0, -1, -2, 1, 2, 'a', None, (), {}, frozenset(), (0,), ('',), (1, 2), (2, 1), {1: 2}, {2: 1}, {1: 2, 2: 1}, {1: 1, 2: 2}, frozenset({1, 2}), frozenset({3}),
                 frozenset({''}), frozenset({0}), {'': 0}, {0: ''}, {-1: 0}, {-2: 0}, {0: -1}, {0: -2}, ({},), (frozenset(),), ((),), a]
        t.assertEqual(len({hz(v) for v in terms}), len(terms)); t.assertTrue(all(0 <= hz(v) < 2**64 for v in terms))
        t.assertEqual(hz({1: 2, 3: 4}), hz({3: 4, 1: 2})); t.assertEqual(hz([1, 2]), hz((1, 2))); t.assertEqual(hz(frozenset([8, 0])), hz(frozenset([0, 8])))
        t.assertEqual(len({hz((i,)) + hz((j,)) & M64 for i in range(40) for j in range(i + 1)}), 820)
        if not search._C: t.assertEqual([hz(1), sum(hz(3**i) for i in range(38)) & M64], [0x5692161d100b05e5, 0x18e9134228df256f])      # the last steps of SplitMix64
        s = {1: ({2: 3}, 4), 5: ((0, {6: 7}),)}; q = clone(s); t.assertEqual(q, s); q[1][0][2] = 0; q[5][0][1][6] = 0; t.assertEqual(s, {1: ({2: 3}, 4), 5: ((0, {6: 7}),)})
    def world(t): w = World(); w.add('p', {'n': 0}, {'v': 0}); w.add('q'); return w
    def test_every_part_counts(t):
        def env(w): w.env['e'] = 1
        steps = [lambda w: w.proc('p').d.update(n=1), lambda w: w.proc('p').v.update(v=1), lambda w: w.proc('q').d.update(n=1), lambda w: w.restart('p'), lambda w: w.add('r'),
                 lambda w: w.snapshot('p'), lambda w: w.snapshot('p', True), lambda w: w.learn(a), lambda w: w.learn(b), lambda w: w.send('m', a), lambda w: w.send('n', a),
                 lambda w: w.send('m', a, hidden=True), lambda w: w.send('m', b, hidden=True), lambda w: w.mark('k'), lambda w: w.mark('k', 2), lambda w: w.count('c'), env]
        w = t.world(); k = w.key(); keys = {k}
        for f in steps: q = w.copy(); f(q); keys.add(q.key()); t.assertEqual(w.key(), k); t.assertEqual(w.copy().key(), k); t.assertFalse(w.can(a))
        t.assertEqual(len(keys), len(steps) + 1)
        for f, g in itertools.combinations(steps[7:11] + steps[12:], 2):
            q, r = w.copy(), w.copy(); f(q); g(q); g(r); f(r); t.assertEqual(q.key(), r.key())
    def test_copy_on_write(t):
        d0 = {'n': {}}; w = World(); p = w.add('p', d0, d0); p.d['n'][1] = p.v['n'][2] = 1; t.assertEqual(d0, {'n': {}}); t.assertIs(w.proc('p'), p)
        q = w.copy(); w.proc('p').d['n'][1] = 2; w.proc('p').v['n'][2] = 2; w.learn(a); w.env['e'] = {}; w.draw('r')
        t.assertEqual((q.procs['p'].d, q.procs['p'].v, q.env, q.draws), ({'n': {1: 1}}, {'n': {2: 1}}, {}, {})); t.assertFalse(q.can(a))
        q = w.copy(); q.env['e'][1] = 1; t.assertEqual(w.env, {'e': {}}); t.assertIs(q.proc('p'), q.proc('p'))
    def test_state(t):
        w = t.world(); w.snapshot('p'); w.proc('p').d['n'] = 1; q = w.copy(); q.snapshot('p', True); w.rollback('p'); t.assertEqual((w.procs['p'].d, w.procs['p'].v), ({'n': 0}, {'v': 0}))
        w.proc('p').d['n'] = 2; w.rollback('p'); t.assertEqual(w.procs['p'].d, {'n': 0})
        q.rollback('p'); t.assertEqual((q.procs['p'].d, q.procs['p'].v), ({'n': 1}, {})); w.restart('p'); t.assertEqual((w.procs['p'].d, w.procs['p'].v), ({'n': 0}, {}))
        q = w.copy(); r = [w.draw('r'), w.draw('r'), w.draw('r'), w.draw('s')]; t.assertEqual(len(set(r)), 4); t.assertEqual(q.draw('r'), r[0]); t.assertEqual((r[0].m, w.draw('r', m=2).m), (P, 2))
    def test_attempt(t):
        def refuse(w, n): w.proc('p').d['n'] = n; w.learn(a); raise Refuse
        def accept(w, n): w.proc('p').d['n'] = n; w.proc('p').v['v'] = n; w.proc('q').d['n'] = n; w.learn(a)
        w = t.world().copy(); p = w.proc('p'); w.key(); k = w.key()
        t.assertIs(w.attempt(refuse, 1), False); t.assertEqual(w.key(), k); t.assertIs(w.proc('p'), p); t.assertFalse(w.can(a))
        w.key(); t.assertIs(w.attempt(accept, 2), True); t.assertEqual((p.d, p.v, w.procs['q'].d), ({'n': 2}, {'v': 2}, {'n': 2})); t.assertIs(w.procs['p'], p); t.assertNotEqual(w.key(), k); k = w.key(); w.proc('p').d['n'] = 3; t.assertNotEqual(w.key(), k); p.d['n'] = 2; w.proc('p')
        t.assertIs(w.proc('p'), p); t.assertTrue(w.can(a)); q = t.world(); accept(q, 2); t.assertEqual(q.key(), w.key())
        old = t.world(); w = old.copy(); p = w.proc('p'); t.assertTrue(w.attempt(lambda w: w.learn(a))); t.assertIs(w.proc('p'), p); w.proc('q').d['n'] = 1; t.assertEqual(old.procs['q'].d, {})
    def test_view(t):
        w = World(); w.send('m', a, 1); w.send('m', b, hidden=True); k = w.key(); w.send('m', a, 1); w.learn(a, 1); t.assertEqual(w.key(), k)
        t.assertEqual((w.seen('m'), w.seen('n')), (((a, 1), (b,)), ())); t.assertTrue(w.can(a) and w.can((a, 1)) and w.can(a, H(a)) and w.can()); t.assertFalse(w.can(b) or w.can(a, b) or w.can((b,)))
        t.assertTrue(w.given(b, a + b, H(b))); t.assertFalse(w.given(b, a, c)); t.assertFalse(w.can(b))
    def test_records(t):
        w = World(); t.assertEqual(w.marks('k'), frozenset()); w.mark('k'); w.mark('k', 2); w.mark('k', 2); t.assertEqual(w.marks('k'), {True, 2})
        w.count('c', 2); w.count('c', 2); t.assertRaisesRegex(Bad, 'c: more than 2', w.count, 'c', 2); w.count('c'); t.assertEqual(w.ghost['c'], 4); t.assertRaises(Bad, w.count, 'z', 0)
        w.never(False, ''); t.assertRaisesRegex(Bad, 'so', w.never, True, 'so')
        w.secret('s', a, (b,)); w.secret('u', c); Model().check(w)
        for v, name in ((a, 's'), (b, 's'), (c, 'u')): q = w.copy(); q.learn(v); t.assertRaisesRegex(Bad, 'determines ' + name, Model().check, q)


class Graph(Model):
    """Moves along the edges (from, to, cost) of a graph.  Node 9 violates a goal, and 8 refuses."""
    depth, budget = 6, 2
    def start(self): w = World(); w.env['at'] = 0; w.ghost['tested'] = frozenset(); return w
    def moves(self, w, budget, rng): return [(c, ('go', v), self.go, v) for u, v, c in self.edges if u == w.env['at']]
    def go(self, w, v):
        if v == 8: raise Refuse
        w.env['at'] = v; w.ghost['tested'] = frozenset(range(v % 3))
    def check(self, w): w.never(w.env['at'] == self.__dict__.get('bad', 9), 'bad')
    def done(self, w): return w.env['at'] == 3
    def features(self, w): return w.env['at']
class Resting(Graph):
    def at_rest(self, w): w.never(w.env['at'] == 4, 'stuck')


class Search(unittest.TestCase):
    def test_pick(t):
        slots = [[(0, 'a'), (1, 'b')], [(0, 'c'), (2, 'd')]]
        t.assertEqual([list(pick(slots, n)) for n in (0, 1, 2)], [[(0, ('a', 'c'))], [(0, ('a', 'c')), (1, ('b', 'c'))], [(0, ('a', 'c')), (2, ('a', 'd')), (1, ('b', 'c'))]])
        t.assertEqual(len(list(pick(slots, 3))), 4); t.assertEqual(list(pick([], 0)), [(0, ())]); t.assertEqual(list(pick(slots + [[]], 3)) + list(pick(slots + [[]], 3, random.Random(1))), [])
        r = list(pick(slots, 3, random.Random(1), 99)); t.assertEqual((len(r), r[0], set(r)), (100, (0, ('a', 'c')), set(pick(slots, 3))))
        t.assertEqual(list(subsets('abc', 2)), [tuple('ab'), tuple('ac'), tuple('bc'), tuple('abc')]); t.assertEqual(len(list(subsets('abc', 1, 2))), 6)
    def test_switches(t):
        m = Model(['s'], n=3); t.assertEqual((m.on('s'), m.on('u'), m.used, m.n, m.cost), (True, False, {'s', 'u'}, 3, 4))
    def test_cost(t):
        edges = [(0, 1, 2), (0, 2, 0), (2, 1, 1), (1, 3, 1), (3, 9, 1), (0, 8, 0), (0, 0, 0)]      # node 1 is first reached by its dearer edge
        r = [explore(Graph(edges=edges), n) for n in range(4)]
        t.assertEqual([(q['states'], q['done'], q['tested'], q['bad']) for q in r[:3]], [(2, False, 2, None), (3, False, 2, None), (4, True, 2, None)])
        t.assertEqual((r[3]['bad'], [m[1][1] for m in r[3]['trace']]), ('bad', [2, 1, 3, 9]))
        r = explore(Graph(edges=edges, bad=0), 1); t.assertEqual((r['bad'], r['trace'], r['states'], r['done'], r['tested']), ('bad', [], 1, False, 0))
        t.assertRaises(ModelError, explore, Graph(edges=edges), 2, 3); explore(Graph(edges=edges), 2, 4)
    def test_rest(t):
        verdict = lambda edges, n=1: (lambda r: (r['bad'], r['trace'] and [m[1][1] for m in r['trace']]))(explore(Resting(edges=edges), n))
        t.assertEqual(verdict([(0, 1, 0), (1, 4, 1), (4, 8, 0), (4, 4, 0)]), ('stuck', [1, 4])); t.assertEqual(verdict([(0, 4, 0), (4, 5, 1)]), ('stuck', [4]))
        t.assertEqual(verdict([(0, 4, 0), (4, 5, 0)]), (None, None)); t.assertEqual(verdict([(0, 4, 0), (4, 0, 0), (0, 5, 0)]), (None, None))
        t.assertEqual(verdict([(0, 1, 1), (1, 2, 0), (2, 1, 0), (2, 3, 1)], 2), ('free moves never come to rest', [1]))
        t.assertEqual(verdict([(0, 1, 0), (1, 2, 0), (2, 5, 0), (5, 1, 0), (5, 3, 0)]), (None, None))
        t.assertIsNone(explore(Graph(edges=[(0, 1, 0), (1, 0, 0)]), 0)['bad'])
        class AtOnce(Graph):
            def at_rest(self, w): raise Bad('stuck')
        t.assertEqual(explore(AtOnce(edges=[]), 0)['bad'], 'stuck')
    def test_walks(t):
        line = [(0, 1, 1), (1, 2, 1), (2, 9, 1)]
        t.assertIsNone(fuzz(Graph(edges=line), 50)['bad']); r = fuzz(Graph(edges=line, budget=3), 50); t.assertEqual((r['bad'], [m[1][1] for m in r['trace']]), ('bad', [1, 2, 9]))
        t.assertIsNone(fuzz(Graph(edges=line, budget=3, depth=2), 50)['bad']); t.assertEqual(fuzz(Graph(edges=line, budget=3, depth=3), 50)['bad'], 'bad')
        r = fuzz(Resting(edges=[(0, 4, 0), (4, 8, 0), (4, 4, 0)]), 5); t.assertEqual((r['bad'], [m[1][1] for m in r['trace']]), ('stuck', [4]))
        t.assertEqual(fuzz(Graph(edges=[(0, 1, 0)], depth=1), 1), dict(steps=1, bad=None, trace=None))
        many = [(0, 4, 0)] + [(4, 8, 0)] * 40      # the one move that is served hides among refusals
        class Moving(Graph):
            def at_rest(self, w): raise Bad('stuck')
        t.assertIsNone(fuzz(Moving(edges=many + [(4, 4, 0), (4, 5, 0), (5, 4, 0)] + [(5, 8, 0)] * 40), 20)['bad'])
        t.assertEqual(fuzz(Resting(edges=many + [(4, 5, 1)], budget=0), 1)['bad'], 'stuck')
        tree = [(u, v, v % 2) for u in [0, *range(10, 999)] for v in (2 * u + 10, 2 * u + 11, 8, 8)]
        t.assertEqual([fuzz(Graph(edges=tree, depth=7, budget=3), 900, keep=k)['steps'] for k in (4000, 9, 8)], [2212, 2050, 2031])
        t.assertEqual((explore.__defaults__, fuzz.__defaults__), ((10**7,), (0.25, 4000)))
    def test_replay(t):
        class Talk(Graph):
            def go(self, w, v): w.send('m', v); super().go(w, v)
        m = Talk(edges=[(0, 1, 0), (1, 9, 1)]); out = io.StringIO()
        with contextlib.redirect_stdout(out): replay(m, explore(m, 1)['trace'])
        t.assertEqual(out.getvalue(), "  0 ('go', 1)\n   sends m (1,)\n  1 ('go', 9)\n   sends m (9,)\n  VIOLATION: bad\n")
        for m, trace in ((Graph(edges=[], bad=0), []), (Resting(edges=[]), [(0, ('go', 4), Resting().go, 4), (0, ('go', 8), Resting().go, 8)])):
            with contextlib.redirect_stdout(out := io.StringIO()): replay(m, trace)
            t.assertIn('VIOLATION', out.getvalue())


class Stored(unittest.TestCase):
    def test_small_verdicts(t):
        """The lines of verdicts.txt that take seconds: sets of up to 100 states, one larger set, and attacks of cost up to 1."""
        import field, tickets, verdicts
        blocks = dict(b.split('\n', 1) for b in pathlib.Path(__file__).with_name('verdicts.txt').read_text().split('# ')[1:]); n = 0
        for title, cls, sizes, _ in tickets.SUITES + field.SUITES:
            for line in blocks[title].splitlines():
                name = line.split()[0]
                if re.search(r'cost \d, \d\d? states|mode=all', line): t.assertEqual(verdicts.protocol(cls, int(name), sizes[int(name) - 1]), line); n += 1
                elif re.search(r'cost [01], set', line): t.assertEqual(verdicts.change(cls, sizes, name), line); n += 1
        t.assertGreater(n, 80)


if __name__ == '__main__': unittest.main()
