#!/usr/bin/env python3
"""Tests of the servers and clients in ppss.py and oneround.py: lengths, refusals and one stored run each.  Standard library only."""
import hashlib, itertools, pathlib, random, types, unittest

def load(name):
    """The definitions of a program, without its experiments, and with fixed coins."""
    m = types.ModuleType(name); exec(pathlib.Path(__file__).with_name(name + '.py').read_text().split("\nprint('1.")[0], m.__dict__)
    m.os = types.SimpleNamespace(urandom=random.Random(0).randbytes); return m
def digest(*x): return hashlib.sha256(repr(x).encode()).hexdigest()[:16]


class TwoRounds(unittest.TestCase):
    def setUp(t): t.p = load('ppss'); t.S = (0, 2); t.srv, t.K = t.p.setup('id', 'pw', 3, 2, 3, 2)
    def test_run(t):
        s = t.srv[0]; j, u, c, C, old = s.round1(b'a', 'id', t.S); r = s.round2(b'a', j, b'd'); log = []
        t.assertEqual([len(x) for x in (s.seed, u, c, C, r, t.K, t.p.H1((), [], ''))], [16] * 7); t.assertEqual((j, old), (1, frozenset()))
        t.assertEqual([sorted(x.c) for x in t.srv], [[('id', S, j) for S in itertools.combinations(range(3), 2) if k in S for j in (1, 2, 3)] for k in range(3)])
        t.assertEqual(t.p.recover('id', ['pw'], t.srv, t.S, log), t.K); t.assertEqual(digest(u, r, [x.c for x in t.srv], C, t.K, log), '105cf9a9af252171')
    def test_server(t):
        s = t.srv[0]
        for bad in (('other', t.S), ('id', (1, 2)), ('id', (2, 0))): t.assertIsNone(s.round1(b'a', *bad))
        t.assertIsNone(s.index(b'a', 1)); t.assertIsNone(s.round2(b'a', 1, b'd'))
        t.assertEqual(s.round1(b'a', 'id', t.S)[0], 1); t.assertEqual(s.index(b'a', 3)[::4], (3, {1})); t.assertEqual(s.round1(b'b', 'id', t.S)[::4], (2, {1, 3}))
        for j in range(5): t.assertIsNone(s.index(b'b', j))
        t.assertIsNone(s.round1(b'c', 'id', t.S)); t.assertEqual(s.round1(b'c', 'id', (0, 1))[::4], (1, set()))
        t.assertIsNone(s.round2(b'b', 1, b'd')); t.assertIsNone(s.round2(b'a', 2, b'd')); t.assertEqual(s.count, 0)
        t.assertEqual([s.round2(b'a', j, b'd') is None for j in (1, 3, 1)], [False, False, True]); t.assertEqual(s.count, 2)
    def marked(t, *marks):
        t.setUp(); log = []
        for k, m in zip(t.S, marks): t.srv[k].marks['id', t.S] = set(m)
        return t.p.recover('id', ['pw'], t.srv, t.S, log) == t.K and (log[0][0], log[0][1][2])
    def test_index(t):
        t.assertEqual([t.marked(*m) for m in ([[], []], [[1], [1]], [[1], []], [[], [1]], [[1, 2], []], [[1], [2]], [[1, 2], [3]], [[1, 2, 3], []], [[2], [1, 3]])],
                      [(2, 1), (2, 2), (3, 2), (3, 2), (3, 3), (3, 3), False, False, False])
    def test_one_server(t): srv, K = t.p.setup('id', 'pw', 2, 1, 1, 1); t.assertEqual(t.p.recover('id', ['pw'], srv, (0,)), K)
    def test_false_marks(t):      # server 2 proposes index 3 and hides that it skips 1 and 2
        t.srv[0].marks['id', t.S] = {3}; s = t.srv[2]; s.round1 = lambda ses, i, S: s.give(ses, i, S, 3); log = []
        t.assertEqual(t.p.recover('id', ['pw'], t.srv, t.S, log), t.K); t.assertEqual(log[0][:2], (3, ('id', t.S, 2)))
    def test_client(t):
        for field, value in (('C', bytes(16)), ('c', {('id', t.S, 1): bytes(16)}), ('count', 2), ('seed', b'')):
            for k in t.S:
                t.setUp(); setattr(t.srv[k], field, value); log = []
                t.assertIsNone(t.p.recover('id', ['pw'], t.srv, t.S, log)); t.assertEqual(len(log), field in ('count', 'seed'))
        t.setUp(); log = []; t.assertEqual(t.p.recover('id', ['x', 'x', 'pw'], t.srv, t.S, log), t.K); t.assertEqual(len(log), 2)
        t.setUp(); t.srv[2].index = lambda *a: None; t.srv[0].round1(b'a', 'id', t.S); t.assertIsNone(t.p.recover('id', ['pw'], t.srv, t.S))


class OneRound(unittest.TestCase):
    def setUp(t):
        t.p = load('oneround'); t.par = (4, 3, 1, 2, 32); t.S = (1, 2, 4); t.K, t.sv = t.p.setup(t.par, 5)
        t.x = t.p.share(5, 1, t.S); t.gam, t.w = t.p.request(t.par, t.S, t.x)
    def test_run(t):
        r = [t.sv[k].serve(t.S, t.gam, t.x[k], t.w[k]) for k in t.S]
        t.assertEqual((len(t.K), len(r[0][1]), [len(g) for g in t.gam]), (16, 16, [32] * 3)); t.assertEqual(t.p.recover(t.par, t.sv, t.S, 5), t.K)
        t.assertEqual(digest(t.K, [s.st for s in t.sv.values()], t.gam, t.w, r), '0f428bff717b32ea')
    def test_server(t):
        def ask(k, S, x=0, more=0): return t.sv[k].serve(S, tuple(t.p.com(i, x, 1, 32) for i in S) + (b'',) * more, x, 1)
        for S in ((1, 2), (1, 2, 3, 4), (2, 1, 4), (1, 4, 2), (1, 1, 2), (0, 1, 2), (1, 2, 5), (2, 3, 4)): t.assertIsNone(ask(1, S), S)
        t.assertIsNone(ask(1, t.S, more=1)); t.assertIsNone(ask(1, (1, 2), more=1))
        t.assertIsNone(t.sv[1].serve((1, 2, 3, 4), t.gam, t.x[1], t.w[1])); t.assertIsNone(t.sv[1].serve(t.S, t.gam[:2], t.x[1], t.w[1]))
        for x in (-1, t.p.Q): t.assertIsNone(ask(1, t.S, x))
        for x, w in ((t.x[1] + 1, t.w[1]), (t.x[1], t.w[1] + 1), (t.x[2], t.w[2])): t.assertIsNone(t.sv[1].serve(t.S, t.gam, x, w))
        for g in (bytes(32), b'\xff' * 32): t.assertIsNone(t.sv[1].serve(t.S, (g,) + t.gam[1:], t.x[1], t.w[1]))
        t.assertEqual(t.sv[1].cnt, 0); t.assertEqual([ask(1, t.S, x) is None for x in (0, t.p.Q - 1, 0)], [False, False, True]); t.assertEqual(t.sv[1].cnt, 2)
    def test_one_server(t): par = (2, 1, 0, 1, 32); K, sv = t.p.setup(par, 5); t.assertEqual(t.p.recover(par, sv, (1,), 5), K)
    def test_client(t):
        for k in t.S:
            for C in (bytes(16), b'\xff' * 16): t.setUp(); s = t.sv[k]; s.st = s.st[:2] + (C,) + s.st[3:]; t.assertIsNone(t.p.recover(t.par, t.sv, t.S, 5))
            t.setUp(); t.sv[k].cnt = 2; t.assertIsNone(t.p.recover(t.par, t.sv, t.S, 5))


if __name__ == '__main__': unittest.main()
