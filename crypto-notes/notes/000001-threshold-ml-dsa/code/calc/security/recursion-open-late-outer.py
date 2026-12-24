#!/usr/bin/env python3
"""Stored collisions forge the outer proof of an aggregate if its calls hold no name (security/precomputation.md).

Command: python3 recursion-open-late-outer.py        (about four minutes on four cores; it needs a C compiler named cc)
The verifier is _recursion_outer.py. Part 1 runs it on the stored cases of code/aggregate/vectors. It also writes an
opening on a small system, with the verdicts on it and on changed copies. They must equal _recursion_opening.txt, on which
tests/opening.rs of aggregate/reference runs that verifier's opening (the argument write stores the file). Parts 2 and 3 drop
one rule, the key st in the tree and round calls, and cut each tree digest to 18 bits, so that claws can be found.
The cut is the one ideal part, and at this size the search for a claw keeps a table of all digests. SHA-512, fields,
tables, depths, counts of queries and nonces are those of the specifications. Claws and the tops of trees are made
before any statement. The forger holds no witness and no signature.
Part 2 plays OuterVerify of system 171 (specs/unregistered-keys.md) on random statements, and part 3 plays Verify of
two-layer Moraine on a stored list of keys. Controls: the same move with st kept, and with fewer claws. Part 2 also
plays two changes of the system: twice the queries, and opened rows that are hashed before their coins.
A call is one trial of a nonce, or one row or node of a tree. No property of SHA-512 is used."""
import copy
import json
import random
import sys
from collections import Counter
from math import log2
from multiprocessing.pool import Pool, ThreadPool

from _recursion_outer import *
from _recursion_fields import Span
from _recursion_sites import plan, sites

BITS, CUT, CLAWS, RUNS = 18, 14, 2064, 12  # sites lie above depth CUT, and seeds at it or below
U32 = ctypes.c_uint32


class Forest:
    """One tree with its sites. A class lists the choices at the sites above a node, and stands in the first word of a row.
    Under each site a seed stands for one digest, seven calls below the end of the free path. No row opens under it."""

    def __init__(self, st, tree, depth, words, S, seeds=None, word=None):
        self.H, self.tree, self.depth, self.words, self.word = Trees(st, BITS), tree, depth, words, word
        self.site, self.search, self.seeds = {(d, i): d + e + 7 for d, i, _, e in S}, seeds is None, {} if seeds is None else seeds
        assert all(d < CUT <= end for (d, _), end in self.site.items())
        start = array([0] * 8)
        C.absorb(array(unpack(self.H.block)), 1, start)
        self.c, self.memo, self.built, self.trials, self.tried = array(list(start) + [(1 << BITS) - 1, tree, words]), {}, 0, 0, 0

    def row(self, cls):
        return [self.word or sum(b << a for a, b in enumerate(cls))] + [0] * (self.words - 1)

    def path(self, d, i):
        return [(u, i >> d - u) for u in range(min(d, CUT)) if (u, i >> d - u) in self.site]

    def met(self, xs):
        """The count of sites that these queries meet, or -1 if one of them falls under a seed."""
        paths = [self.path(self.depth, x) for x in xs]
        shut = any((x >> self.depth - self.site[u, j]) + 1 == j + 1 << self.site[u, j] - u for x, p in zip(xs, paths) for u, j in p[-1:])
        return -1 if shut else len({u for p in paths for u in p})

    def low(self, i, cls, seeded=True):
        """All digests under node i at depth CUT."""
        h, at, seed = self.depth - CUT, 0, 0
        for u, j in self.path(CUT, i)[-1:]:
            if seeded and i + 1 == j + 1 << CUT - u:
                at, seed = self.depth - self.site[u, j], self.seeds[u, j, cls[:-1]][cls[-1]]
        out = (U32 * (2 << h))()
        C.subtree(self.c, ctypes.c_uint64(i), h, ctypes.c_uint64(self.row(cls)[0]), at, U32(seed), out)
        self.built += (2 << h) - 1
        return out

    def beside(self, d, i, cls):
        """The digests left of the path from a site to its seed, from the bottom."""
        low = self.low((i + 1 << CUT - d) - 1, cls, False)
        return [low[(2 << u) - 2] for u in range(self.site[d, i] - CUT, 0, -1)] + [self.digest(u, (i + 1 << u - d) - 2, cls)[0] for u in range(CUT, d, -1)]

    def digest(self, d, i, cls):
        if d > CUT:
            top = i >> d - CUT
            if self.memo.get('low', (None,))[0] != (top, cls):
                self.memo['low'] = (top, cls), self.low(top, cls)
            return self.memo['low'][1][(1 << d - CUT) + i - (top << d - CUT)], 0, 0, 0
        if (d, i, cls) not in self.memo:
            below = cls + (0,) * ((d, i) in self.site)
            if d == CUT:
                v = self.low(i, cls)[1], 0, 0, 0
            else:
                if below != cls and self.search:
                    left, seeds, steps = self.beside(d, i, cls + (0,)) + self.beside(d, i, cls + (1,)), array([0, 0]), self.site[d, i] - d
                    trials = C.claw(self.c, ctypes.c_uint64((i + 1 << steps) - 1), self.depth - d - steps, steps, (U32 * len(left))(*left), seeds)
                    self.seeds[d, i, cls], self.trials, self.tried = tuple(seeds), self.trials + trials, self.tried + trials * steps
                v = self.H(i, self.depth - d, self.tree, self.digest(d + 1, 2 * i, below) + self.digest(d + 1, 2 * i + 1, below))
                self.built += 1
            self.memo[d, i, cls] = v
        return self.memo[d, i, cls]


def forests(s, st=bytes(64), stored=None):
    """The trees of a system. The sites are those of recursion-routes.py, and the last tree commits to a constant table."""
    n, shape = s.mu, []
    for i, (k, rate, _, count) in enumerate(s.levels):
        n -= k
        shape.append((15 + i if i else 1, n + rate, 2 << k if i else (1 << s.mu) - s.cut >> n, count))
    S = next(S for step in range(70) for S in [[sites(plan(count, depth, 2 ** (-step / 3) / 7, 7)) for _, depth, _, count in shape[:-1]]]
             if sum(2 ** a for x in S for _, _, a, _ in x) == CLAWS)
    out = {tree: Forest(st, tree, depth, words, x, stored and stored[tree].seeds) for (tree, depth, words, _), x in zip(shape, S)}
    out[shape[-1][0]] = Forest(st, *shape[-1][:3], [], word=1)
    with ThreadPool(3) as pool:
        pool.map(lambda F: F.digest(0, 0, ()), out.values())
    return out


price = lambda gv: 2 ** (gv % 64) * 256 / THR[gv // 64]


def thresholds(s, fs):
    """The counts of sites at which the forger keeps a draw of queries, and the mean calls that it expects for these two
    nonces and the search over the last message, of 2^15 calls a trial."""
    rnd = random.Random(2)
    c0, c1 = (Counter(F.met([rnd.getrandbits(F.depth) for _ in range(l[3])]) for _ in range(4000)) for F, l in zip((fs[1], fs[16]), s.levels))

    def best(counts, cost, value):
        keep = lambda th: sum(v for k, v in counts.items() if k >= th)
        return min(((cost * 4000 + sum(v * value(k) for k, v in counts.items() if k >= th)) / keep(th), th) for th in counts if th >= 0)
    second = {a: best(c1, price(s.levels[1][2]), lambda k: 2.0 ** max(15, 143 - a - k)) for a in c0}
    mean, first = best(c0, price(s.levels[0][2]), lambda a: second[a][0])
    return first, {a: th for a, (_, th) in second.items()}, mean, c0[-1] / 40, c1[-1] / 40


class Forger(Rounds):
    """Writes a proof while the verifier reads it: random words, solved tests, ground nonces, and rows chosen last."""

    def __init__(self, s, st, fs, keep, rnd, trials, nested, bits):
        super().__init__(s, st, [])
        self.f, self.keep, self.rnd, self.trials, self.nested, self.bits = fs, keep, rnd, trials, nested, bits
        self.plan, self.found, self.log, self.met, self.calls = [], [], [], [], 0

    def give(self, n, what):
        kind, F = what[0], self.f.get(what[1]) if len(what) > 1 else None
        cls = lambda d, i: tuple(self.bits.get((F.tree,) + x, 0) for x in F.path(d, i))
        if kind == 'row':
            return F.row(cls(F.depth, what[2]))
        return list(F.digest(F.depth - what[2], what[3], cls(F.depth - what[2], what[3])))

    def hint(self, n, what=None):
        kind, w = what and what[0], [self.rnd.getrandbits(64) for _ in range(n)]
        if kind in ('row', 'sibling'):
            self.plan.append(what)
            return self.give(n, what)
        if kind == 'root':
            w = list(self.f[what[1]].digest(0, 0, ()))
        elif kind == 'bits':  # the linear check is linear in these values, so one of them solves it
            left, v = what[1], [0] + [w[j] | w[64 + j] << 64 for j in range(1, 64)]
            w[0], w[64] = limbs(mul(what[2] ^ left(v), inv2(left([1] + [0] * 63))), 2)
        elif kind == 'products':
            w[8:] = limbs(mul4(join(w[:4]), join(w[4:8])) ^ emb(mul(what[2], inv2(what[1]))), 4)
        elif kind == 'table':
            w = [what[1] & M64] + [0] * (n // 2 - 1) + [what[1] >> 64] + [0] * (n // 2 - 1)
        elif kind in ('overflow', 'rest'):
            w = [0] * n
        elif kind == 'last':
            w = self.last(*what[1:])
        self.plan.append(w)
        return w

    def grind(self, msg, gv, start=0):
        b = self.call(msg + [0]) + struct.pack('<I', 1)
        at = (len(b) - 12) // 8 % 16
        b += b'\x80'.ljust(-(len(b) + 16) % 128, b'\0') + (8 * len(b)).to_bytes(16, 'big')
        v = C.grind(array(unpack(b)), len(b) // 128, at, gv % 64, ctypes.c_uint64(THR[gv // 64]), ctypes.c_uint64(start), ctypes.c_uint64(1 << width(gv)))
        self.calls += v + 1 - start
        return v

    def after(self, words):
        t = copy.copy(self)
        t.msg = self.msg + words
        t.draw()
        return t

    def take(self, gv, what):
        v, best = self.grind(self.msg, gv), (-1, 0)
        if what and self.f[what[0]].site:  # queries on a tree with sites: draw again until they meet enough sites and no seed
            need = self.keep[1].get(self.met[0], 0) if self.met else self.keep[0]
            while v < 1 << width(gv):
                t = self.after([v])
                best = max(best, (self.f[what[0]].met(queries([t.draw() for _ in range(-(-what[1] // 2))], *what[1:])), v))
                if best[0] >= need:
                    break
                v = self.grind(self.msg, gv, v + 1)
            self.met.append(best[0])
            v = best[1]
        self.found.append((v, gv))
        return v

    def opened(self, *level):
        self.log.append(level)

    def last(self, claim, drawn, ends):
        """The last message, such that the claim which it needs lies in the span of the sites that the queries met."""
        self.span, names = Span(), []
        for tree, xs, coins, first, upto in self.log:
            weight, vector = reduce(mul, drawn[upto:], first), {}
            for x, g in zip(xs, coins):
                for a, u in enumerate(self.f[tree].path(self.f[tree].depth, x)[:self.nested]):
                    vector[u] = vector.get(u, 0) ^ mul(g, 1 << a)
            for u, v in vector.items():
                self.span.add(mul(weight, v), 1 << len(names))
                names.append((tree,) + u)
        (w0, g0), (w1, g1) = ends([0] + drawn[::-1]), ends([1] + drawn[::-1])
        for self.used in range(1, self.trials + 1):
            words = [self.rnd.getrandbits(64) for _ in range(4)]
            spent = self.calls
            r = self.after(words + [self.grind(self.msg + words, 15)]).chal()
            c0, c2 = join(words[:2]), join(words[2:])
            gap = mul(w0 ^ mul(r, w0 ^ w1), g0 ^ mul(r, g0 ^ g1)) ^ c0 ^ mul(r, claim ^ c2 ^ mul(r, c2))
            tag = self.span.solve(mul(gap, inv2(r)))
            if tag is not None:
                self.chosen = {u: 1 for j, u in enumerate(names) if tag >> j & 1}
                break
        else:
            self.chosen = {}
        self.calls = spent  # the verifier's next step grinds this nonce again
        return words

    def done(self):
        pass

    def write(self):
        self.bits, block, at = self.bits | self.chosen, 0, 0
        for v, gv in self.found:
            block, at = block | v << at, at + width(gv)
        return limbs(block, -(-at // 64)) + [x for w in self.plan for x in (self.give(0, w) if isinstance(w, tuple) else w)]


def forge(s, ident, stmt, fs, keep, rnd, named=False, again=False, trials=1 << 15, nested=8):
    before = 0 if named or again else sum(T.built for T in fs.values())
    if named or again:  # the trees are made again from the stored seeds, under the key that the verifier takes
        fs = forests(s, outer_key(s, ident, stmt) if named else bytes(64), fs)

    def run(*how):
        F = []
        try:
            outer_verify(s, ident, stmt, None, named, BITS, lambda s, st, _: F.append(Forger(s, st, fs, keep, rnd, *how)) or F[0])
        except Refused as e:
            assert str(e) == 'OpeningFinal'  # the rows are not yet chosen
        return F[0]
    state = rnd.getstate()
    F = run(trials, nested, {})
    if s.absorbed:  # the chosen rows change the transcript, so the forger sends them in a second pass and grinds again
        assert F.chosen
        rnd.setstate(state)
        calls, F = F.calls, run(64, 0, F.chosen)
        F.calls += calls
    proof = F.write()
    F.built = sum(T.built for T in fs.values()) - before
    return proof, F


def verdict(f, *args, **switches):
    try:
        return 'accept', f(*args, **switches)
    except Refused as e:
        return str(e), None


def stored_cases():
    folder, got = CRATES / 'vectors/data/two-layer', Counter()
    read = lambda kind, name: (folder / f'{kind}-{name}.dat').read_bytes()
    for c in json.loads((folder / 'cases.json').read_text())['cases']:
        if c['header'] in ('256', '253', '253-weights', '253-salt') and c['id'] == c['header'] and not c['header_changes'] and c['need'][0] == 'at_least':
            data = bytearray(read('aggregate', c['aggregate']))
            for kind, at, *mask in c['aggregate_changes']:
                if kind == 'xor':
                    data[at] ^= mask[0]
                else:
                    data = data[:at].ljust(at, b'\0')
            ctx, body = map(bytes.fromhex, c['message'][1:])
            v, signers = verdict(verify, read('header', c['header']), bytes([0, len(ctx)]) + ctx + body, bytes(data), c['need'][1])
            assert v == c.get('failure', c['verdict']) and (signers is None or sum(signers) == c['sum']), c['case']
            got[v] += 1
    assert all(got[v] for v in ('accept', 'Grinding', 'Lincheck', 'Rows', 'Merkle', 'OpeningFinal', 'Accumulator'))
    print('1. Stored cases on lists of up to 256 keys: each gives its listed verdict, among them accept, Grinding, Lincheck, Rows, Merkle, OpeningFinal and Accumulator')


SMALL = SYSTEMS[171]._replace(byte=24, mu=8, cut=64, levels=((2, 1, 5, 3), (2, 2, 69, 4), (2, 3, 5, 3)))
KEY, BLOCK = bytes(range(64)), 4


class Small(Rounds):
    """Reads an opening on the small system, after three words."""

    def __init__(self, proof):
        super().__init__(SMALL, KEY, [])
        self.msg, self.nonces, self.proof = [1, 2, 3], join(proof[:BLOCK]), proof[BLOCK:]

    def read(self, n, what=None, size=2):
        v = super().read(n, what, size)
        self.end = what, v
        return v

    def run(self, root, claim):
        weight = lambda p: reduce(mul, (1 ^ z ^ (i + 2) for i, z in enumerate(p)))
        got = verdict(opening, self, SMALL, Trees(KEY, 256), claim, weight, root, *samples(self))[0]
        return {'OpeningFinal': 'opening final'}.get(got, got.lower())

    def gap(self):
        (_, claim, drawn, ends), (c0, c2) = self.end
        return mul(*ends(drawn[::-1])) ^ c0 ^ mul(drawn[-1], claim ^ c2 ^ mul(drawn[-1], c2))


def solve(rows):
    """Gauss and Jordan over GF(2^128), on rows that end in their right sides."""
    for c in range(len(rows)):
        j = next(j for j in range(c, len(rows)) if rows[j][c])
        rows[c], rows[j] = rows[j], rows[c]
        rows[c] = [mul(s, v) for s in [inv2(rows[c][c])] for v in rows[c]]
        rows = [r if j == c else [v ^ mul(r[c], u) for v, u in zip(r, rows[c])] for j, r in enumerate(rows)]
    return [r[-1] for r in rows]


class Writer(Small):
    """Writes random messages and true trees. The rows of the last tree are codewords, so that its table exists."""
    grind = Forger.grind

    def __init__(self):
        super().__init__([])
        self.rnd, self.calls, self.block, self.used, self.trees, H = random.Random(1), 0, 0, 0, {}, Trees(KEY, 256)
        for tree, n, depth, words in ((1, 6, 7, 3), (16, 4, 6, 8), (17, 2, 5, 8)):
            columns = [[self.rnd.getrandbits(128) for _ in range(1 << n)] for _ in range(4)]
            coded = lambda x: [w for c in columns for w in limbs(enc(c, subspace(cm(x), n)), 2)]
            rows = [coded(x) if tree == 17 else [self.rnd.getrandbits(64) for _ in range(words)] for x in range(1 << depth)]
            layers = [[H(x, 0, tree, r) for x, r in enumerate(rows)]]
            for h in range(1, depth + 1):
                layers.append([H(j, h, tree, a + b) for j, (a, b) in enumerate(zip(layers[-1][::2], layers[-1][1::2]))])
            self.trees[tree] = rows, layers

    def table(self, folds):
        unit = lambda j, m: [int(i == j) for i in range(m)]
        at = lambda f: [enc(unit(j, 4), f) for j in range(4)] + [over(unit(j, 2), f) for j in range(2)]
        value = lambda x, row: fold(folds, cm(x), [join(row[j:j + 2]) for j in range(0, 8, 2)])
        u = solve([at(subspace(cm(x), 2)) + [value(x, self.trees[17][0][x])] for x in range(6)])
        self.above = [w for v in u[4:] for w in limbs(v, 2)]
        return [v & M64 for v in u[:4]] + [v >> 64 for v in u[:4]]

    def hint(self, n, what=None):
        kind = what and what[0]
        if kind in ('row', 'rest'):
            w = self.trees[what[1]][0][what[2]][-n:]
        elif kind == 'sibling':
            w = list(self.trees[what[1]][1][what[2]][what[3]])
        elif kind == 'root':
            w = list(self.trees[what[1]][1][-1][0])
        elif kind == 'table':
            w = self.table(what[2])
        else:
            w = self.above if kind == 'overflow' else [self.rnd.getrandbits(64) for _ in range(n)]
        self.proof += w
        return w

    def take(self, gv, what):
        v = self.grind(self.msg, gv)
        self.block, self.used = self.block | v << self.used, self.used + width(gv)
        return v


def small_opening():
    """The lines of the file. The last test is affine in the claim, which no hash reads, so one claim passes."""
    W = Writer()
    root = W.trees[1][1][-1][0]
    W.run(root, 0)
    assert -(-W.used // 64) == BLOCK
    proof = limbs(W.block, BLOCK) + W.proof
    one = Small(proof)
    one.run(root, 1)
    claim = mul(W.gap(), inv2(W.gap() ^ one.gap()))
    hexes = lambda ws: ' '.join('%x' % w for w in ws)
    return (['# Written by recursion-open-late-outer.py. Words are in hexadecimal. A line "turn i" gives the verdict once bit 0 of word i has turned.',
             'block = %x' % BLOCK, 'root = ' + hexes(root), 'claim = ' + hexes(limbs(claim, 2)), 'proof = ' + hexes(proof),
             'as written = ' + Small(proof).run(root, claim), 'another claim = ' + Small(proof).run(root, claim ^ 1)]
            + ['turn %d = %s' % (i, Small(proof[:i] + [proof[i] ^ 1] + proof[i + 1:]).run(root, claim)) for i in range(0, len(proof), 3)])


def any_statement(rnd, fs, keep, named=False, s=SYSTEMS[171], **how):
    ident, stmt = rnd.randbytes(64), [1] + [rnd.getrandbits(64) for _ in range(323)]
    proof, F = forge(s, ident, stmt, fs, keep, rnd, named, **how)
    return verdict(outer_verify, s, ident, stmt, proof, named, BITS)[0], F


def unsigned(rnd, fs, keep, named=False, **how):
    header = (CRATES / 'vectors/data/two-layer/header-253.dat').read_bytes()
    s, message, maps = SYSTEMS[22], b'\0\0' + rnd.randbytes(32), [(1 << 64) - 1 << 63 * c for c in range(4)]
    A = [0] * (s.MU + s.MR + 5) + [1]
    for i in free(s):
        A[i] = rnd.getrandbits(256)
    A = tuple(A)
    v = tab(s, A) ^ message_table(s, A, message, [64] * 4)
    proof, F = forge(s, identifier(header), statement(s, header, message, maps, A, v), fs, keep, rnd, named, **how)
    words = [x for e in [A[i] for i in free(s)] + [v] for x in limbs(e, 4)] + proof
    data = bytes([s.byte]) + b''.join(b'\0' + m.to_bytes(32, 'little') for m in maps) + pack(words)
    return verdict(verify, header, message, data, 505, named=named, bits=BITS)[0], F


def part(byte):
    s, rnd, out = SYSTEMS[byte], random.Random(byte), []
    fs, play = forests(s), unsigned if byte == 22 else any_statement
    keep, total = thresholds(s, fs), lambda f: sum(f(F) for F in fs.values())

    def show(label, want, runs):
        out.append('   %s: %s; sites met %s, rank %s, last trials %s; mean calls 2^%.2f for nonces, 2^%.1f for trees' % (
            label, dict(Counter(v for v, _ in runs)), sorted(sum(F.met) for _, F in runs), sorted(F.span.rank() for _, F in runs),
            sorted(F.used for _, F in runs), log2(sum(F.calls for _, F in runs) / len(runs)), log2(sum(F.built for _, F in runs) / len(runs))))
        assert all(v == want for v, _ in runs), out
        return [F for _, F in runs]
    claws = [total(lambda F: sum(len(c) < a for _, _, c in F.seeds)) for a in (8, 2)]
    out.append('   depths %s, queries %s; %d claws in 2^%.1f trials of %.1f calls; trees in 2^%.1f calls, with 2^%.1f digests kept' % (
        [F.depth for F in fs.values()], [l[3] for l in s.levels], claws[0], log2(total(lambda F: F.trials)),
        total(lambda F: F.tried) / total(lambda F: F.trials), log2(total(lambda F: F.built)), log2(total(lambda F: len(F.memo)))))
    main = show('no name', 'accept', [play(rnd, fs, keep) for _ in range(RUNS)])
    once = sum(price(gv) for _, gv in main[0].found)
    out.append('   by the prices of nonces: 2^%.2f calls for each nonce once, and a mean of 2^%.2f with new draws of queries, of which %.0f%% and %.0f%% fall under a seed'
               % (log2(once), log2(once - price(s.levels[0][2]) - price(s.levels[1][2]) + keep[2]), *keep[3:]))
    show('no name, trees made again from the seeds alone', 'accept', [play(rnd, fs, keep, again=True)])
    show('control, the name kept', 'Merkle', [play(rnd, fs, keep, named=True)])
    few = show('control, only the %d claws under at most one other site' % claws[1], 'OpeningFinal', [play(rnd, fs, keep, trials=64, nested=2) for _ in range(2)])
    assert all(F.span.rank() < 100 for F in few)  # so a last trial passes with chance under 2^-28
    if byte == 171:
        more = s._replace(levels=tuple(l[:3] + (2 * l[3],) for l in s.levels))
        wide = thresholds(more, fs)
        twice = show('no name, twice the queries, where %.0f%% and %.0f%% of draws fall under a seed' % wide[3:], 'accept', [play(rnd, fs, wide, s=more) for _ in range(2)])
        assert min(sum(F.met) for F in twice) > max(sum(F.met) for F in main)
        show('control, no name, opened rows hashed before their coins, second pass with no free choice', 'OpeningFinal', [play(rnd, fs, keep, s=s._replace(absorbed=True)) for _ in range(2)])
    return '\n'.join(out)


if __name__ == '__main__':
    stored = HERE / '_recursion_opening.txt'
    if sys.argv[1:] == ['write']:
        sys.exit(stored.write_text('\n'.join(small_opening()) + '\n') and 0)
    with Pool(2) as pool:
        parts = pool.map_async(part, (171, 22))
        stored_cases()
        lines = small_opening()
        assert lines == stored.read_text().splitlines()
        print('   the opening on the small system, as stored:', dict(Counter(line.split(' = ')[1] for line in lines[5:])))
        for head, text in zip(('2. OuterVerify of system 171, on random statements',
                               '3. Verify of system 22 on the stored list of 253 keys, for the whole weight, on random messages that no key signed'), parts.get()):
            print(head + '\n' + text)
