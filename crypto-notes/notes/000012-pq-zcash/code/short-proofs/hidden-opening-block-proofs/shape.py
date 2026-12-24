"""Protocol K for one line of search.out or chain.out: its rounds, hashed strings, layout and bound.

A Shape lists every round with its grinding bits, error, cells and bytes, and every opening with its calls
of the permutation. It places the calls in the grid of the node above, and records each clause of
Condition (layout) with its value.
"""

import json, os, re, sys
from fractions import Fraction as Fr
from math import comb, lgamma, log, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'flat-block-proof'))
import rounds as R
import top

LAM, M = 132, 14  # target error in bits; the m of Lemma 4
W1 = 1 + 2.75 / (M - 3)  # the w of Theorem K
ZETA = (8 * comb(M, 3) + 12) * 2.0**-128
CLOSE = (2048, 4096, 131072)  # lengths of the closings of step 2
UNIT, FMAX, REGION = 8192, 1493, 8192  # words in a unit; terms of f in a body; words in a region E_i
cl, lg, nonce = R.cl, R.lg, R.nb
up = lambda a, b: -(-a // b)
calls = lambda nbytes: up(nbytes + 8, 136)
lfac = lambda x: lgamma(x + 1) / log(2)


def counts():
    """Set W's calls, places, image lanes, constraints and closing lengths, from image.out."""
    v = list(map(int, re.findall(r'\d+', open(os.path.join(HERE, 'image.out')).read())))
    return dict(calls=v[0], places=v[2], image=v[3], constraints=v[5], close=v[9:12])


def line(name, key):
    return next(l for l in open(os.path.join(HERE, name)) if l.startswith(key + ' '))


def tail(n, tau, x):
    """lg of a bound on Pr[Bin(n, 2^-tau) > x]: the first term, over one minus the ratio of terms."""
    p, y = 2.0**-tau, x + 1
    r = (n - y) / (y + 1) * p / (1 - p)
    assert r < 1
    return lfac(n) - lfac(y) - lfac(n - y) - tau * y + (n - y) * log2(1 - p) - log2(1 - r)


def tree(leaves, t):
    """Depth of the paths and size of the cap that need the fewest calls."""
    _, d = min((calls(64 * up(leaves, 1 << d)) + t * d, d) for d in range(30) if up(leaves, 1 << d) <= 2048)
    return d, up(leaves, 1 << d)


def most_siblings(t, n):
    """Merkle siblings when t paths share as few nodes as possible."""
    s = 0
    while n > 1:
        s += 2 * min(t, up(n, 2)) - min(t, n)
        n = up(n, 2)
    return s


def points(a, n, t, bias):
    return lg((a * (Fr(1, n) + Fr(1, 2**bias))) ** t)


class Round:
    def __init__(self, layer, part, name, g, err, clear=0, long=0, leaves=None):
        # err: lg of the error
        self.layer, self.part, self.name, self.g, self.err = layer, part, name, g, err
        self.clear, self.long = clear, long  # bytes sent in the clear; bytes of the long message
        self.leaves = leaves  # (number, opened, bytes of a leaf, depth) under a cap
        self.junk, self.extra, self.get = None, 0, 0  # (j, e) of a keel level; further cells; n_d at c_2

    def add(self, err):
        self.err = log2(2.0**self.err + 2.0**err)

    cells = property(lambda s: (s.long > 0) + (s.leaves[0] if s.leaves else 0) + s.extra)
    sent = property(lambda s: s.clear + 64 * (s.long > 0) + nonce(s.g))

    def strings(self):
        """Byte lengths of what the verifier hashes: the long message, then each leaf with its siblings."""
        n, t, leaf, depth = self.leaves or (0, 0, 0, 0)
        return [self.long] * (self.long > 0) + [leaf, *[64] * depth] * t

    def openings(self):
        """Calls of the long message, and of each leaf with its path."""
        n, t, leaf, depth = self.leaves or (0, 0, 0, 0)
        return calls(self.long) * (self.long > 0), [calls(leaf) + depth] * t


class Shape:
    def __init__(self, text, listed=None):
        """listed: None for protocol K, or the number of proofs that a proof of the chain lists."""
        head, rest = text.split('#')
        self.name, self.chain, self.listed = ' '.join(head.split()[:4]), listed is not None, listed or 0
        self.slots, self.rounds, self.tests = int(head.split()[1]), [], []
        self.front, opening, keel, upper = rest.split()
        self.levels = [tuple(map(int, x.split(','))) for x in opening.split('|')[:-1]]
        self.keel = [(x[0], *map(int, x[1:].split(','))) for x in keel.split('|')[1:-1]]
        self.keel_g, self.terms = int(keel.split('|')[0][1:]), int(keel.split('|')[-1][1:])
        self.nodes = [
            {a: int(c) for a, c in re.findall(r'([A-Za-z]+)(\d+)', x)} for x in re.findall(r'N\[(.*?)\]', upper)
        ]
        self.layer0()
        for d, v in enumerate(self.nodes, 1):
            self.node(d, v)
        self.body()
        for d, v in enumerate(self.nodes, 1):
            self.place(d, v)
        self.last = None if self.chain else self.last_layer(int(upper[upper.rindex(',t') + 2 : -1]))
        self.test('nonces', 'every round grinds 4 to 30 bits', all(4 <= r.g <= 30 for r in self.rounds))

    def test(self, clause, text, ok):
        self.tests.append((clause, text, bool(ok)))

    def put(self, *a, **k):
        self.rounds.append(Round(*a, **k))
        return self.rounds[-1]

    def grid(self, js, total):
        self.test('L1', 'a grid covers its %d rounds' % total, sum(js) == total)
        for j in js:
            size = 16 * (3**j - 1)
            self.put(0, 'front', 'grid', 4 + cl(3 * j), log2(2 * j) - 128, **{'long' if j > 1 else 'clear': size})

    def close(self, bs, length):
        for b in bs[:-1]:
            self.put(
                0,
                'front',
                'closing',
                4 + cl(3 * b),
                log2(2 * b - 1) - 128,
                **{'long' if b > 2 else 'clear': 32 * (b - 1)},
            )
            length = up(length, b)
        self.test('L1', 'a closing ends in its tail', length == bs[-1] <= 4)
        self.put(0, 'front', 'tail', 4, -128, clear=16 * length)

    def layer0(self):
        c, s, m = counts(), self.slots, self.listed
        n0, t0 = self.levels[0][2:4]
        depth, cap = tree(n0, t0)
        first = self.put(
            0,
            'open',
            'first',
            max(9, cl(n0) - 9),
            log2(cl(s) + cl(c['constraints'])) - 128,
            long=64 * cap,
            leaves=(n0, t0, 16 << self.levels[0][0], depth),
        )
        first.extra, first.clear = m, 3 * m
        keccak, close960, slots, *closings, sums, lanes = json.loads(self.front)
        for bs, length, need in zip(closings, CLOSE, c['close'], strict=True):
            self.test('L1', 'a closing of length %d holds %d products' % (length, need), need <= length)
            self.grid(slots, cl(s))
            self.close(bs, length)
        self.rounds[-1].clear += 16 + 3  # v', and the length of the nonce stream
        self.grid(sums, cl(c['calls']))
        start = len(self.rounds)
        for _ in range(12):
            self.grid(keccak, cl(s) + cl(c['calls']))
            self.close(close960, 960)
        hosts = [r for r in self.rounds[start:] if r.name == 'grid' and r.long]
        self.put(0, 'front', 'join', 4, -128)
        self.grid(lanes, cl(c['places']) + 6)
        for _ in range(7):
            self.put(0, 'front', 'switch', 4, -128, clear=16)
        rho = sum(x[0] for x in self.levels)
        self.lay_keel(hosts, rho)
        self.open_table()
        groups, image, table = s // 16, self.image, self.levels[0][1] << self.levels[0][0]
        a, b = up(c['image'], 1024), up(c['places'], 1024)
        self.test(
            'L1', 'the image has %d units, for %d' % (image // UNIT, a * groups + m), image // UNIT >= a * groups + m
        )
        self.test(
            'L1',
            'the table has %d units, for %d' % (table // UNIT, b * groups + m),
            table // UNIT >= b * groups + m and image <= table,
        )
        self.test('L1', '2^%d divides K_1 = %d' % (rho, image), image % 2**rho == 0)

    def lay_keel(self, hosts, rho):
        self.image = size = self.keel[0][1] * self.keel[0][2]
        self.test(
            'L2', '%d grids for %d levels of the keel' % (len(hosts), len(self.keel)), len(hosts) >= len(self.keel)
        )
        shown, worst, split, prev = 0, -999, 0, None
        for host, (kind, a, k, n, t, e, j, x, tau) in zip(hosts, self.keel):
            self.test(
                'L2',
                'keel level: A in 2, 4, 8; A k >= terms; j <= e + 1; 16 | tau | 1024; N <= 2^32',
                a in (2, 4, 8) and a * k >= size and j <= e + 1 and tau % 16 == 0 and 1024 % tau == 0 and n <= 2**32,
            )
            if kind == 'L':
                product *= a
                self.test(
                    'L2',
                    'link: same points; the product of arities divides N and is at most 2^16',
                    prev == (n * a, t) and fresh % product == 0 and product <= 2**16,
                )
            else:
                fresh, product, shown = n, 1, shown + t
            shown += (a - 1) * t
            leaves = up(n * tau, 1024)
            depth, cap = tree(leaves, t)
            host.name, host.g, host.long, host.leaves = 'grid and u', 14, host.long + 64 * cap, (leaves, t, 128, depth)
            host.add(tail(n, tau, x))
            host.junk = (j, e)
            worst = max(worst, points(k + e + x - 1, n, t, 48))
            size, split, prev = k + j - 1, split + cl(a), (n, t)
        self.test(
            'L2',
            'f has K_e = %d terms; the keel splits %d of %d folded bits' % (size, split, rho),
            size == self.terms and split <= rho,
        )
        self.tags = sum(x[3] for x in self.keel)
        self.f = self.put(0, 'keel', 'keel points', self.keel_g, worst, long=16 * (FMAX if self.chain else size))
        degree = REGION if self.listed else FMAX if self.chain else size
        self.put(0, 'keel', 'merge', 17 if self.chain else 14, log2(degree) - 128, clear=16 * shown + 16)

    def open_table(self):
        size = self.levels[0][1] << self.levels[0][0]
        for i, (r, k, n, t, g, parts) in enumerate(self.levels):
            a = (n + k + 1) // 2
            self.test(
                'L2',
                'level %d: 2A >= l + k with A = %d; 2^R k is the size of its table' % (i, a),
                k << r == size and a <= n <= 2**32,
            )
            for p in range(parts):
                j = r // parts + (p < r % parts)
                self.put(0, 'open', 'folds', 4, log2(j * (n + 2)) - 256, long=32 * (3**j - 1))
            if i + 1 < len(self.levels):
                r1, _, n1, t1 = self.levels[i + 1][:4]
                depth, cap = tree(n1, t1)
                x = self.put(
                    0, 'open', 'points', g, points(a - 1, n, t, 64), long=64 * cap, leaves=(n1, t1, 32 << r1, depth)
                )
            else:
                x = self.put(0, 'open', 'points', g, points(a - 1, n, t, 64), long=32 * k)
            x.add(-256)
            size = k

    def node(self, d, v):
        u, G, w, mu, n, r, D, t, h, sb = (v[a] for a in 'u G w mu n r D t h s'.split())
        k, m = 1621 * mu, 4 * G + 3 * w
        self.test(
            'L2',
            'node %d: n* = %d >= mu k + 3r = %d; r = %d >= 64 mu' % (d, D + 1, k + 3 * r, r),
            D + 1 >= k + 3 * r and r >= 64 * mu and D < n <= 2**16,
        )
        e1 = lg(Fr(comb(n, k + 2 * r + 1), comb(D - r, k + r))) - (8 * sb - 1) * (r + 1)
        put = lambda *a, **kw: self.put(d, 'nodes', *a, **kw)
        put('multipliers', 14, e1, long=64 << h, leaves=(n, t, 2 * up(4 * (4 * G * u + 2 * w), mu), cl(n) - h))
        v['c2'] = put('c2', v['gp'], log2(3) - 128, long=sb * (k + r))
        put('P1', 14, log2(5 * 63) - 128, long=16 * (316 + 64), clear=16)
        put('P2', 14, log2(5 * (m - 1)) - 128, long=16 * (5 * m - 4))
        if u > 1:
            put('P3', 14, log2(5 * (u - 1)) - 128, long=16 * (5 * u - 4))
        put('theta', 19, log2(max(390, 1620 + 16 * r)) - 128 + 1e-12, long=16 * (1621 + 391))
        put('node points', v['g'], points(D, n, t, 64), long=2 * (k + 128 * mu - 1))

    def below(self, d):
        """The rounds whose openings layer d proves valid."""
        return [r for r in self.rounds if r.layer == d - 1 and r is not self.f]

    def body(self):
        top_rounds = self.below(len(self.nodes) + 1) + [self.f]
        strings = [x for r in top_rounds for x in r.strings()]
        self.body_bytes, self.body_words = sum(strings), sum(up(x, 16) for x in strings)
        self.body_calls = sum(a + sum(b) for a, b in (r.openings() for r in top_rounds))
        if self.chain:
            self.test(
                'L4',
                'a body has %d words, for a region of %d; K_e = %d <= %d' % (self.body_words, REGION, self.terms, FMAX),
                self.body_words <= REGION and self.terms <= FMAX,
            )

    def place(self, d, v):
        """Lay the calls end to end along the rows of the grid, and count the entries that Get reads."""
        width, at, rows = v['G'] * v['u'], 0, []

        def take(n):
            nonlocal at
            met = set(range(at // width, (at + n - 1) // width + 1))
            at += n
            return met

        for r in self.below(d):
            a, leaves = r.openings()
            if a:
                message = take(a)
                rows += [len(message)] + [len(message | take(b)) for b in leaves]
        vectors = self.listed if d == 1 else 1
        if d == 1:
            rows += [len(take(self.body_calls)) for _ in range(self.listed)]
        clause = 'L4' if d == 1 and self.listed else 'L3'
        self.test(clause, 'node %d has room for %d calls, and holds %d' % (d, 64 * width, at), at <= 64 * width)
        self.test(
            clause,
            'node %d has %d wide cells with 2,048 spare bits each, for %d' % (d, v['w'], vectors),
            v['w'] >= vectors,
        )
        v['in'], v['openings'], v['rows'], v['entries'] = at, len(rows), max(rows), 13 * width * max(rows)
        v['get'], v['whole'] = 2 * M * 13 * width * sum(rows), 2 * M * 13 * width * 64 * len(rows)
        v['c2'].get = v['get']

    def last_layer(self, t):
        J = 16 * up(self.body_calls, 16)
        x = top.top(J, [(t, top.TG[t])])[t]
        y = R.last(LAM, *x[3])
        w, n = x[3][0], x[3][3]
        self.test(
            'L2',
            'last layer: %d calls in %d words; A = %d >= k + max(r, 26) = %d; p = %d <= 500'
            % (J, w * y['k'], y['A'], y['k'] + max(y['r'], 26), y['p']),
            2 * w * y['k'] >= 25 * J and y['k'] + max(y['r'], 26) <= y['A'] <= n <= 2**32 and y['p'] <= 500,
        )
        return dict(
            calls=J,
            level=x[3],
            bytes=x[1] + top.fr(cl(J)),
            rounds=top.rounds(cl(J)),
            paths=32 * (most_siblings(t, n) - R.sib(t, n)[0]),
            bits=min(*y['bits'].values(), *R.steps(LAM).values()),
            **{a: y[a] for a in 'Arp'},
        )

    def parts(self):
        o = {}
        for r in self.rounds:
            o[r.part] = o.get(r.part, 0) + r.sent
        if self.last:
            o['last'] = self.last['bytes']
        return o

    size = property(lambda s: sum(s.parts().values()))
    count = property(lambda s: len(s.rounds) + (s.last['rounds'] if s.last else 0))

    @property
    def longest(self):
        """Bytes with 512 bits of unary nonce code in every round, in place of the mean 2.54, and unshared paths."""
        return self.size + self.count * (512 - 2.54) / 8 + (self.last['paths'] if self.last else 0)

    def kappa(self, q, t, wh, whole=False, junk=True):
        """Theorem K's bound, for lg Q' = q, lg T = t and lg W_h = wh.

        whole: Get reads the whole matrix. junk=False leaves out the term J of Lemma 3.
        """
        x, best = 2.0 ** (t - wh), 2.0 ** -self.last['bits'] if self.last else 0
        for r in self.rounds:
            e = 2.0**r.err
            if junk and r.junk:
                j, err = r.junk
                e += 2.0 ** min(0, j * (q - 128) - lfac(err + 1) + lfac(err + 1 - j))
            e = W1**r.layer * (e + r.cells * x)
            if r.get:
                n = self.nodes[r.layer - 1]['whole' if whole else 'get']
                e += W1 ** (r.layer - 1) * (ZETA + 2 * n * x)
            best = max(best, e * 2.0**-r.g)
        return 2 * (2.0**q + 1) ** 2 * 2.0**-256 + 2.0**q * best + x * sum(W1**d for d in range(len(self.nodes) + 1))


KEYS = ((910, 'W 912 K1 T11.14'), (75, 'W 80 K1 T3.81'))


OTHERS = (
    'W 16 K1 T0.80',
    'W 128 K1 T3.81',
    'W 384 K1 T5.44',
    'W 512 K1 T5.44',
    'W 640 K1 T11.14',
    'W 768 K1 T11.14',
    'W 1024 K1 T11.14',
)
BATCHES = ('W 2048 K1 T22.30', 'W 4096 K1 T44.60', 'W 8192 K1 T89.10')


def plain(keys):
    return [Shape(line('search.out', key)) for key in keys]


def chain(key):
    """The proofs of the chain that list 0, 1 and 2 others."""
    return [
        Shape(text, m)
        for m, text in enumerate(l for l in open(os.path.join(HERE, 'chain.out')) if l.startswith(key + ' '))
    ]


def entries():
    """(payments, shape) for the two sizes of block on the page: K, then the chain."""
    return [(n, Shape(line('search.out', key))) for n, key in KEYS] + [(n, s) for n, key in KEYS for s in chain(key)]
