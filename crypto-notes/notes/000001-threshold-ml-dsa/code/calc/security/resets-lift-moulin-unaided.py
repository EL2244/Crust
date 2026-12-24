"""Unaided Moulin under copies, with quantum queries and with corruption during the run: terms, counts, a toy and a play.

Run: python3 resets-lift-moulin-unaided.py

Part 1 evaluates the terms of proofs/resets-lift-moulin-unaided.md. Part 2 checks its counts of events on 64 bytes.
Part 3 compares, by exact enumeration on a toy, the real game with the rules for pads and pools under hits and falls.
Part 4 runs the play in which the good signer falls later, at the true q, P and sizes. The checks of parts 2 to 4 have controls that fail.
Part 4 models round 4 alone: the shares of nonces and rows, the two challenges and the replies to round 3 are drawn at random.
"""
import hashlib
import random
from math import cosh, log, log2, pi, sinh, sqrt
from multiprocessing import Pool

import numpy as np

q = 8380417
P = 240 * q * 2 ** 13 + 1


# Part 1: the terms. All arguments and results are log2. The power 0.99798 is that of Theorem A at the order 2^14 (moulin/proof_bounds.py).
def lsum(*xs):
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def weak(d):
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def terms(Q, d, n, run, steps, ct, nk, kem=None):
    s, u = lsum(Q, n), d + Q - 256
    com = lsum(2 + run, steps)
    n64 = lsum(1 + ct, log2(7) + run, steps)
    one = 0 if kem is None else lsum(0, kem)
    t = {'x64': 2 + (d + Q + n64 - 512) / 2, 'xct': (s + ct - 256) / 2, 'xpair': 2 + (nk + u) / 2,
         'xpad': log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + Q) / 2, n), 'xtoss': 1 + (s + run - 512) / 2}
    t['e64'] = lsum(2 * lsum(1 + (d + Q + com) / 2, (n + com) / 2) - 512, 1 + lsum(n, n64) + n64 - 512, 2 * t['xtoss'], -900)
    t['e32'] = lsum(1 + n + nk - 256, 15 + 2 * nk - 256, 1 + 2 * ct - 256, log2(255) + steps - 256)
    col = 2 + 2 * lsum(1 + (1 + d + Q) / 2, n / 2) + s - 512
    inner = [log2(5.8) + (one + u) / 2, t['xpair'], t['xpad'], t['xtoss']]
    eK = [one + 2 * lsum(log2(2.9) + u / 2, log2(1.5) + (n - 256) / 2), 2 * t['xct']]
    if kem is not None:
        inner.append(log2(weak(d)) + kem / 2)
        eK.append(kem)
    y = 2 * lsum(lsum(t['e32'], t['e64'], col * 0.99798) / 2, *inner)
    t['query'] = 2 * lsum(lsum(y, *eK) / 2, t['x64'], t['xct'])
    t['static'] = 2 * lsum(lsum(t['e64'], col * 0.99798) / 2, t['x64'], t['xpad'], t['xtoss'])
    return t


def void(d, priced, **kw):
    """The exponent of Q at which the terms pass 1, rounded up to a tenth."""
    Q = max(d, 64.0)
    while d + Q <= 248 and terms(Q, d, kem=kw['ct'] + 2 + d + Q - 256 if priced else None, **kw)['query'] < 0:
        Q += 0.1
    return Q


def part1():
    print('log2 of the terms at Q = 2^128, n = 2^90, Q_run = 2^64, Q_p = 2^72, Q_ct = 2^25.9')
    for nk, mk in ((17, 1), (32, 32), (48, 48), (72, 72)):
        for d in (30, 54):
            kw = dict(n=90, run=64, steps=72, ct=25.9, nk=nk)
            t, u = terms(128, d, **kw), d + 128 - 256
            p = terms(128, d, kem=25.9 + 2 + u, **kw)
            print(f"n_K 2^{nk} m_K 2^{mk} D 2^{d}: xpair^2 {2 * t['xpair']:.1f} x64^2 {2 * t['x64']:.1f} xpad^2 {2 * t['xpad']:.1f} "
                  f"xtoss^2 {2 * t['xtoss']:.1f} e32 {t['e32']:.1f} e64 {t['e64']:.1f} | queries {t['query']:.1f} void from {void(d, False, **kw):.1f} | "
                  f"ML-KEM at the price of a search {p['query']:.1f} void from {void(d, True, **kw):.1f} | "
                  f"static: oracle terms {t['static']:.1f}, Kem {25.9 + 2 + u:.1f}, 5 PRF at 4 m_K u {log2(20) + mk + u:.1f}")
    print(f"keys meet ML-KEM at n_K {[round(2 * log2(weak(d)) + 25.9 - 2, 1) for d in (30, 54)]} (falls) and at m_K {25.9 - log2(5):.1f} (static)")
    n64 = lsum(39, log2(7) + 64, 72)
    print(f"classical, at the caps Q_h = 2^180, Q_ct = 2^38: keys at m_K = 2 {log2(3) + 180 - 256:.1f}, at m_K = 2^72 {72 + 180 - 256:.1f}; "
          f"slots and tags {lsum(77, log2(255) + 72) - 256:.1f}; 64 bytes {lsum(2 * 180 - 513, log2(3) + lsum(180, n64) + n64 - 512):.1f}; "
          f"one key, no advantage {lsum(64 - 130.6, lsum(60, 64 + log2(3)) - 3 * log2(P), -138.9):.1f}")
    print(f"128 summed responses stay below P/2: {128 * q < P // 2}; control, 2^21 of them: {2 ** 21 * q < P // 2}")


# Part 2: the events on strings of 64 bytes, in units of 2^-512.
def part2():
    r = random.Random(3)
    good = [0, 0]
    bad = [0, 0]
    for _ in range(10000):
        run = 2 ** r.randrange(0, 64)
        steps, ct, n = run * 2 ** r.randrange(0, 9), 2 ** r.randrange(0, 40), 2 ** r.randrange(8, 100)
        com, n64 = 4 * run + steps, 2 * ct + 7 * run + steps
        equal = (2 * ct * ct + (9 + 25 + 1) * run * run + 2 * com * com + steps * steps) / 2
        quantum = n * n64 + n * com + 256 * run + equal
        classical = quantum + n * com + 4 * n * run
        good[0] += quantum <= 2 * (n + n64) * n64
        good[1] += classical <= 3 * (n + n64) * n64
        bad[0] += quantum <= (n + n64) * n64
        bad[1] += classical <= 2 * (n + n64) * n64
    print(f"counts, quantum and classical: {good} of 10000; controls with one unit less: {bad} of 10000")
    assert good == [10000, 10000] and max(bad) < 10000 and 128 * 255 < 2 ** 15


# Part 3: three parties. Party i holds x_i in Z_3, keeps u_i = x_i + pad, and sends maps of u_i + eps that are not additive, under
# pads in Z_2, on three inputs: 1 and 2 on the chain, and 3 on a side branch. A fall shows x_i and all edges at i.
F = {1: (0, 0, 1), 2: (0, 1, 0), 3: (1, 0, 0)}
UNIT = 6 ** 30
MOD = {0: 3, 1: 2, 2: 2, 3: 2}


class Tape:
    def __init__(self, coins):
        self.coins, self.k, self.w = coins, 0, UNIT

    def draw(self, m):
        if self.k == len(self.coins):
            self.coins.append([0, m])
        v = self.coins[self.k][0]
        self.k += 1
        self.w //= m
        return v


class Real:
    def __init__(self, tape, mode):
        self.t, self.e = tape, {}
        self.xs = [tape.draw(3) for _ in range(3)]
        self.x = sum(self.xs) % 3

    def edge(self, l, i, j):
        k = (l, min(i, j), max(i, j))
        if k not in self.e:
            self.e[k] = self.t.draw(MOD[l])
        return self.e[k] if i < j else -self.e[k]

    def pad(self, l, i):
        return sum(self.edge(l, i, j) for j in range(3) if j != i)

    def hit(self, i):
        pass

    def send(self, i, l, eps):
        return (F[l][(self.xs[i] + self.pad(0, i) + eps) % 3] + self.pad(l, i)) % 2

    def fall(self, i):
        return self.xs[i], tuple(self.edge(l, i, j) % MOD[l] for l in range(4) for j in range(3) if j != i)


class Sim:
    """Reads x only through the virtual element. Own shares are drawn at a fall, and elements come from a list."""

    def __init__(self, tape, mode):
        self.t, self.mode, self.x = tape, mode, tape.draw(3)
        self.list = [tape.draw(3) for _ in range(2)]
        self.virtual = (self.x - sum(self.list)) % 3
        self.el, self.m, self.first, self.shown, self.up = {}, {}, {}, {}, {0, 1, 2}

    def show(self, i):
        if i not in self.el:
            self.el[i] = self.list.pop(0) if self.list else self.t.draw(3)

    def hit(self, i):
        if self.mode == 'late':
            self.guess = self.t.draw(3)
        else:
            self.show(i)

    def val(self, l, e, eps):
        return F[l][(e + eps) % 3]

    def known(self, l, i):
        return sum(v for (a, b, c), v in self.shown.items() if a == l and b == i)

    def total(self, l, among):
        hidden = self.list + [self.virtual]
        return sum(self.val(l, self.el[i], self.first[i, l]) for i in among if i in self.el) + sum(self.val(l, e, 0) for e in hidden)

    def send(self, i, l, eps):
        if (i, l) in self.m:
            e = self.el[i] if i in self.el else self.guess
            return (self.m[i, l] + self.val(l, e, eps) - self.val(l, e, self.first[i, l])) % 2
        self.first[i, l] = eps
        rest = self.up - {i}
        if all((j, l) in self.m for j in rest):
            own = self.total(l, self.up) + sum(self.known(l, j) for j in self.up) - sum(self.m[j, l] for j in rest)
            self.m[i, l] = own % 2
        else:
            self.m[i, l] = self.t.draw(2)
        return self.m[i, l]

    def fall(self, i):
        self.show(i)
        x, rest = self.t.draw(3), sorted(self.up - {i})
        for l in range(4):
            need = None
            if l == 0:
                need = self.el[i] - x - self.known(0, i)
            elif (i, l) in self.m:
                need = self.m[i, l] - self.val(l, self.el[i], self.first[i, l]) - self.known(l, i)
            elif rest and all((j, l) in self.m for j in rest):
                need = self.total(l, rest) + sum(self.known(l, j) - self.m[j, l] for j in rest)
            if (self.mode, l) in (('free', 3), ('loose', 0)) or (self.mode == 'open' and l and (i, l) not in self.m):
                need = None
            r = [self.t.draw(MOD[l]) for _ in rest[:-1 if need is not None else None]]
            if need is not None and rest:
                r.append((need - sum(r)) % MOD[l])
            for j, v in zip(rest, r):
                self.shown[l, i, j], self.shown[l, j, i] = v, -v
        self.up.discard(i)
        return x, tuple(self.shown[l, i, j] % MOD[l] for l in range(4) for j in range(3) if j != i)


def adversary(g, plan):
    v = [g.send(0, 1, 0)]
    h = 2 * v[0]                                   # the hit depends on the view
    g.hit(h)
    v += [g.send(h, 1, 0), g.send(h, 1, 1)] + [g.send(i, 1, 0) for i in (1, 2)]   # a second version; input 1 closes
    v += [g.send(h, 3, 0), g.send(h, 3, 2)]        # the side branch
    k = (h + 1 + (v[-1] + v[3]) % 2) % 3
    last = 3 - h - k
    v += [g.send(h, 2, 1), g.send(last, 2, 0)]
    if plan == 'other':
        v.append(g.fall(k))                        # this fall closes input 2
        v.append(g.send(h, 2, 2))
    if plan == 'both':
        v += [g.fall(h), g.fall(k)]
    if plan == 'hit':
        v.append(g.fall(h))
        g.hit(k)
        v += [g.send(k, 2, 1), g.send(k, 2, 2), g.send(k, 3, 0)]
    if plan == 'good':
        v += [g.fall(k), g.fall(last)]             # no signer is left that is neither hit nor fallen
    return tuple(v)


def law(job):
    kind, plan, mode = job
    out, coins = {}, []
    while True:
        tape = Tape(coins)
        game = (Real if kind == 'real' else Sim)(tape, mode)
        key = (game.x, adversary(game, plan))
        out[key] = out.get(key, 0) + tape.w
        del coins[tape.k:]
        while coins and coins[-1][0] == coins[-1][1] - 1:
            coins.pop()
        if not coins:
            return out
        coins[-1][0] += 1


def part3():
    rows = [('a hit, then another party falls and closes an input', 'other', 'pool', True),
            ('the hit party falls, then another', 'both', 'pool', True),
            ('the hit party falls, then a second hit', 'hit', 'pool', True),
            ('control: the good party falls too', 'good', 'pool', False),
            ('control: edges on the side branch under no condition', 'hit', 'free', False),
            ('control: edges under the element under no condition', 'other', 'loose', False),
            ('control: no condition at a fall that closes', 'other', 'open', False),
            ('control: elements shown at falls only', 'other', 'late', False)]
    jobs = sorted({('real', p, '') for _, p, _, _ in rows}) + [('sim', p, m) for _, p, m, _ in rows]
    with Pool(6) as pool:
        laws = dict(zip(jobs, pool.map(law, jobs)))
    for name, p, m, want in rows:
        a, b = laws['real', p, ''], laws['sim', p, m]
        d = sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b))
        print(f"{name}: statistical distance {d / (2 * UNIT):.4f}")
        assert sum(a.values()) == sum(b.values()) == UNIT and (d == 0) == want


# Part 4: round 4 of one attempt on two branches. The hit signers are copied, and the disks of all others are read later.
N, ELL = 256, 5
roots = [pow(1753, 2 * k + 1, q) for k in range(N)]
V = np.array([[pow(r, j, q) for j in range(N)] for r in roots], dtype=object)
W = np.array([[pow(r, -j, q) * pow(N, -1, q) % q for r in roots] for j in range(N)], dtype=object)


def ring(a, c, divide=False):
    """Each of the five polynomials of a times c, or over c, modulo q."""
    C = V.dot(np.array(c, dtype=object)) % q
    if divide:
        C = np.array([pow(int(x), -1, q) for x in C], dtype=object)
    return np.concatenate([W.dot(V.dot(a[N * j:N * j + N]) % q * C % q) % q for j in range(ELL)])


def stream(key, label, m, n=ELL * N):
    out = hashlib.shake_256(key + label).digest(16 * n)
    return np.array([int.from_bytes(out[16 * k:16 * k + 16], 'little') % m for k in range(n)], dtype=object)


def play(seed, size, hit, read, given=(), copied=True, same_reply=True, keys_last=True, threshold=None):
    r = random.Random(seed)
    vec = lambda m, n=ELL * N: np.array([r.randrange(m) for _ in range(n)], dtype=object)
    S = range(1, size + 1)
    s1 = np.array([r.randrange(-4, 5) % q for _ in range(ELL * N)], dtype=object)
    poly = [s1] + [vec(q) for _ in range((threshold or size) - 1)]
    sq = {i: sum(a * i ** k for k, a in enumerate(poly)) % q for i in S}
    L = {i: int(np.prod([j * pow(j - i, -1, q) % q for j in S if j != i], dtype=object)) % q for i in S}
    stored = {(i, j): r.randbytes(32) for i in S for j in S if i < j}
    batch = stored if keys_last else {p: r.randbytes(32) for p in stored}

    def zs(keys, i, label, m, among=S):
        return sum(stream(keys[min(i, j), max(i, j)], label, m) * (1 if i < j else -1) for j in among if j != i) % m

    y = {(i, a): vec(q) for i in S for a in (0, 1)}
    rows = {(i, a): ([vec(P, 429) for _ in range(3)], [vec(P, 429) for _ in range(3)]) for i in S for a in (0, 1)}
    powers = np.array([[pow(j, k, P) for j in range(1, 430)] for k in range(427)], dtype=object)

    def round4(i, attempt, c, reply, digest):
        products, keys = rows[i, attempt]
        cover = np.concatenate([powers.dot((products[t] + reply * keys[t]) % P) % P for t in range(3)])[:ELL * N]
        piece = (L[i] * sq[i] + zs(batch, i, b'share', q)) % q
        return ((y[i, attempt] + ring(piece, c)) % q + cover + zs(batch, i, b'online4' + digest, P)) % P

    cs = []
    for _ in range(2):
        c = [0] * N
        for k in r.sample(range(N), 49):
            c[k] = r.choice([1, q - 1])
        cs.append(c)
    replies = [vec(P, 429), vec(P, 429)]
    a = sum(round4(i, 0, cs[0], replies[0], b'A') for i in hit)
    b = sum(round4(i, 0 if copied else 1, cs[1], replies[0 if same_reply else 1], b'B') for i in hit)
    for i in hit:                                   # later: the stored keys and shares of the parties that are read
        a, b = a - zs(stored, i, b'online4A', P, read), b - zs(stored, i, b'online4B', P, read)
    d = np.array([x - P if x > P // 2 else x for x in (a - b) % P], dtype=object) % q
    got = ring(d, [(x - z) % q for x, z in zip(*cs)], divide=True) + sum(L[j] * sq[j] + zs(stored, j, b'share', q) for j in read)
    return int(sum((got + sum(L[j] * sq[j] for j in given)) % q == s1))


def part4():
    rows = [('3 signers, one copied, two read later', dict(size=3, hit=[2], read=[1, 3]), True),
            ('4 signers, two copied, two read later', dict(size=4, hit=[1, 3], read=[2, 4]), True),
            ('4 signers at threshold 3, two copied, two read later', dict(size=4, hit=[1, 3], read=[2, 4], threshold=3), True),
            ('control: the share of the good signer is given, and its keys are not', dict(size=3, hit=[2], read=[1], given=[3]), False),
            ('control: a fresh attempt in place of the copy', dict(size=3, hit=[2], read=[1, 3], copied=False), False),
            ('control: another reply to round 3', dict(size=3, hit=[2], read=[1, 3], same_reply=False), False),
            ('control: keys of the batch are not on the disk', dict(size=3, hit=[2], read=[1, 3], keys_last=False), False)]
    for name, kw, want in rows:
        got = [play(seed, **kw) for seed in range(3)]
        print(f"{name}: coefficients of s1 found, of 1280: {got}")
        assert all((x == ELL * N) if want else x < 10 for x in got)


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
