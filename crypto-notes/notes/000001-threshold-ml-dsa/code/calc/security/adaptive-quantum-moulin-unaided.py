"""Unaided Moulin under adaptive corruption and quantum queries: the small terms, and a toy run on cells not yet read.

Run: python3 adaptive-quantum-moulin-unaided.py

Part 1 evaluates the terms of proofs/adaptive-quantum-moulin-unaided.md. Part 2 checks its rounded constants. Part 3 runs a
caller that finds a hidden key with no query at a cell that honest code has read, so unread cells must be paid for too.
Each check has a control that fails.
"""
from functools import lru_cache
from hashlib import sha3_512
from math import cosh, log, log2, pi, sinh, sqrt
import random

P = 16476570255361


def lsum(*xs):
    """log2 of a sum of powers of two."""
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def weak(d):
    """The constant of weak tests at depth 2^d."""
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def terms(q, d, n, run, att, ct, ks, kem=None):
    """All arguments and results are log2. kem is the log2 of Kem, or None for no advantage."""
    s = lsum(q, n)
    u = d + q - 256
    nk = min(ct, ks + 1)
    n64 = lsum(1 + ct, log2(9) + run)
    one = 0 if kem is None else lsum(0, kem)
    t = {}
    t['x64'] = 2 + (d + q + n64 - 512) / 2
    t['xct'] = (s + ct - 256) / 2
    t['xK0'] = log2(5.8) + (one + u) / 2
    t['xpair'] = 2 + (nk + u) / 2
    t['xpad'] = log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + q) / 2, n)
    t['xtoss'] = 1 + (s + run - 512) / 2
    t['E'] = one + 2 * lsum(log2(2.9) + u / 2, log2(1.5) + (n - 256) / 2)
    t['e64'] = lsum(2 * lsum(1 + (log2(6) + d + q + run) / 2, (log2(6) + n + run) / 2) - 512, 2 * t['xtoss'],
                    log2(3) + lsum(n, n64) + n64 - 512, -900)
    t['col'] = 2 + 2 * lsum(1 + (1 + d + q) / 2, n / 2) + s - 512
    inner = [t['xK0'], t['xpair'], t['xpad'], t['xtoss']]
    t['e32'] = lsum(1 + n + nk - 256, 15 + 2 * nk - 256, 2 * ct - 255, log2(255) + run - 256)
    eK = [t['E'], 2 * t['xct']]
    if kem is not None:
        inner.append(log2(weak(d)) + kem / 2)
        eK.append(kem)
    t['e'] = lsum(*eK)
    # terms in queries alone: no failure of ML-KEM, no statistical term of the engine or the checks
    y = 2 * lsum(lsum(t['e32'], t['e64'], t['col'] * 0.99798) / 2, *inner)
    t['query'] = 2 * lsum(lsum(y, t['e']) / 2, t['x64'], t['xct'])
    t['stat'] = lsum(run - 130.6, lsum(att, run + log2(3)) - 3 * log2(P), -138.9, ct - 174.8)
    return t


def void(d, priced, **kw):
    q = max(d, 64.0)
    while True:
        kem = kw['ct'] + 2 + d + q - 256 if priced else None
        if d + q > 248 or terms(q, d, kem=kem, **kw)['query'] >= 0:
            return q
        q += 0.1


def part1():
    rows = [('17 of 25, one key generation', log2(600), 0), ('17 of 25, 2^15 resharings', 25.9, log2(2 * 2 ** 15 + 1)),
            ('128 parties, 2^22 resharings', 38, log2(2 * 2 ** 22 + 1)), ('the same, n_K = Q_ct', 38, 64)]
    print('log2 of the terms at Q = 2^128, n = 2^82, Q_run = 2^64, Q_s = 2^60')
    for name, ct, ks in rows:
        for d in (30, 54, 64):
            kw = dict(n=82, run=64, att=60, ct=ct, ks=ks)
            t = terms(128, d, **kw)
            kem = ct + 2 + d + 128 - 256
            p = terms(128, d, kem=kem, **kw)
            print(f"{name:29s} D=2^{d}: n_K {min(ct, ks + 1):.1f} xpair^2 {2 * t['xpair']:.1f} xK0^2 {2 * t['xK0']:.1f} "
                  f"xct^2 {2 * t['xct']:.1f} xpad^2 {2 * t['xpad']:.1f} x64^2 {2 * t['x64']:.1f} xtoss^2 {2 * t['xtoss']:.1f} "
                  f"col {t['col']:.1f} e32 {t['e32']:.1f} e64 {t['e64']:.1f} eK {t['e']:.1f} | queries {t['query']:.1f} void from {void(d, False, **kw):.1f} | "
                  f"ML-KEM at the price of a search {p['query']:.1f} void from {void(d, True, **kw):.1f} | static {kem:.1f}")
    t = terms(128, 30, n=82, run=64, att=60, ct=38, ks=23)
    print(f"terms with no query and no advantage, one key: {t['stat']:.1f}")
    print('bits lost on ML-KEM, log2((c^2 + 1) Q_ct), and on a 256-bit key, log2(4 n_K); both in one root, at one price')
    for name, ct, ks in rows[:3]:
        for d in (30, 54):
            c = weak(d)
            nk = min(ct, ks + 1)
            both = 2 * lsum(lsum(2 * lsum(log2(c) + ct / 2, 1 + nk / 2, log2(2.9)), ct, log2(2.1)) / 2, (ct - 2 - d) / 2)
            print(f"{name:29s} D=2^{d}: c {c:.2f} ML-KEM {log2(c * c + 1) + ct:.1f} keys {2 + nk:.1f} both {both:.1f}")
    zeta = 128 + 22 - 12 * log2(P)
    print(f"zeta at s = 2^128, Q_c = 2^22: {zeta:.1f}")
    W = 60 - 5360
    print(f"reprogramming the points of H at s = 2^300: {lsum((300 + W) / 2, 300 + W - 1, 4 + 120 - 5360):.0f}")


def part2():
    ok = True
    for dq, n, good in ((248, 240, True), (252, 240, False), (248, 255, False)):
        mu = 2.0 ** -256 / (1 - 2.0 ** (n - 256))
        a = 2 * mu * 2.0 ** 256 / (1 - 8 * 2.0 ** dq * mu)            # A / ((1 + Kem) Q 2^-256)
        da = a * 2 * 2.0 ** (dq - 256)                                # D A at Kem = 1
        a2 = 2 * mu * 2.0 ** 256 * (1 + 4 * da)                        # bounds A' / ((1 + Kem) n 2^-256)
        holds = 4 * sqrt(a) <= 5.8 and 2 * sqrt(a) <= 2.9 and sqrt(a2) <= 1.5
        print(f"DQ = 2^{dq}, n = 2^{n}: 4 sqrt(A) {4 * sqrt(a):.3f}, sqrt(A') {sqrt(a2):.3f}: "
              f"{'pass' if holds else 'fails'}{'' if good else ' (control)'}")
        ok &= holds == good
    r = random.Random(2)
    good = bad = 0
    for _ in range(10000):
        run, ct, n = 2 ** r.randrange(0, 64), 2 ** r.randrange(0, 40), 2 ** r.randrange(8, 100)
        n64 = 2 * ct + 9 * run
        need = n * n64 + (2 * ct * ct + (9 + 25 + 36 + 1 + 1) * run * run) / 2 + 6 * run * n + 256 * run + run * run / 2
        good += need <= 3 * (n + n64) * n64
        bad += need <= (n + n64) * n64
    print(f"the count of 64-byte events: {good} of 10000; control with a third of the term: {bad} of 10000")
    levels = [1, 1, 3, 6]
    print(f"roots of the four levels: {sum(sqrt(x) for x in levels):.3f} <= {sqrt(4 * sum(levels)):.3f}; "
          f"control without the factor 4: {sqrt(sum(levels)):.3f}")
    assert ok and good == 10000 and bad < 10000 and 128 * 255 < 2 ** 15
    assert sqrt(sum(levels)) < sum(map(sqrt, levels)) <= sqrt(4 * sum(levels))


Hash = lru_cache(8)(lambda *parts: sha3_512(repr(parts).encode()).digest())
opened = lambda nonces: Hash('view', Hash('sid', 'task', nonces), nonces)


class Game:
    """Batches of the honest parties 1 and 2 under their stored key of 10 bits. PRF is a table that is drawn as it is read. In
    the real game the parties read this table, and in the table game a private one. One echo with a value, named toss-1, stands
    for all rounds between the nonces and the empty echo that ends the final check."""
    def __init__(self, key, real, r):
        self.key, self.r, self.public, self.read, self.met = key, r, {}, set(), 0
        self.table = self.public if real else {}

    def entry(self, table, cell):
        if cell not in table:
            table[cell] = self.r.randbytes(32)
        return table[cell]

    def call(self, *cell):
        """A call of the caller. The game counts those at a cell that a party has read."""
        self.met += cell in self.read
        return self.entry(self.public, cell)

    def tag(self, name, i, j, dg, x):
        cell = (self.key, 'echo', name, i, j, dg, x)
        self.read.add(cell)
        return self.entry(self.table, cell)

    def start(self):
        self.nonce, self.dg, self.x = {i: self.r.randbytes(64) for i in (1, 2)}, {}, {}
        return self.nonce[1], self.nonce[2]

    def echo(self, i, nonces):
        """Party i finds its nonce in the list (C2), and sends a value with a tag for the other."""
        assert nonces[i - 1] == self.nonce.pop(i)
        self.dg[i], self.x[i] = opened(nonces), self.r.randbytes(64)
        return self.x[i], self.tag('toss-1', i, 3 - i, self.dg[i], self.x[i])

    def final(self, i, values, tag):
        """It tests its own entry (C2) and the tag of the other (C4), takes the list into its digest and sends the empty echo."""
        dg = self.dg.pop(i)
        if values[i - 1] == self.x[i] and tag == self.tag('toss-1', 3 - i, i, dg, values[2 - i]):
            return self.tag('final', i, 3 - i, Hash('view', dg, values), b'')


def caller(start, call, echo, final, calls, early=True):
    """The coordinator. For each guess it relays a new batch up to the last reply, calls the guess at the digest that this reply
    gives, hands it out and compares. With no match it names the next key. If early is false, it calls after the tag has come."""
    for g in range(calls):
        nonces = start()
        (x1, _), (x2, tag) = echo(1, nonces), echo(2, nonces)
        cell = (g, 'echo', 'final', 1, 2, Hash('view', opened(nonces), (x1, x2)), b'')
        mine = call(*cell) if early else None
        shown = final(1, (x1, x2), tag)
        if shown == (mine if early else call(*cell)):
            return g
    return calls


def guess(real, keys, calls, r, early=True):
    """Over all values of the key: the share that the caller names, the share by a match, and its calls at cells that were read."""
    named = match = met = 0
    for k in range(keys):
        game = Game(k, real, r)
        g = caller(game.start, game.call, game.echo, game.final, calls, early)
        named, match, met = named + (g == k), match + (g == k < calls), met + game.met
    return named / keys, match / keys, met


def overlap(second_on_all):
    """One step of sign change on the basis input k, in a world where k is the hidden key (its answer is the shown y) and
    in one where it is not. A state is (input, answer, memory). Returns the overlap of the two outputs and the weight that
    the second layer puts on the cell that was read."""
    k, y, z = 0, 1, 2
    outs, weight = [], 0
    for value in (y, z):
        x, a, m, sign = k, value, None, 1
        if a == y:
            sign = -1
            if not second_on_all:
                x, a, m = 'spare', 0, k
        if value == y and x == k:
            weight = 1
        if x != 'spare':
            a ^= value
        elif m is not None:
            x, m = m, 'moved'
        outs.append(((x, a, m), sign))
    return (outs[0][1] * outs[1][1] if outs[0][0] == outs[1][0] else 0), weight


def part3():
    r = random.Random(5)
    keys = 1024
    for calls in (8, 32, 128):
        (p, match, met), (table, _, _), (_, _, late) = guess(True, keys, calls, r), guess(False, keys, calls, r), guess(True, keys, calls, r, False)
        print(f"{calls} calls and a last guess on {keys} keys: real {p:.4f} ({match:.4f} by a match), table {table:.4f}; calls at a cell that was read, "
              f"over all keys: {met}, and {late} if the calls come after the tags (control); bound with unread cells "
              f"{table + calls / keys:.4f}, bound without them (control) {table + met / keys:.4f}")
        assert table + met / keys < p <= table + calls / keys and table == 1 / keys and met == 0 and late == calls
    for on_all in (False, True):
        o, w = overlap(on_all)
        print(f"second layer {'on all keys (control)' if on_all else 'spares the read cell'}: overlap {o}, "
              f"weight on the read cell {w}")
    assert overlap(False) == (0, 0) and overlap(True) == (-1, 1)


if __name__ == '__main__':
    part1()
    part2()
    part3()
