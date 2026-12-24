"""Freshet under adaptive corruption and against quantum queries: the constants of proofs/freshet-adaptive.md and
proofs/freshet-quantum.md, and a linear model of the locks.

Run: python3 freshet-lifts.py

Part 1 gives the terms of the classical theorem. Part 2 checks the budget of each row in 60 digits. Part 3 gives the mass of
the high part of a key. Part 4 evaluates the small terms of the two quantum theorems. Part 5 plays votes and corruptions in
any order on polynomials over a small field, and checks by rank that the first lock holds until its digest is full and the
second until its view is open. Each check of part 5 has a control that fails.
"""
from decimal import Decimal, getcontext
from functools import lru_cache
from itertools import permutations, product
from math import ceil, comb, cosh, log, log2, pi, sinh, sqrt
import random

Q = 8380417
LQ = log2(Q)
FIELD = 9 * LQ


def lsum(*xs):
    """log2 of a sum of powers of two."""
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def up(x):
    """Rounded up to a tenth."""
    return ceil(10 * x - 1e-9) / 10


def degree(n, scores=16):
    f = (n - 1) // 3
    return log2(comb(n - 1, f + 2)) + scores * (1 - LQ)


def history(n):
    f = (n - 1) // 3
    return log2(min(comb(n, f), (f + 1) * comb(f + 3, 3)))


def part1():
    print(f'log2 |F| = {FIELD:.3f}, log2 q^18 = {18 * LQ:.3f}')
    for n in (4, 10, 25, 37, 64, 100, 128):
        print(f'N = {n}: degree test {up(degree(n))} per call, factor of history {history(n):.1f} bits')
    worst = max(degree(n) for n in range(4, 129))
    print(f'largest term of the degree test up to N = 128: {up(worst)}; with 14 scores {up(degree(128, 14))}')
    assert worst < -237
    linear, square = lsum(-FIELD, -256), lsum(-18 * LQ - 1, -512, log2(257) - 513)
    print(f'per call, hits and checks: {linear:.3f}; per squared call, multipliers, trace and late parcels: {square:.3f}')
    assert linear < -206.9 and square < -414
    lots = 16 * 1024 + 16 * 1024 // 2 + 1023
    print(f'lots of a dealer, at 16 keys and the most spares: at most {lots}, 2^{log2(lots):.2f}')
    assert log2(lots) < 14.7 and log2(lots) - 256 < -241


def part2():
    getcontext().prec = 60
    two = Decimal(2)
    for l, b in ((1024, 78713), (512, 46529), (256, 29002)):
        x = Decimal(b) / (49 * l)
        tail = 128 * (-l * (x - 1 - x.ln())).exp() + l * l * two ** -385 + 3 * 1024 * two ** Decimal('-192.5')
        print(f'L = {l}, B = {b}: log2 of the chance to exceed the budget, with a row picked after H {tail.ln() / two.ln():.4f}')
        assert tail < two ** -168
    for m in range(3, 600):
        left, right = 4 ** m, 1
        for j in range(m + 1, 2 * m + 1):
            right *= j
        assert left <= right
    print('4^m m! <= (2m)! from m = 3 on: checked to 599, and each further factor 2(2m + 1) passes 4')


def part3():
    mass = -log2(90.5 * sqrt(2 * pi))
    mean = 1536 * (14 - LQ) + 256 * lsum(0, 6 * (LQ - 14) - 39)
    print(f'largest mass of a coefficient 2^{mass:.2f}; mean of p_A 2^{mean:.0f}; mass of t1 2^{mean / 2:.0f}')
    assert mass < -7.8 and mean < -9900
    w = 256 - 4900
    assert lsum((256 + w) / 2, 1 + 256 + w, 256 + w) < -2000


@lru_cache(None)
def weak(d):
    """The constant of weak tests at depth 2^d."""
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def terms(q, d, n, u, big_l, nid=10.0, qc=80.0, qr=64.0, nl=14.7):
    """Arguments and results are log2, apart from the number n of parties."""
    f, ln = (n - 1) // 3, log2(n)
    j, s, a, dq = u + ln, lsum(q, qc), ceil(u) + 14, d + q
    t = {}
    xi = 2 * lsum(1 + dq / 2, (log2(3) + qc) / 2)
    pair = 2 + 2 * lsum(1 + (1 + dq) / 2, qc / 2)
    t['col'] = pair + lsum(s, 0) - 512
    t['mul'] = pair + s - 18 * LQ
    p = degree(n)
    g = lsum(p / 2, (log2((f + 4) * (n + 1) + 2) + s - 512) / 2)
    t['deg'] = lsum(2 * lsum(log2(16 / 3) + g + dq / 2,
                             1 + (log2(f + 7) + qc + lsum(p, log2(n + 2) + s - 512)) / 2), 2 * j - 513)
    t['xlot'] = lsum(1 + (dq + nl - 256) / 2, 2 + (dq - 384) / 2,
                     log2(6 * pi) + (log2(3) + s + a - 512) / 2 + lsum(dq / 2, qc), 1 + (s + u + big_l - 384) / 2)
    elot = log2(3) + qc + nl - 256
    t['xlock'] = lsum(1 + (dq - FIELD) / 2, (q - FIELD) / 2)
    elock = lsum(1 + qc - FIELD, xi - 256)
    z = u + lsum(-168, log2(1.004) + lsum(-219, log2(2.0 ** big_l + 1) + 1 + (s - 512) / 2))
    t['z'] = z
    link = lsum(log2(3) + j + xi - 512, 1 + xi - 256, ln + qr - 256)
    t['one'] = lsum(t['col'], t['mul'], t['deg'], link, 2 * lsum(lsum(z, elot, elock) / 2, t['xlot'], t['xlock']))
    nct = j + ln

    def two(kem, ots, kappa):
        y = 2 * lsum(lsum(kappa + z, elot, elock, lsum(2 + qc, ln + qr) - 256) / 2, t['xlot'], t['xlock'],
                     2 + (dq - 256) / 2, 2 + (dq + nct - 256) / 2, log2(weak(d)) + kem / 2)
        inner = lsum(y, 1 + kem, nct + lsum(xi, nct) - 256, ots, t['deg'], log2(6) + qc + j - 512)
        return lsum(t['col'], t['mul'], 2 * lsum(inner / 2, 1 + (log2(3) + dq + j - 512) / 2))
    t['two'] = two(-1000, -1000, history(n))
    # the same bounds with ML-KEM, one-time keys and identity keys priced by a search for 32 bytes, once for each use
    search = 2 + dq - 256
    t['one$'] = lsum(t['one'], nct + search, j + search, nid + search)
    t['two$'] = lsum(two(nct + search, j + search, history(n)), nid + search)
    return t


def void(d, key, **kw):
    """log2 of the number of queries at which the terms pass 1, rounded down to a tenth."""
    tenths = 10 * max(d, 64)
    while terms((tenths + 1) / 10, d, **kw)[key] < 0:
        tenths += 1
    return tenths / 10


def part4():
    print('log2 of the terms at Q = 2^128, Q_c = 2^80, Q_r = 2^64, n_id = 2^10, J = U N; terms rounded up, crossing points down')
    for n, u, big_l in ((25, 20, 10), (100, 22, 8), (128, 22, 8)):
        for d in (40, 64):
            kw = dict(n=n, u=u, big_l=big_l)
            t = terms(128, d, **kw)
            print(f"N = {n}, U = 2^{u}, D = 2^{d}: col {up(t['col'])} mul {up(t['mul'])} deg {up(t['deg'])} "
                  f"x_lot^2 {up(2 * t['xlot'])} x_lock^2 {up(2 * t['xlock'])} Z {up(t['z'])}")
            for k, label in (('one', 'Theorem 1'), ('two', 'Theorem 2')):
                print(f"    {label}: {up(t[k])}; with searches for the two standards {up(t[k + '$'])}, "
                      f"passes 1 at {void(d, k + '$', **kw):.1f}")
            assert t['one'] - 2 * t['xlock'] < 0.2, 'the search on the locks leads Theorem 1'
    print('the search among challenges, D Q 2^-225, times (L + 1) U = 2^30 passes 1 at depth 2^40 at Q = 2^' + f'{225 - 70}'
          + ', with the factor of history at ' + ', '.join(f'2^{155 - history(n):.1f} for N = {n}' for n in (25, 100, 128)))


P = 10007


class Span:
    """A space of linear forms over the integers modulo P, in echelon form."""

    def __init__(self):
        self.rows = {}

    def reduce(self, v):
        v = list(v)
        for c, row in self.rows.items():
            if v[c]:
                g = v[c]
                v = [(x - g * y) % P for x, y in zip(v, row)]
        return v

    def add(self, v):
        v = self.reduce(v)
        c = next((i for i, x in enumerate(v) if x), None)
        if c is not None:
            inv = pow(v[c], -1, P)
            v = [x * inv % P for x in v]
            for k, row in self.rows.items():
                if row[c]:
                    g = row[c]
                    self.rows[k] = [(x - g * y) % P for x, y in zip(row, v)]
            self.rows[c] = v

    def holds(self, v):
        return not any(self.reduce(v))


def play(n, acts, mult):
    """acts is a list of ('vote', party, digest) and ('corrupt', party). mult gives the multipliers of each digest.

    Returns (early, late): some key of a digest that becomes full is determined before that time; some key of it is still
    free once it is full. With one polynomial (empty multipliers) this is the second lock.
    """
    f = (n - 1) // 3
    t = n - f
    polys, dx, dy = 1 + len(mult[0]), n - f, f + 1

    def form(alpha, x, y):
        return [c * pow(x, a, P) * pow(y, b, P) % P for c in alpha for a in range(dx) for b in range(dy)]

    def unit(k):
        return [int(k == m) for m in range(polys)]

    span, bad, voted = Span(), set(), {}
    for act in acts:
        after = {act[1]: act[2]} if act[0] == 'vote' else {}
        full = next((d for d in range(len(mult))
                     if len(bad | {i for i, e in (voted | after).items() if e == d} | (set() if after else {act[1]})) >= t), None)
        if full is not None:                      # the span only grows, so the last moment decides
            early = any(span.holds(form((1,) + mult[full], 0, i)) for i in range(1, n + 1) if i not in bad)
        if act[0] == 'vote':
            voted[act[1]] = act[2]
            for y in range(dy):
                span.add(form((1,) + mult[act[2]], act[1], y))
        else:
            bad.add(act[1])
            for k in range(polys):
                for y in range(dy):
                    span.add(form(unit(k), act[1], y))
                for x in range(dx):
                    span.add(form(unit(k), x, act[1]))
        if full is not None:
            return early, not all(span.holds(form((1,) + mult[full], 0, i)) for i in range(1, n + 1))
    return False, False


def schedules(n, digests, corrupt, count, r):
    """Random orders in which each party votes at most once, before its corruption, and digest 0 can become full."""
    f = (n - 1) // 3
    for _ in range(count):
        parties = list(range(1, n + 1))
        r.shuffle(parties)
        bad = parties[:corrupt]
        acts = [('corrupt', i) for i in bad]
        acts += [('vote', i, 0) for i in parties[corrupt:n - f]]
        acts += [('vote', i, r.randrange(1, digests) if digests > 1 else 0) for i in parties[n - f:] + bad]
        r.shuffle(acts)
        seen, out = set(), []
        for act in acts:
            if act[0] == 'corrupt':
                seen.add(act[1])
            if act[0] == 'corrupt' or act[1] not in seen:
                out.append(act)
        yield out


def part5():
    r = random.Random(5)
    line = [(3, 5), (4, 7), (5, 9), (6, 11)]          # four digests whose multipliers lie on one line
    every = []
    for order in permutations([1, 2, 3, 4]):
        for votes in product(range(3), repeat=4):
            for bad, when in product(range(1, 5), range(5)):
                acts = [('vote', i, votes[i - 1]) for i in order]
                acts = acts[:when] + [('corrupt', bad)] + [x for x in acts[when:] if x[1] != bad]
                every.append(play(4, acts, line))
    print(f'N = 4, all {len(every)} orders: opened early {sum(e for e, _ in every)}, shut when full {sum(l for _, l in every)}')
    assert not any(e or l for e, l in every)
    for n, count in ((7, 120), (10, 12)):
        f = (n - 1) // 3
        first = [play(n, acts, line) for k in range(f + 1) for acts in schedules(n, 4, k, count, r)]
        second = [play(n, acts, [()]) for k in range(f + 1) for acts in schedules(n, 1, k, count, r)]
        equal = [play(n, acts, [line[0]] * 4)[0] for acts in schedules(n, 4, f, count, r)]
        bare = [play(n, acts, [()] * 4)[0] for acts in schedules(n, 4, f, count, r)]
        more = [play(n, acts, line)[0] for acts in schedules(n, 4, f + 1, count, r)]
        print(f'N = {n}: {len(first)} runs of the first lock and {len(second)} of the second, opened early '
              f'{sum(e for e, _ in first + second)}, shut when full {sum(l for _, l in first + second)}; controls that open '
              f'early: equal multipliers {any(equal)}, none {any(bare)}, f + 1 corrupt {any(more)}')
        assert not any(e or l for e, l in first + second) and any(equal) and any(bare) and any(more)


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
    part5()
