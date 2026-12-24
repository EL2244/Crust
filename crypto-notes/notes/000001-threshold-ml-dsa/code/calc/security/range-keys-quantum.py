"""Range keys against quantum queries: the small terms of proofs/range-keys-quantum.md, and a linear model of one dealing.

Run: python3 range-keys-quantum.py

Part 1 evaluates the terms of Theorems 1 and 2. Part 2 checks the inequalities by which terms are merged. Part 3 checks the
premise of the step on openings in a linear model over a small field: each seed and each opening at a closed address stays
outside the span of all that leaves, also when two branches sort the lots differently. Part 4 checks on short keys that a
table of tag keys by rank renames the oracle exactly, and that one key for each pair of places does not. Each check has a
control that fails.
"""
from functools import lru_cache
from itertools import product
from math import ceil, comb, cosh, log, log2, pi, sinh, sqrt
import random

Q17 = 17 * log2(8380417)


def lsum(*xs):
    """log2 of a sum of powers of two."""
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


@lru_cache(None)
def weak(d):
    """The constant of weak tests at depth 2^d."""
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def terms(q, d, n, u, nd=0.0, nid=10.0, qc=80.0, qr=64.0, big_l=10.0):
    """Arguments and results are log2, apart from the number n of parties."""
    ln = log2(n)
    j = u + ln
    s = lsum(q, qc)
    t = {}
    xi = 2 * lsum(1 + (d + q) / 2, (log2(3) + qc) / 2)
    t['xi'] = xi
    t['col'] = 2 + 2 * lsum(1 + (1 + d + q) / 2, qc / 2) + lsum(s, 0) - 512
    t['seed'] = log2(3) + j + xi - 512
    t['last'] = nid + xi - 256
    t['key'] = nd + lsum(u, 0) + xi - 256
    t['tags'] = ln + qr - 256
    pad = log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + q) / 2, qc)
    t['x'] = lsum(2 + (d + q + nd - Q17) / 2, pad)
    t['e'] = log2(6) + qc + nd - Q17
    w = big_l - 2262
    t['set'] = lsum((s + w) / 2, log2(3) + s + w)
    za = u + log2(1.004) + t['set']
    zb = lsum(lsum((s + u + w) / 2, log2(3) + s + u + w), u - 190)
    root = lambda z: 2 * lsum(lsum(z, t['e']) / 2, t['x'])
    t['one'] = lsum(t['col'], t['seed'], t['key'], t['tags'], root(zb))
    nct = j + ln + nd
    t['nct'] = nct
    t['xa'] = lsum(1 + (d + q + nd - 256) / 2, 1 + (d + q + nd + u - 256) / 2)
    t['ea'] = 1 + qc + nd + lsum(u, 0) - 256
    t['xk'] = 2 + (d + q + nct - 256) / 2
    t['ek'] = nct + lsum(xi, nct) - 256
    xs = 1 + (log2(3) + d + q + j - 512) / 2
    es = log2(6) + qc + j - 512

    def later(kem, rest):
        y = 2 * lsum(lsum(za, t['e'], t['ea'], t['tags']) / 2, t['x'], t['xa'], t['xk'], log2(weak(d)) + kem / 2)
        return lsum(t['col'], t['last'], 2 * lsum(lsum(y, t['ek'], 1 + kem, rest, es) / 2, xs))
    t['two'] = later(-1000, -1000)
    # the same bounds with ML-KEM, one-time keys and identity keys priced by a search for 32 bytes, once for each use
    search = 2 + d + q - 256
    t['one$'] = lsum(t['one'], nct + search, j + search, nid + search)
    t['two$'] = lsum(later(nct + search, j + search), nid + search)
    return t


def void(d, key, **kw):
    """log2 of the number of queries at which the terms pass 1, rounded down to a tenth."""
    tenths = 10 * max(d, 64)
    while terms((tenths + 1) / 10, d, **kw)[key] < 0:
        tenths += 1
    return tenths / 10


def up(x):
    """Rounded up to a tenth."""
    return ceil(10 * x - 1e-9) / 10


def part1():
    print(f'log2 q^17 = {Q17:.2f}')
    assert Q17 > 390
    print('log2 of the terms at Q = 2^128, Q_c = 2^80, Q_r = 2^64, n_id = 2^10; terms rounded up, crossing points down')
    rows = [('one key of 25', 25, 0, 0), ('2^20 keys of 25', 25, 20, 0), ('2^20 keys of 100', 100, 20, 0)]
    for name, n, u, nd in rows:
        for d in (40, 64):
            kw = dict(n=n, u=u, nd=nd)
            t = terms(128, d, **kw)
            print(f"{name:28s} D=2^{d}: col {up(t['col'])} seed {up(t['seed'])} last {up(t['last'])} key {up(t['key'])} "
                  f"tags {up(t['tags'])} x^2 {up(2 * t['x'])} e {up(t['e'])} set {up(t['set'])} N_ct {up(t['nct'])}")
            for k, label in (('one', 'Theorem 1'), ('two', 'Theorem 2')):
                if k == 'one' and nd:
                    continue
                print(f"    {label}: {up(t[k])}, passes 1 at {void(d, k, **kw):.1f}; with searches for the two standards "
                      f"{up(t[k + '$'])}, passes 1 at {void(d, k + '$', **kw):.1f}")
            if not nd:
                assert abs(t['one'] - t['key']) < 0.1, 'the search for a key leads Theorem 1'
            assert t['key'] <= t['nct'] + 2 + d + 128 - 256, 'tag keys cost less than a search among the slots'
    for d in (40, 64):
        c = weak(d)
        print(f'weak tests at depth 2^{d}: c = {c:.2f}, log2(c^2 + 2) = {log2(c * c + 2):.1f}')
    assert abs(weak(32) - 11.26) < 0.01
    print('with the session in the input of a tag, the term for keys is '
          + ', '.join(f"{terms(128, d, 25, 0)['key']:.1f} at D = 2^{d}" for d in (40, 64)))
    lam = (log(1 + 2.0 ** -40) * 2.0 ** -37 + 2 * 2.0 ** -100.4) * 2.0 ** 13 * 2.0 ** 40
    print(f'log2(ln Lambda) at U = 2^40, L < 2^13: {log2(lam):.1f}')
    assert lam < 2.0 ** -23
    print('progress, 4 D Q times the rate at D Q = 2^168: degree test '
          f'{170 + 8 * log2(2 / 8380417):.1f}, failing keys at 25 parties {170 + log2(25 * 8) - 174.8:.1f}')
    print('the search among challenges, D Q 2^-225, passes 1 at depth 2^40 at Q = 2^' + f'{225 - 40}, and 2^20 times it at 2^{225 - 60}')
    print(f'chosen coins over J one-time keys, 2^20 keys of 25, depth 2^40: {up(1 + log2(25) + 20 + terms(128, 40, 25, 20)["xi"] - 256)}')
    print('guesses with history: ' + ', '.join(
        f'{n}: {log2(min(comb(n, (n - 1) // 3), ((n - 1) // 3 + 1) * comb((n - 1) // 3 + 3, 3))):.1f}' for n in (25, 100)))


def part2():
    r = random.Random(2)
    good = [0] * 4
    bad = [0] * 4
    for _ in range(20000):
        a, b, x, z, e = (10 ** r.uniform(-3, 3) for _ in range(5))
        # (a + sqrt2 b)^2 + b^2 <= (a + sqrt3 b)^2: classical calls, equal strings and one more such count fit under Xi
        good[0] += (a + sqrt(2) * b) ** 2 + b * b <= (a + sqrt(3) * b) ** 2 * (1 + 1e-12)
        bad[0] += (a + sqrt(2) * b) ** 2 + b * b <= (a + 1.6 * b) ** 2
        # a search for zeros fits under one more unit of s
        good[1] += (a + b) ** 2 <= 4 * (sqrt(2) * a + b) ** 2
        bad[1] += (a + b) ** 2 <= (a / 2 + b) ** 2
        # root steps join
        good[2] += sqrt((sqrt(z) + x) ** 2 + e) <= (sqrt(z + e) + x) * (1 + 1e-12)
        bad[2] += sqrt((sqrt(z) + x) ** 2 + e) <= sqrt(z + e) + x / 2
        # a term outside the root may move under it
        good[3] += (sqrt(z) + x) ** 2 + e <= (sqrt(z + e) + x) ** 2 * (1 + 1e-12)
        bad[3] += (sqrt(z) + x) ** 2 + e <= (sqrt(z + e / 2) + x) ** 2
    print(f'merges hold in {good} of 20000 cases; the controls hold in {bad}')
    assert good == [20000] * 4 and all(v < 20000 for v in bad)


P = 97


def rank(rows):
    rows = [list(v) for v in rows]
    k = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(k, len(rows)) if rows[i][c] % P), None)
        if p is None:
            continue
        rows[k], rows[p] = rows[p], rows[k]
        inv = pow(rows[k][c], -1, P)
        rows[k] = [v * inv % P for v in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][c]:
                g = rows[i][c]
                rows[i] = [(v - g * w) % P for v, w in zip(rows[i], rows[k])]
        k += 1
    return k


def lagrange(base, x):
    out = []
    for a in base:
        v = 1
        for b in base:
            if b != a:
                v = v * (x - b) * pow(a - b, -1, P) % P
        out.append(v)
    return out


def hidden(n, corrupt, first, masks=True, forget=False, seed=0):
    """One honest dealer at place 1, five lots of (2 seed values, 2 opening values, 3 values of x1) and two scores.

    Unknowns are the row and the streams of all places. Branch 1 has the spares 0 and 1, the key lot 2 and the nonce lot 3.
    Branch 2 has the spares 1 and 3, and opens nothing more. In the first pass a program reads the
    openings and vectors of all lots, and the closed seeds must be free together. In the second pass it reads those of opened
    lots, and the closed seeds and openings, with the vector of the lot that never serves, must be free together.
    """
    r = random.Random(seed)
    f = (n - 1) // 3
    lots, sd, op, x1, tests = 5, 2, 2, 3, 2
    lot = sd + op + x1
    width = lots * lot + tests
    total = width * (n + 1)                       # the row, then one stream for each place
    base = [0] + [(1 + k - 1) % n + 1 for k in range(1, f + 1)]

    def unit(block, k):
        v = [0] * total
        v[block * width + k] = 1
        return v

    def point(l, k):
        v = [0] * total
        for a, c in zip(base, lagrange(base, l)):
            v[a * width + k] = c
        return v

    def mix(pairs):
        v = [0] * total
        for c, w in pairs:
            for i, y in enumerate(w):
                if y:
                    v[i] = (v[i] + c * y) % P
        return v

    view = []
    for l in range(2, n + 1):
        for k in range(width):
            if l in corrupt:
                view.append(unit(l, k))           # the stream
            if l not in base:
                view.append(mix([(1, point(l, k)), (-1, unit(l, k))]))   # the item
    for t in range(tests):                        # scores at the base
        alpha = [r.randrange(P) for _ in range(lots)]
        beta = [r.randrange(P) for _ in range(lot)]
        for b in base:
            pairs = [(alpha[a] * beta[k], point(b, a * lot + k)) for a in range(lots) for k in range(lot)]
            if masks:
                pairs.append((1, point(b, lots * lot + t)))
            view.append(mix(pairs))
    open_seed, open_op = set(), set()
    for spares in ([0, 1], [1, 3]):
        open_seed |= set(spares)
        open_op |= set(spares)
        for l in range(1, n + 1):
            view += [point(l, a * lot + k) for a in spares for k in range(sd)]
        for t in range(2):
            alpha = {a: r.randrange(P) for a in spares}
            beta = [r.randrange(P) for _ in range(lot)]
            for l in range(1, n + 1):
                view.append(mix([(alpha[a] * beta[k], point(l, a * lot + k)) for a in spares for k in range(sd, lot)]))
    for a in (2, 3):                              # openings of the key lot and of the nonce lot, then z
        open_op.add(a)
        view += [point(l, a * lot + sd + k) for l in range(1, n + 1) for k in range(op)]
    c = r.randrange(1, P)
    view += [mix([(1, point(l, 3 * lot + sd + op + k)), (c, point(l, 2 * lot + sd + op + k))])
             for l in range(1, n + 1) for k in range(x1)]
    for a in open_seed:                           # the oracle shows the draw of a spare
        view += [unit(0, a * lot + k) for k in range(lot)]
    for a in (range(lots) if first else open_op):  # what an unbounded program reads through the commitments
        view += [unit(0, a * lot + k) for k in range(sd, lot)]
    if forget:
        open_seed.discard(3)
    closed = [unit(0, a * lot + k) for a in range(lots) if a not in open_seed for k in range(sd)]
    if not first:
        closed += [unit(0, a * lot + k) for a in range(lots) if a not in open_op for k in range(sd, lot)]
    return rank(view + closed) == rank(view) + len(closed)


def part3():
    for n, first in product((4, 7), (True, False)):
        f = (n - 1) // 3
        sets = [set(range(2, 2 + f)), set(range(n - f + 1, n + 1)), set()]
        ok = all(hidden(n, c, first, seed=k) for k, c in enumerate(sets))
        more = hidden(n, set(range(2, 3 + f)), first)
        bare = hidden(n, sets[0], first, masks=False)
        late = hidden(n, sets[0], first, forget=True)
        print(f'N = {n}, pass {2 - first}: closed strings free beside f corrupt places: {ok}; controls: f + 1 places {more}, '
              f'no masks {bare}, a spare of the second branch left closed {late}')
        assert ok and not more and not bare and not late


def part4():
    """Keys of one bit, digests in {0, 1}, values of one bit, two sessions at one pair of places."""
    real, ranked, single = {}, {}, {}
    points = list(product(range(2), range(2)))
    for k1, k2 in product(range(2), range(2)):
        if k1 == k2:
            continue                              # the hit
        for g in product(range(2), repeat=4):
            table = dict(zip(points, g))
            key = (k1, k2, g, tuple(table[k, d] for k in (k1, k2) for d in range(2)))
            real[key] = real.get(key, 0) + 16
            for t in product(range(2), repeat=4):
                reads = {(1, 0): t[0], (1, 1): t[1], (2, 0): t[2], (2, 1): t[3]}
                show = tuple(reads[1, d] if k == k1 else reads[2, d] if k == k2 else table[k, d] for k, d in points)
                key = (k1, k2, show, t)
                ranked[key] = ranked.get(key, 0) + 1
                show = tuple(reads[1, d] if k == k1 else table[k, d] for k, d in points)
                key = (k1, k2, show, t)
                single[key] = single.get(key, 0) + 1
    print(f'keys by rank rename the oracle exactly: {ranked == real}; control with one key for the pair: {single == real}')
    assert ranked == real and single != real


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
