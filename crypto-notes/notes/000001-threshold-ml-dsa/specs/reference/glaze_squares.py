#!/usr/bin/env python3
"""Glaze on a pool of squares: a second program, written from specs/glaze-squares.md.

Run: python3 glaze_squares.py VECTORS   forms each line, tests the value of each coin against its bits, and runs controls.
It exits 0 if all lines agree and all controls fail. It takes the task by kinds as given and forms the two other tasks.
One party holds all slots, so the root of a^2 below P/2 is the smaller of a and P - a.
"""
import hashlib, itertools, re, sys
import numpy as np
from glaze_joined import D, HERE, P, TABLE, Refused, le, need, num, string, vectors

W, LN2, FAR = 16384, 3 * 2**37, 9123456789012
CROSSES = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3)); COUNT = {4: 5, 3: 3, 2: 1}
TEXTS = (open(HERE + '/../../code/calc/variants/comb-128.txt').read(),
         open(HERE + '/../../proofs/glaze-lean.md').read().split('*A comb of 64 points.*')[1].split('```')[1])
COMB = {len(c): c for c in ([int(v) for v in re.findall(r'\d+', t)] for t in TEXTS)}
LAMBDA = [[7 + p * p + 11 * j * (p + 1) for j in range(4)] for p in range(4)]
up = lambda a, b: -(-a // b)
ones = lambda l: sum(bin(i).count('1') for i in range(l))

# ---- sections 2 and 3
def sizes(q, n, points, shape):
    """Gives the counts of masks, slots of a coin, ciphertexts and pairs."""
    xc, xl, xh, xt, g4, g3, g2 = shape; h = up(n, 2); need(4 <= n <= 23 and points in COMB, 'row'); need({xc, xl, xh, xt} <= {0, 1}, 'flags')
    m = (ones(h) + ones(n - h) if xt else n - 2 - 2 * xc) + 1 + 4 - 3 * xl + (11 - 5 * xh if points == 128 else 4 - 3 * xh) + 7
    v = n + points.bit_length() - 1 + m + 1; nc = max(up(4 * q * v, W), 4 * g4 + 3 * g3 + 2 * g2)
    return m, v, nc, nc + 5 * g4 + 3 * g3 + g2
def choose(q, n, points, T, xt):
    c, bt, best = 4 * q, 40 + (15 * T).bit_length(), None
    for xc, xl, xh, g4, g3 in itertools.product(range(2 - xt), (0, 1), (0, 1), range(45), range(59)):
        u4, u3, u2 = c * xh * (points == 128), c * xl + c * xh * (points == 64), 2 * c * xc
        left = W * g4 - u4 - max(u3 - W * g3, 0)
        if left < 0: continue
        shape = (xc, xl, xh, xt, g4, g3, up(max(u2 - max(W * g3 - u3, 0) - 2 * left, 0), W)); m, _, nc, np_ = sizes(q, n, points, shape)
        cost = 2 * (233472 * nc + 2048 * bt * np_) + 11 * c * (m + 1)
        if nc <= 176 and np_ <= 192 and (best is None or cost < best[0]): best = cost, shape
    need(best, 'no shape'); return best[1]
def layout(q, n, points, shape):
    """Gives the pairs, and for each coin the places of its sources, its masks and its plain value."""
    xc, xl, xh, xt, g4, g3, g2 = shape; m, v, nc, np_ = sizes(q, n, points, shape); d, h = points.bit_length() - 1, up(n, 2)
    need(xc * xt == 0 and nc <= 176 and np_ <= 192, 'caps')
    first = {4: range(0, 4 * g4, 4), 3: range(4 * g4, 4 * g4 + 3 * g3, 3), 2: range(4 * g4 + 3 * g3, 4 * g4 + 3 * g3 + 2 * g2, 2)}
    pairs = [(j, j) for j in range(nc)] + [(f + a, f + b) for s in (4, 3, 2) for f in first[s] for a, b in CROSSES[:COUNT[s]]]
    slots = {s: (W * f + i for f in first[s] for i in range(W)) for s in first}
    slots['two in four'] = (x for at in slots[4] for x in ((at, at + 2 * W), (at + W, at + 3 * W)))
    where = np.full((4 * q, v), -1)
    for unit in [range(n + 3, n + d)] * xh + [range(n, n + 3)] * xl + [(0, 1), (h, h + 1)] * xc:
        for k in range(4 * q):
            for s in {4: [4], 3: [3, 4], 2: [2, 3, 'two in four']}[len(unit)]:
                if (at := next(slots[s], None)) is not None: break
            need(at is not None, 'a unit finds no place')
            where[k, list(unit)] = at if s == 'two in four' else [at + W * e for e in range(len(unit))]
    where[where < 0] = np.setdiff1d(np.arange(W * nc), where)[:(where < 0).sum()]
    B = np.zeros((nc, nc), dtype=int)
    for a, b in pairs: B[a, b] += 1; B[b, a] += 1
    need(len(pairs) == np_ and (B @ B).sum(1).max() <= 23, 'the norm'); return pairs, where

# ---- section 4
def hat(f): return [sum((-1)**bin(S ^ U).count('1') * f[U] for U in range(len(f)) if U & S == U) % P for S in range(len(f))]
def program(n, points, shape, pairs, where, value, fault=''):
    """Runs all coins at once on the slots value[k, i] at the places where[k, i]. Gives all opened values, the coins and the bits."""
    xc, xl, xh, xt = shape[:4]; d, h = points.bit_length() - 1, up(n, 2); wide = points == 128; half, quarter = pow(2, -1, P), pow(4, -1, P)
    a = value[:, :n + d]; need((a != 0).all(), 'a square is zero'); over = np.vectorize(lambda x: pow(min(x, P - x), -1, P), otypes='O')(a)
    s = a * over % P
    if fault == 'root': s[:, n - 1] = a[:, n - 1] * over[:, n - 2] % P
    bit = (1 + s) * half % P; opened = [(a * a % P).ravel()[np.argsort(where[:, :n + d].ravel())]]; used, now = [n + d], []
    def times(x, y, x2, y2):
        r = value[:, used[0]]; used[0] += 1; t = (x + y - r) % P; now.append(t); return (t * t + 2 * t * r + r * r - x2 - y2) * half % P
    both = lambda x, y: times(x, y, x, y)
    def cross(i, j):
        need((where[:, i] % W == where[:, j] % W).all() and set(zip(where[:, i] // W, where[:, j] // W)) <= set(pairs), 'no pair holds the product')
        return (1 + s[:, i] + s[:, j] + a[:, i] * a[:, j] % P * over[:, i] * over[:, i if fault == 'cross' else j]) * quarter % P
    halves = [[bit[:, i] for i in range(h)], [bit[:, i] for i in range(h, n)]]
    M, N = ({0: 1 + 0 * bit[:, 0], **{1 << e: bit[:, at + e] for e in range(k)}} for at, k in ((n, 3), (n + 3, d - 3)))  # N is M'
    ends = lambda S: ((S & -S).bit_length() - 1, S.bit_length() - 1)  # the two bits of a pair
    if xc: halves[0][1], halves[1][1] = cross(0, 1), cross(h, h + 1)
    for S in (3, 5, 6) * xl: M[S] = cross(*(n + e for e in ends(S)))
    for S in (3, 5, 6, 9, 10)[:3 + 2 * wide] * xh: N[S] = cross(*(n + 3 + e for e in ends(S)))
    Rc = 1 + (h - 1).bit_length() if xt else h - xc; g = [i * LN2 for i in range(n - h)] + [FAR - h * LN2]; out = {}
    c = list(zip(*(hat(COMB[points][8 * j:8 * j + 8]) for j in range(points // 8))))  # c[I][h]
    F = lambda I, power: sum(w * N[S] for S, w in enumerate(hat([v**power for v in c[I]]))) % P
    G = lambda power: sum((g[i + 1]**power - g[i]**power) * x for i, x in enumerate(halves[1])) % P
    def line(number, r):
        if number == 1:
            for x in halves:
                old = list(x)
                for i in range(1, len(x)):
                    if not xt and i == r + xc: x[i] = both(old[i - 1], old[i])
                    if xt and i >> r - 1 & 1: x[i] = both(old[(i >> r - 1 << r - 1) - 1 - (fault == 'partner' and r > 1)], old[i])
        if number == 2 and r == Rc: out['join'] = times(halves[0][-1], G(1), halves[0][-1], G(1 if fault == 'G' else 2))
        if number == 3 and r == 1 and not xl: M.update({S: both(*(M[1 << e] for e in ends(S))) for S in (3, 5, 6)})
        if number == 4 and r == 2 - xl: M[7] = both(M[3], M[4])
        if number == 5 and r == 1: N.update({S: both(*(N[1 << e] for e in ends(S))) for S in (3, 5, 6, 9, 10, 12)[:3 + 3 * wide] if S not in N})
        if number == 6 and r == 2 - xh: N.update({x | y: both(N[x], N[y]) for x, y in ((4, 3), (8, 3), (8, 5), (8, 6), (5, 10))[:1 + 4 * wide]})
        if number == 7 and r == 3 - xl * xh: out.update({I: times(M[I], F(I, 1), M[I], F(I, 1 if fault == 'F' else 2)) for I in range(1, 8)})
    for r in range(1, max(Rc, 3 - xl * xh) + 1):
        for number in (1, 2, 3, 6, 5, 4, 7) if fault == 'order' else range(1, 8): line(number, r)
        opened.append(np.array(now).T.ravel()); now.clear()
    need(used[0] == value.shape[1] - 1, 'the count of masks'); E = (LN2 * sum(halves[0]) + F(0, 1) + sum(out.values())) % P
    link = E.reshape(-1, 4) @ np.array(LAMBDA, dtype=object) - (-1 if fault == 'sign' else 1) * value[:, -1].reshape(-1, 4)  # the slot holds -mu
    return np.concatenate(opened + [link.ravel() % P]), E, bit
def true(n, points, E, bit):
    K = [next((i for i in range(n) if b[i] == 0), n) for b in bit]; J = [sum(v << e for e, v in enumerate(b[n:])) for b in bit]
    return all(e == ((FAR if k == n else k * LN2) + COMB[points][j]) % P for e, k, j in zip(E, K, J))
named = lambda where: ((where.astype(object) + 2**20)**5 + 3) % P
def chosen(n, points, shape, fault=''):
    """All bit strings of the chain, then all pairs of a count and an index, on sources of unlike sizes."""
    bits = [(x, x % points) for x in range(2**n)] + [(2**k - 1, j) for k in range(n + 1) for j in range(points)]
    pairs, where = layout(len(bits) // 4, n, points, shape); value = named(where); d = points.bit_length() - 1
    want = [[(x | j << n) >> i & 1 for i in range(n + d)] for x, j in bits]; size = lambda k, i: 3 + k * (n + d) + i
    value[:, :n + d] = [[size(k, i) if b else P - size(k, i) for i, b in enumerate(row)] for k, row in enumerate(want)]
    _, E, bit = program(n, points, shape, pairs, where, value, fault)
    return bit.tolist() == want and true(n, points, E, bit)

# ---- section 1
def task(kinds, shape):
    parts = []
    while kinds: k = 1 + kinds[0]; end = k + int.from_bytes(kinds[1:k], 'big') // 8; parts.append(kinds[k:end]); kinds = kinds[end:]
    return b''.join(map(string, [b'glaze/sq', *parts[1:-1], D('squares-task', parts[-1], bytes(shape))]))

def main(path):
    V = vectors(path); seen, bad = set(), []
    dg = lambda v: hashlib.shake_256(b''.join(le(int(x), 8) for x in v)).hexdigest(32)
    def say(name, ok): print('pass' if ok else 'FAIL', name, flush=True); bad.extend([] if ok else [name])
    def line(name, value): seen.add(name); say(name, V.get(name) == value)
    def form(q, n, points, shape, fault=''):
        pairs, where = layout(q, n, points, shape); opened, E, bit = program(n, points, shape, pairs, where, named(where), fault)
        m, _, nc, np_ = sizes(q, n, points, shape)
        return {'sizes': f'{nc} {np_} {m}', 'pairs': dg(sum(pairs, ())), 'places': dg(where.ravel()), 'squares, openings and links': dg(opened),
                'coins': dg(E)}, true(n, points, E, bit)
    inputs = lambda head: [[int(v) for v in re.findall(r'\d+', name)] for name in V if name.startswith(head)]  # the names hold the inputs
    for q, n, points, T, xt in inputs('shape for'):
        line(f'shape for {q} quartets, chain {n}, {points} points, {T} signers, tree {xt}', bytes(choose(q, n, points, T, xt)).hex())
    runs = [(q, n, points, tuple(shape)) for q, n, points, *shape in inputs('sizes of')]
    say('the file has 15 shapes and 15 runs', len(inputs('shape for')) == len(runs) == 15)
    title = lambda q, n, points, shape: f'{q} {n} {points} {list(shape)}'
    for run in runs:
        made, ok = form(*run); say('each coin follows from its bits, ' + title(*run), ok)
        for part, value in made.items(): line(f'{part} of {title(*run)}', value)
    name = 'task of one block at row 207, '; seen.add(name + 'Kinds'); kinds = bytes.fromhex(V[name + 'Kinds']); size, (n, Kb, points) = TABLE[207][6], TABLE[207][15:18]
    for xt, family in enumerate(('Squares', 'Tree')): line(name + family, task(kinds, choose(up(Kb, 4), n, points, size, xt)).hex())
    seen.add('task of 8192 blocks, Kinds'); large = bytes.fromhex(V['task of 8192 blocks, Kinds'])
    line('task of 8192 blocks, Squares', hashlib.shake_256(task(large, choose(up(8192 * Kb, 4), n, points, size, 0))).hexdigest(32))
    flags = [f + (xt,) for xt in (0, 1) for f in itertools.product(range(2 - xt), (0, 1), (0, 1))]
    for f, (n, points, groups) in itertools.product(flags, ((4, 64, (1, 1, 1)), (9, 128, (1, 1, 0)), (10, 64, (1, 0, 0)))):
        say(f'all strings and all pairs, chain {n}, {points} points, shape {list(f + groups)}', chosen(n, points, f + groups))
    # Controls. A fault names the lines that must differ, and the other lines must agree. A changed flag keeps the pairs, and may keep the coins.
    both = {'squares, openings and links', 'coins'}
    for fault, run, differ in (('order', runs[0], {'squares, openings and links'}), ('sign', runs[0], {'squares, openings and links'}),
                               ('G', runs[0], both), ('F', runs[2], both), ('partner', runs[3], both)):
        made, _ = form(*run, fault); say(f'control, {fault}', {p for p in made if made[p] != V[f'{p} of {title(*run)}']} == differ)
    for fault, xt in (('G', 0), ('F', 0), ('partner', 1)): say(f'control, {fault}, on chosen bits', not chosen(9, 128, (0, 0, 0, xt, 0, 0, 0), fault))
    for fault in ('root', 'cross'): say(f'control, {fault} of another source, on chosen bits', not chosen(9, 128, (1, 1, 1, 0, 1, 1, 0), fault))
    for at in range(4):
        q, n, points, shape = runs[4]; made, _ = form(q, n, points, shape[:at] + (1,) + shape[at + 1:])
        say(f'control, flag {at}', {p for p in made if made[p] == V[f'{p} of {title(*runs[4])}']} - {'coins'} == {'pairs'})
    say('control, shape in the task', task(kinds, (0, 0, 0, 0, 0, 0, 1)).hex() != V[name + 'Squares'])
    for what, why, *x in (('a unit of four with no group of four', 'a unit finds no place', 2, 9, 128, (0, 0, 1, 0, 0, 2, 0)), ('a chain of 24', 'row', 2, 24, 64, (0,) * 7), ('a flag of 2', 'flags', 2, 9, 64, (0, 0, 0, 2, 0, 0, 0)),
                          ('177 ciphertexts', 'caps', 24859, 4, 64, (0,) * 7), ('198 pairs', 'caps', 2, 9, 64, (0, 0, 0, 0, 22, 0, 0)), ('100,000 groups', 'caps', 2, 9, 64, (0, 0, 0, 0, 100000, 0, 0))):
        try: layout(*x); say('control, ' + what, False)
        except Refused as e: say('control, ' + what, str(e) == why)
    say('no line is left over', set(V) == seen); print(len(bad), 'failed'); return int(bool(bad))

if __name__ == '__main__': sys.exit(main(sys.argv[1]))
