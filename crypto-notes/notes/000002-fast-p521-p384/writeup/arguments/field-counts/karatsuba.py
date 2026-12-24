#!/usr/bin/env python3
"""Operations of a P-521 multiplication with IFMA on eleven limbs in ring order, one element a lane, for zero to three levels of the transposed Karatsuba split.
Each form is run on random limbs and checked modulo p. A merge is a shift and an addition. Loads, stores, copies and constants at the start of a sum are free."""
import random

p, e = 2**521 - 1, [-(-521 * i // 11) for i in range(12)]
bit, w = {7 * i % 11: e[i] for i in range(11)}, {7 * i % 11: e[i + 1] - e[i] for i in range(11)}
value = lambda a: sum(a[f] << bit[f] for f in range(11)) % p
HEIGHT = {0: [0] * 11, 1: [1] * 5 + [0] * 6, 2: [4, 4, 2, 1, 1, 0, 1, 1, 0, 0, 0]}      # bias of the vector's limbs, in units of 2^48
add = lambda f, g, s=1: {i: c for i in {*f, *g} if (c := f.get(i, 0) + s * g.get(i, 0))}
key = lambda f: tuple(sorted(f.items()))


def circuit(wanted, rng, tries=10):
    """Additions and subtractions that make a set of sums of limbs: the best of several greedy runs, each taking a wanted sum from two at hand,
    or else the part of a wanted sum that brings most within reach. A sum is the integer with its coefficients as digits."""
    top = sum(32 * 64**i for i in range(11))
    within = lambda h, k: (k + top - h) & top == top
    def reach(have, todo):
        have, left = set(have), set(todo)
        while (r := {k for k in left if any(k - h in have or k + h in have for h in have)}): have |= r; left -= r
        return have, left
    def greedy():
        have, n = {64**i for i in range(11)}, 0
        todo = {sum(c * 64**i for i, c in f.items()) for f in wanted} - have
        while True:
            have, left = reach(have, todo); n += len(todo) - len(left); todo = left
            if not todo: return n
            pool = sorted(h for h in {a + b for a in have for b in have} - have if any(within(h, k) for k in todo))
            have.add(min(pool, key=lambda h: len(reach(have | {h}, todo)[1]) + 1.5 * rng.random())); n += 1
    return min(greedy() for _ in range(tries))


def run(levels, rng, matrix_cost={}):
    b = [rng.getrandbits(w[f]) for f in range(11)]
    v = [rng.getrandbits(w[f]) + (HEIGHT[min(levels, 2)][f] << 48) for f in range(11)]
    n = dict(madd=0, matrix=0, vector=0, sums=0, merge=0, carry=0); wanted, seen, widest = [], {}, [0]
    def op(kind, x): n[kind] += 1; return x
    def matrix(offsets, j):
        f = {}
        for o in offsets: f = add(f, {j + o: 1} if j + o >= 0 else {j + o + 11: 2})
        return f
    def entry(f): wanted.append(f); return sum(c * b[i] for i, c in f.items())
    def minus(x, y):                                                     # elements of the vector are (form, value); a difference is made once
        f = add(x[0], y[0], -1)
        if key(f) not in seen: seen[key(f)] = op("vector", (f, x[1] - y[1]))
        return seen[key(f)]
    def madd(acc, x, y):
        widest[0] = max(widest[0], x, abs(y)); assert levels > 2 or 0 <= x < 2**52 and 0 <= y < 2**52
        return [op("madd", acc[0] + x * y % 2**52), op("madd", acc[1] + (x * y >> 52))]
    both = lambda x, y, s=1: [op("sums", x[h] + s * y[h]) for h in (0, 1)]
    def on(base, offsets, vec):
        """base plus a Toeplitz block times vec; at the third level a block of 3 by 3 takes six limb products"""
        if levels == 3 and len(base) == len(vec) == 3:
            M = lambda *d: entry(matrix([o + j for o in offsets for j in d], 0))
            x = madd([0, 0], M(-1), minus(vec[1], vec[2])[1]); y = madd(x, M(0), minus(vec[0], vec[2])[1])
            z = madd(both([0, 0], x, -1), M(1), minus(vec[0], vec[1])[1])
            out = [both(base[0], y) if any(base[0]) else y, both(base[1], z) if any(base[1]) else z, both(both(base[2], y, -1), z, -1)]
            return [madd(out[i], M(i - 2, i - 1, i), vec[2 - i][1]) for i in range(3)]
        for j, x in enumerate(vec): base = [madd(a, entry(matrix(offsets, i - j)), x[1]) for i, a in enumerate(base)]
        return base
    u, zero = [({i: 1}, v[i]) for i in range(11)], lambda k: [[0, 0]] * k
    if levels == 0: c = on(zero(11), [0], u)
    else: d = [minus(u[i], u[i + 6]) for i in range(5)] + [u[5]]
    if levels == 1:
        s = on(zero(6), [0], d)
        c = on(s, [0, -6], u[6:]) + on([both([0, 0], x, -1) for x in s[:5]], [0, 6], u[:6])
    if levels >= 2:                                                      # nine blocks whose sums lie on top of one another
        f = on(zero(3), [0, -3], d[3:]); z = on(f, [0, 3], d[:3]); g = on(f, [0], [minus(d[i], d[i + 3]) for i in range(3)])
        o = on(g, [0, -6], [minus(u[6], u[9]), minus(u[7], u[10]), u[8]]); q = on(zero(3), [0, 6], [minus(u[i], u[i + 3]) for i in range(3)])
        qg = [both(x, y, -1) for x, y in zip(q, g)]
        c = (on(o, [0, -6, -3, -9], u[9:]) + on([both(x, y, -1) for x, y in zip(z, o)], [0, -6, 3, -3], u[6:9]) + on(qg, [0, 6, -3, 3], u[3:6]) +
             on([both([0, 0], both(x, y), -1) for x, y in zip(z[:2], qg)], [0, 6, 3, 9], u[:3]))
    up = lambda f: (f + 7) % 11
    col = {up(f): op("merge", c[up(f)][0] + op("merge", c[f][1] << 52 - w[f])) for f in range(11)}
    r = {up(f): op("carry", op("carry", col[up(f)] % 2**w[up(f)]) + op("carry", col[f] >> w[f])) for f in range(11)}
    assert value(r) == value(b) * value(v) % p
    if levels not in matrix_cost:                                        # at the third level only the number of different sums, a lower bound
        matrix_cost[levels] = circuit(wanted, random.Random(1)) if levels < 3 else len({key(f) for f in wanted if sum(f.values()) > 1})
    n["matrix"] = matrix_cost[levels]
    return n, widest[0].bit_length()


if __name__ == "__main__":
    rng = random.Random(1)
    print(f"{'levels':8}{'multiply-adds':>14}{'matrix':>8}{'vector':>8}{'sums':>6}{'merge':>7}{'carry':>7}{'operations':>12}{'widest factor, bits':>21}")
    for levels in range(4):
        runs = [run(levels, rng) for _ in range(200)]; n = runs[0][0]
        print(f"{levels:<8}{n['madd']:14}{n['matrix']:8}{n['vector']:8}{n['sums']:6}{n['merge']:7}{n['carry']:7}{sum(n.values()):12}{max(x for _, x in runs):21}")
    print("three levels: the count for the matrix operand leaves out all helpers")
