"""The engine of majority Moulin on small sizes: honest runs, planted errors, and moves against a form with one rule dropped.

Run, from code/calc/moulin: python3 majority-engine.py   (under a minute)

The steps follow specs/moulin-majority.md (sections 3, 4, 6 and 11) and specs/moulin-packed.md, on the real moduli and short
vectors. Stream values and pads are fresh random values. There are no keys, tags, echoes or rounding. All parties get the same
common replies, but for the lines on another sum. Coins lie in the base field, and at degree 4 in the lines on blinds. The
comparison runs on plain values. The packed check tests its weighed claim directly, with no fold and no second part,
and then Fit on both lists of Comb. The adversary holds the coordinator and the parties named bad. It reads their shares, streams and pads
and all messages, and a coin only once it is listed. Each line says what it counts.
"""
import random
from collections import Counter
from math import sqrt

from _majority_shamir import *
from _moulin import chain_variance

rng = random.Random(3)
ROOT3 = pow(7, (P - 1) // 3, P)
THIRD = pow(3, -1, (P - 1) // 3)


def root(y):
    """The square root below P/2, or None if y is no nonzero square."""
    if pow(y, (P - 1) // 2, P) != 1:
        return None
    odd = (P - 1) >> 17
    m, c, t, r = 17, pow(7, odd, P), pow(y, odd, P), pow(y, (odd + 1) // 2, P)
    while t != 1:
        i = next(i for i in range(1, m) if pow(t, 2**i, P) == 1)
        b = pow(c, 2 ** (m - i - 1), P)
        m, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return min(r, P - r)


def from_squares(squares, degree, c, share_of_c):
    """The polynomial of this degree whose square takes these values, with the sign that one known share gives, or None."""
    points = list(squares)[: 2 * degree + 1]
    sq = solve([[pow(i, e, P) for e in range(2 * degree + 1)] for i in points], [squares[i] for i in points], P)
    a = {degree: root(sq[-1])}
    if a[degree] is None:
        return None
    for k in range(degree - 1, -1, -1):
        a[k] = (sq[degree + k] - sum(a[i] * a[degree + k - i] for i in range(k + 1, degree))) * inv(2 * a[degree], P) % P
    value = lambda x: sum(v * pow(x, e, P) for e, v in a.items()) % P
    return value if value(c) == share_of_c else lambda x: -value(x) % P


def pads(group, bad=(), m=P):
    """Pads that sum to zero, and the part of each pad that the parties of bad know."""
    p, seen = {i: 0 for i in group}, {i: 0 for i in group}
    for i in group:
        for j in group:
            if i < j:
                s = rng.randrange(m)
                for part in (p, seen) if i in bad or j in bad else (p,):
                    part[i] += s
                    part[j] -= s
    return p, seen


def plan(dealers, receivers, degree, apart=False):
    """For each dealer, the receivers whose points are stream values, and those that get a message. Apart: no dealer receives."""
    inside = set(dealers) <= set(receivers) and not apart
    ring, out = dealers if inside else receivers, {}
    for k, i in enumerate(dealers):
        seeded = [ring[(k + 1 + j) % len(ring)] for j in range(degree + 1)]
        out[i] = seeded, [j for j in receivers if j not in seeded and not (inside and j == i)]
    return out


def deal(dealers, receivers, degree, f, count, lie={}, apart=False, first=0):
    """Random sharings by extraction. It also gives each dealer's part of each secret. Lie adds errors to messages of the dealing that starts at value first."""
    out, own = [], []
    while len(out) < count:
        poly = {}
        for i, (seeded, told) in plan(dealers, receivers, degree, apart).items():
            points = {j: rng.randrange(P) for j in seeded}
            poly[i] = {j: at(points, j, P) + (lie.get((i, j), 0) if j in told and len(out) == first else 0) for j in list(receivers) + [0]}
        for h in range(len(dealers) - f):
            out.append({j: sum(pow(i, h, P) * poly[i][j] for i in dealers) % P for j in receivers})
            own.append({i: pow(i, h, P) * poly[i][0] % P for i in dealers})
    return out[:count], own[:count]


def shift(dealers, receivers, degree, used, apart=False):
    """Errors on the messages of one dealing that move a secret and leave the first used outputs on their degree, with the moves, or None."""
    places = [(i, j) for i, (_, told) in plan(dealers, receivers, degree, apart).items() for j in told]
    base = receivers[: degree + 1]
    form = lambda h, x: [pow(i, h, P) * ((j == x) - (weight(base, j, x, P) if j in base else 0)) % P for i, j in places]
    rows, pivots = [form(h, x) for h in range(used) for x in receivers[degree + 1 :]], {}
    for c in range(len(places)):
        r = next((r for r in rows if r[c]), None)
        if r:
            rows.remove(r)
            r = scale(inv(r[c], P), r, P)
            rows = [sub(x, scale(x[c], r, P), P) for x in rows]
            pivots = {**{k: sub(x, scale(x[c], r, P), P) for k, x in pivots.items()}, c: r}
    free = {c: rng.randrange(P) for c in range(len(places)) if c not in pivots}
    e = {**free, **{c: -sum(r[k] * v for k, v in free.items()) % P for c, r in pivots.items()}}
    moves = [-sum(a * e[c] for c, a in enumerate(form(h, 0))) % P for h in range(used)]
    return ({places[c]: v for c, v in e.items()}, moves) if any(moves) else None


def combine(values, g, i):
    """The last value is the blind."""
    return (values[-1][i] + sum(pow(g, n, P) * v[i] for n, v in enumerate(values[:-1], 1))) % P


def plain(f, move=None, drop=None, bad=(), working={}, first=0, output={}, signs=6, trits=12):
    """Draws signs and trits by unchecked openings, then runs the check with its two folds."""
    d, s = list(range(1, 2 * f + 2)), list(range(1, 2 * f + 3))
    lw = {i: weight(d, i, 0, P) for i in d}
    dealt, parts = deal(d, d, f, f, signs + 6 * trits + 60, working, False, first)
    kept, _ = deal(d, s, f, f, 4, output)
    fresh, log, zero, heard = iter(dealt), [], {i: 0 for i in d}, []
    sources = [next(fresh) for _ in range(signs + trits)]
    coins = [next(fresh) for _ in range(3)]
    chosen = rng.randrange(P)  # the adversary's guess of a coin, or its choice
    told = lambda k: at(coins[k], 0, P) if drop == f"coin {k} in its round" else chosen

    def masked_sum(pairs, x0):
        p, seen = pads(d, bad) if drop != "pads" else (zero, zero)
        sent = {i: (lw[i] * (sum(x[i] * y[i] for x, y in pairs) + x0[i]) + p[i]) % P for i in d}
        heard.append({i: (sent[i] - seen[i]) * inv(lw[i], P) % P for i in d})
        return sum(sent.values()) % P

    def reveal(pairs, x0, error=0):
        z = (masked_sum(pairs, x0) + error) % P
        log.append((pairs, x0, z))
        return z

    def multiply(pairs, opening):
        m = next(fresh)
        z = opening(pairs, {i: -m[i] for i in d})
        return {i: (m[i] + z) % P for i in d}

    def listed(k):
        """A coin, and whether Own and Fit hold on its list. A false list keeps the shares of f honest dealers, and the last dealer may skip Own on it."""
        false = move == "own coin" and k == 0
        shown = {i: at({0: chosen, **{j: coins[k][j] for j in d[f:-1]}}, i, P) for i in d} if false else coins[k]
        testers = [i for i in d if i not in bad and not (drop == "Own" and false and i == d[-1])]
        return at(shown, 0, P), fits(shown, f, P) and all(shown[i] == coins[k][i] for i in testers)

    squares = [masked_sum([(a, a)], zero) for a in sources[:signs]]
    error = {}  # by the number of a relation; a false square must be a square
    while move in ("cancel", "own coin") and not (error and all(root((squares[n - 1] + e) % P) for n, e in error.items())):
        error = {1: (e := rng.randrange(1, P)), 2: -e * inv(told(0), P)}
    if move in ("square", "fold 1", "fold 2"):
        error = {1: 3 * squares[0]}
    squares = [(y + error.get(n, 0)) % P for n, y in enumerate(squares, 1)]
    log += [([(a, a)], zero, y) for a, y in zip(sources, squares)]
    if not all(root(y) for y in squares):
        return dict(passed=False)
    twice = [multiply([(a, a)], lambda p, x: reveal(p, x, move == "product" and n == 5)) for n, a in enumerate(sources[signs:])]
    cubes = [pow(reveal([(a2, a)], zero), THIRD, P) for a, a2 in zip(sources[signs:], twice)]
    values = [at(a, 0, P) * inv(root(y), P) % P for a, y in zip(sources, squares)]
    values += [at({i: (a[i] * inv(r, P) - a2[i] * inv(r * r, P)) * inv(ROOT3 - ROOT3**2, P) for i in d}, 0, P) for a, a2, r in zip(sources[signs:], twice, cubes)]
    g, tests = listed(0)
    xs, ys, z = [], [], dict(zero)
    for n, (pairs, x0, shown) in enumerate(log, 1):
        w = pow(g, n, P)
        xs += [{i: w * x[i] % P for i in d} for x, _ in pairs]
        ys += [y for _, y in pairs]
        z = {i: (z[i] + w * (shown - x0[i])) % P for i in d}
    m1 = min((2**j - (-len(xs) // 2**j), 2**j) for j in range(17))[1]
    m2 = -(-len(xs) // m1)
    xs += [zero] * (m1 * m2 - len(xs))
    ys += [zero] * (m1 * m2 - len(ys))

    def fold(k, px, py, points, left, others, z, gap):
        """Gap is the error in the claim, which the adversary knows. Its move adds a line that is 0 at the coin that it expects."""
        def value(pieces, e):
            w = [weight(points[: len(pieces)], p, e, P) for p in points[: len(pieces)]]
            return [{i: sum(a * p[c][i] for a, p in zip(w, pieces)) % P for i in d} for c in range(len(pieces[0]))]

        slope = gap * inv(sum(e - told(k) for e in [left] + others), P) if move == f"fold {k}" else 0
        off = {e: slope * (e - told(k)) % P for e in points}
        h = {e: multiply(list(zip(value(px, e), value(py, e))), lambda p, x: masked_sum(p, x) + off[e]) for e in points if e != left}
        h[left] = {i: (z[i] - sum(h[e][i] for e in others)) % P for i in d}
        off[left] = gap - sum(off[e] for e in others)
        c, ok = listed(k)
        w = {e: weight(points, e, c, P) for e in points}
        return value(px, c), value(py, c), {i: sum(w[e] * h[e][i] for e in points) % P for i in d}, sum(w[e] * off[e] for e in points) % P, ok

    unity = pow(7, (P - 1) // (2 * m1), P)
    points = [pow(unity, 2 * j, P) for j in range(m1)] + [pow(unity, 2 * j + 1, P) for j in range(m1 - 1)]
    cut = lambda v: [v[j * m2 : (j + 1) * m2] for j in range(m1)]
    xs, ys, z, gap, once = fold(1, cut(xs), cut(ys), points, points[0], points[1:m1], z, sum(pow(g, n, P) * e for n, e in error.items()))
    wrap = lambda v: [[next(fresh)]] + [[x] for x in v]
    xs, ys, z, gap, again = fold(2, wrap(xs), wrap(ys), list(range(2 * m2 + 1)), 1, list(range(2, m2 + 1)), z, gap)
    lists = [xs[0], ys[0], z] + ([{i: combine(dealt, g, i) for i in d}, {i: combine(kept, g, i) for i in s}] if drop != "Comb" else [])
    passed = tests and once and again and all(fits(x, f, P) for x in lists) and at(xs[0], 0, P) * at(ys[0], 0, P) % P == at(z, 0, P)
    read = [from_squares(heard[n], f, bad[0], sources[n][bad[0]]) for n in range(signs)] if bad else []
    return dict(
        passed=passed,
        true=set(values[:signs]) <= {1, P - 1} and set(values[signs:]) <= {0, 1, P - 1},
        fit=all(fits({i: x[i] for i in s if i not in bad}, f, P) for x in kept),
        moved=any(at(x, 0, P) != sum(p.values()) % P for x, p in zip(dealt, parts)),
        read=bool(read) and all(a and a(0) == at(x, 0, P) for a, x in zip(read, sources)),
    )


def two_sums(padded):
    """Six parties, f = 2. Party 5 gets another sum for x. Then all send their shares of x y under a mask of degree 4, bare or under pads."""
    s = [1, 2, 3, 4, 5, 6]
    x, y, hat = (share(rng.randrange(P), e, s, P, rng) for e in (2, 2, 4))
    x[5] += 1
    p = pads(s)[0]
    sent = {i: (x[i] * y[i] - hat[i] + padded * p[i] * inv(weight(s, i, 0, P), P)) % P for i in s}
    return (sent[5] - at({i: sent[i] for i in s if i != 5}, 5, P)) % P == y[5]


def blind(degree):
    """Comb over three outputs on a coin of degree 4, under a blind of this degree. Do the opened values give the outputs?"""
    d = [1, 2, 3, 4, 5]
    dealt, _ = deal(d, d, 2, 2, 7 + degree)
    outputs, g, hat = dealt[:3], [at(x, 0, P) for x in dealt[3:7]], dealt[7:] + [{i: 0 for i in d}] * (4 - degree)
    powers = [g, ext_mul(g, g, P), ext_mul(g, ext_mul(g, g, P), P)]
    comb = at_vec({i: [(hat[k][i] + sum(w[k] * x[i] for w, x in zip(powers, outputs))) % P for k in range(4)] for i in d}, 0, P)
    return solve([[w[k] for w in powers] for k in (1, 2, 3)], comb[1:], P) == [at(x, 0, P) for x in outputs]


def trit_map_is_uniform():
    """For a fixed cube, its three roots give the three trits. Two trits give each of -4..4 once."""
    a = rng.randrange(1, P)
    r = pow(pow(a, 3, P), THIRD, P)
    trits = {(x * inv(r, P) - x * x * inv(r * r, P)) * inv(ROOT3 - ROOT3**2, P) % P for x in (a, a * ROOT3, a * ROOT3**2)}
    sums = Counter(s + 3 * t for s in (-1, 0, 1) for t in (-1, 0, 1))
    return trits == {0, 1, P - 1} and sums == Counter(range(-4, 5))


def comparison(off=0):
    """The key test reads x <= cap from o = x + r and two comparisons of r with public bounds."""
    for _ in range(2000):
        cap = rng.choice([181888, 3184000000])
        x = rng.choice([rng.randrange(2 * cap), cap, cap + 1, 0])
        r = rng.choice([rng.randrange(P), P - 1 - rng.randrange(2 * cap), rng.randrange(2 * cap)])
        o = (x + r) % P
        if (r < o + 1) - (r < (o - cap + off) % P) + (o < cap) != (x <= cap):
            return False
    return True


def centred(x, m):
    return x % m if x % m < m // 2 else x % m - m


def conversion(move=None, drop=None):
    """Moves s from P to q under wide integers, at 5 of 5 with the 21 rows of Tie. Gives whether Tie passes and what was added to s modulo q."""
    n, rows, s, dot = 30, 21, [1, 2, 3, 4, 5], lambda u, v: sum(a * b for a, b in zip(u, v))
    key = [rng.randint(-4, 4) for _ in range(n)]
    over_p = share_vec(key + [rng.randrange(P) for _ in range(rows)], 2, s, P, rng)
    over_q = share_vec([rng.randrange(q) for _ in range(n + rows)], 2, s, q, rng)
    wide = {i: [round(rng.gauss(0, sqrt(chain_variance(13)))) for _ in range(n + rows)] for i in s}
    matrix = lambda: [[rng.randint(-128, 127) for _ in range(n)] for _ in range(rows)]
    v = matrix()
    other = [rng.randint(-9, 9) for _ in range(n - 1)] + [1] if move else [0] * n  # party 1 takes other integers modulo q
    other += [-dot(row, other) for row in (v if drop == "late seed" else matrix())] if move == "rows" else [0] * rows
    padded = lambda m, x: [sum(x(i, k) + p[i] for i in s) % m for k in range(n + rows) for p in [pads(s, (), m)[0]]]
    d = padded(P, lambda i, k: weight(s, i, 0, P) * over_p[i][k] - wide[i][k])
    dq = padded(q, lambda i, k: wide[i][k] + (other[k] if i == 1 else 0) - weight(s, i, 0, q) * over_q[i][k])
    d[:n] = [centred(x, P) for x in d[:n]]
    opened = lambda x, m: at_vec({i: [(dot(row, x[i]) + x[i][n + k]) % m for k, row in enumerate(v)] for i in s}, 0, m)
    left, right = opened(over_p, P), opened(over_q, q)
    tie = all((centred(left[k] - d[n + k], P) - dot(row, d) - right[k] - dot(row, dq) - dq[n + k]) % q == 0 for k, row in enumerate(v))
    stored = at_vec({i: [(over_q[i][k] + d[k] + dq[k]) % q for k in range(n)] for i in s}, 0, q)
    added = [centred(a - b, q) for a, b in zip(stored, key)]
    return dict(passed=tie or drop == "Tie", true=not any(added), known=added == other[:n])


def resharing(move=None, drop=None):
    old, f, new, f2 = [1, 2, 3, 4, 5, 6], 2, [1, 2, 3, 4, 5, 6, 7], 3
    key, _ = deal(old[:5], old, f, f, 6)
    (coin, hat), _ = deal(old, old, f, f, 2)
    lie, moves = shift(old, new, f2, len(old) - f, True) if move in ("shift", "mended") else ({}, [])
    masks, own = deal(old, new, f2, f, 7, lie, True)
    d = []
    for n, (v, o) in enumerate(zip(key + [hat], own)):
        p, false = pads(old)[0], move in ("share", "listed") and n == 2  # old party 1 takes another share in step 4
        d.append(sum(weight(old, i, 0, P) * (v[i] + (false and i == 1)) - o[i] + p[i] for i in old) % P)
    d[2] += move == "sum"
    d = sub(d, moves + [0] * 3, P) if move == "mended" else d
    g = at(coin, 0, P)
    a, b = {i: combine(key + [hat], g, i) for i in old}, {j: combine(masks, g, j) for j in new}
    a[1] += pow(g, 3, P) * (move == "listed")  # and in step 6
    agree = (at(a, 0, P) - at(b, 0, P) - combine([{0: x} for x in d], g, 0)) % P == 0
    true = all(at({j: m[j] + x for j in new}, 0, P) == at(k, 0, P) for m, x, k in zip(masks, d, key))
    return dict(passed=(fits(a, f, P) or drop == "Fit") and fits(b, f2, P) and (agree or drop == "Agree"), true=true)


def packed(move=None, drop=None):
    """A packed batch in small: signs, a linear map across slots, unpacking, and the weighed check. Parties 1 and 6 of ten are bad."""
    f, k, unit = 2, 3, 8
    high = f + k - 1
    s = list(range(1, 2 * high + 3))
    signers = s[:6]
    slots, wd, c = [0] + [128 + h for h in range(1, k)], len(s) - f, -(-unit // k)

    def mix(u, factor):
        return [factor * sum((-1) ** bin(i & j).count("1") * u[j] for j in range(unit)) % P for i in range(unit)] + u[unit:]

    def packed_deal(group, degree, n):
        """Each dealer's polynomial meets stream values, and the coordinator sums the corrections."""
        polys, outs = [], []
        for g in range(n):
            free = [group[(g + j) % len(group)] for j in range(len(group) - degree - 1)]
            poly, v, fix = {}, {}, {}
            for i in s:
                loose = free if i not in group else [j for j in free if j != i] if i in free else free[1:]
                v[i] = {j: rng.randrange(P) for j in group if j != i}
                poly[i] = {j: x for j, x in v[i].items() if j not in loose}
                fix[i] = {j: (at(poly[i], j, P) - v[i][j]) % P for j in loose}
            polys.append(poly)

            def point(h, j):
                x = pow(j, h, P) * at(poly[j], j, P) + sum(pow(i, h, P) * v[i][j] for i in s if i != j)
                return (x + sum(pow(i, h, P) * fix[i].get(j, 0) for i in s)) % P

            outs.append([{j: point(h, j) for j in group} for h in range(wd)])
        return polys, outs

    def full_masks(target):
        """Masks of degree m - 1, with the told offsets between their slots and the targets."""
        z, off = {}, {}
        for i in s:
            base = {**{j: rng.randrange(P) for j in [j for j in s if j != i][: 2 * high if drop == "full degree" else None]}, 0: target[i][0]}
            z[i] = {j: at(base, j, P) for j in s}
            off[i] = [(at(base, slots[h], P) - target[i][h]) % P for h in range(k)]
        mixed = lambda h, part, places: {j: sum(pow(i, h, P) * part[i][j] for i in s) % P for j in places}
        return [(mixed(h, z, s), mixed(h, off, range(k))) for h in range(wd)]

    def false_sums(outs, degree, g, cheater):
        """Sums for the open set of dealing g that still fit, once the cheater, who gets no sum, moves its own share."""
        size = len(outs[g][0])
        still = {j: int(j == cheater) for j in outs[g][0] if (j - 1 - g) % size >= size - degree - 1}
        outs[g][0] = {j: (x + at(still, j, P)) % P for j, x in outs[g][0].items()}

    wp, wo = packed_deal(s, high, c + 6)
    op, oo = packed_deal(signers, f, k + 12)
    wo[-1][0][9] += move == "sum"  # on a value that enters no relation
    oo[-1][0][4] += move == "output sum"
    move == "source" and false_sums(wo, high, c, 1)
    move == "mixing mask" and false_sums(wo, high, 0, 6)
    move == "unpacking mask" and false_sums(oo, f, 0, 6)
    units = {i: mix([at(wp[p % c][i], slots[p // c], P) for p in range(c * k)], inv(unit, P)) for i in s}
    mix_mask = [full_masks({i: [units[i][c * h + j] for h in range(k)] for i in s})[0] for j in range(c)]
    unpack_mask = full_masks({i: [at(op[h][i], 0, P) for h in range(k)] for i in s})[0]
    zeros = iter(sum((full_masks({i: [0] * k for i in s}) for _ in range(3)), []))
    working, coins = iter(sum(wo[c:], [])), iter(sum(oo[k:], []))
    given_s, given_w, log, heard = [], [], [], []

    def reveal(z, m, message=0, offset=0):
        sent = {i: (z[i] - m[0][i] + message * (i == 1)) % P for i in s}
        heard.append(sent)
        return [(at(sent, slots[h], P) + m[1][h] + offset * (h == 1)) % P for h in range(k)]

    def give(group, places, values, g, store):
        base = {**dict(zip(places, values)), **{group[(g + j) % len(group)]: 0 for j in range(f)}}
        store.append({j: at(base, j, P) for j in group})
        return store[-1]

    product = lambda x, y: {i: x[i] * y[i] % P for i in s}
    signs, read = [], True
    for n in range(2 * c + 1):
        a, m = next(working), next(zeros)
        roots = [root(y) for y in reveal(product(a, a), m if drop != "mask" else ({i: 0 for i in s}, [0] * k))]
        got = from_squares(heard[-1], high, 1, a[1])
        read = read and got is not None and all(got(x) == at(a, x, P) for x in slots)
        inverses = [inv(t, P) for t in roots]
        if move == "cancel" and n == 0:
            inverses[0] = (inverses[0] + inv(roots[0], P)) % P
            inverses[1] = (inverses[1] - inv(roots[1], P)) % P
        r, rb = give(s, slots, roots, 2 * n, given_s), give(s, slots, inverses, 2 * n + 1, given_s)
        log.append(([({i: a[i] - r[i] for i in s}, {i: a[i] + r[i] for i in s})], {i: 0 for i in s}, None))
        log.append(([(rb, r)], {i: -1 for i in s}, None))
        signs.append((a, rb))
    factors = []
    for n in range(c):
        (a, rb), m = signs[n], next(working)
        r = give(s, slots, reveal({i: a[i] * rb[i] - m[i] for i in s}, next(zeros), move == "message", move == "offset"), n, given_s)
        factors.append({i: (m[i] + r[i]) % P for i in s})
        log.append(([(a, rb)], {i: -factors[-1][i] for i in s}, None))
    shown = [reveal({i: signs[c + j][0][i] * signs[c + j][1][i] + factors[j][i] ** 2 for i in s}, mix_mask[j]) for j in range(c)]
    u = mix([shown[p % c][p // c] for p in range(c * k)], 1)
    u[1] += move == "mix"
    first, mixed = len(log) + 1, []
    for j in range(c):
        r = give(s, slots, [u[c * h + j] for h in range(k)], j, given_s)
        r[10] += move == "dip" and j == 0
        mixed.append({i: (wo[j][0][i] + r[i]) % P for i in s})
        log.append(([signs[c + j], (factors[j], factors[j])], {i: 0 for i in s}, None))
    o = reveal(product(mixed[0], factors[0]), unpack_mask)
    miss = (heard[-1][10] - at({i: heard[-1][i] for i in s[:-1]}, 10, P)) % P
    o[2] += move == "unpack"
    back = [give(signers, [0], [o[h]], h, given_w) for h in range(k)]
    log.append(([(mixed[0], factors[0])], {i: 0 for i in s}, [{j: oo[h][0][j] + back[h][j] for j in signers} for h in range(k)]))
    g = at(next(coins), 0, P)
    sc = at(next(coins), 0, P) if drop != "slot coin" else 1
    xs, ys, linear, z = [], [], {i: 0 for i in s}, {j: 0 for j in signers}
    for n, (pairs, v, result) in enumerate(log, 1):
        w = pow(g, n, P)
        xs += [{i: w * x[i] % P for i in s} for x, _ in pairs]
        ys += [y for _, y in pairs]
        linear = {i: (linear[i] + w * v[i]) % P for i in s}
        if result:
            z = {j: (z[j] + sum(w * pow(sc, h + 1, P) * result[h][j] for h in range(k))) % P for j in signers}
    xs.append(linear)
    ys.append({i: 1 for i in s})
    back_weights = mix([pow(g, p % c, P) * pow(sc, p // c + 1, P) % P for p in range(c * k)], inv(unit, P))
    for j in range(c):
        xs.append({i: -pow(g, first, P) * mixed[j][i] % P for i in s})
        base = {slots[h]: back_weights[c * h + j] * inv(pow(sc, h + 1, P), P) % P for h in range(k)}
        ys.append({i: at(base, i, P) for i in s})
    ls = {i: sum(pow(sc, h + 1, P) * weight(s, i, slots[h], P) for h in range(k)) % P for i in s}
    claim = sum(ls[i] * sum(x[i] * y[i] for x, y in zip(xs, ys)) for i in s) % P
    fit = fits({i: combine(given_s + sum(wo, []), g, i) for i in s}, high, P) and fits({j: combine(given_w + sum(oo, []), g, j) for j in signers}, f, P)
    true = all(at(a, x, P) * at(rb, x, P) % P in (1, P - 1) for a, rb in signs for x in slots)
    moved = at(wo[c][0], 0, P) != sum(at(wp[c][i], 0, P) for i in s) % P
    return dict(passed=fit and claim == at(z, 0, P), true=true, moved=moved, read=read, miss=miss == factors[0][10])


def both(run, *names):
    """Do all the named facts hold of a run? A name after "not" must fail."""
    return all(not run[n[4:]] if n.startswith("not ") else run[n] for n in names)


if __name__ == "__main__":
    report = Report()
    lines = lambda runs, play, rows: [report.line(text, runs, lambda: both(play(**how), *facts), expect) for text, how, facts, expect in rows]
    ok, false, five, seven = ("passed", "true"), ("passed", "not true"), [1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7]
    print("plain batch, f = 2")
    lines(3, lambda **how: plain(2, **how), (
        ("honest run: it passes, and all outputs are signs and trits", {}, ok, True),
        ("an error added to one product: it passes", dict(move="product"), ("passed",), False),
        ("a false square: it passes", dict(move="square"), ("passed",), False),
        *((f"the same with {text}: a false sign passes", dict(move=move, drop=drop), false, bool(drop)) for text, move, drop in (
            ("false sums in the first fold, for a guessed coin", "fold 1", None), ("the coin of this fold listed before its sums", "fold 1", "coin 1 in its round"),
            ("false sums in the second fold, for a guessed coin", "fold 2", None), ("the coin of this fold listed before its sums", "fold 2", "coin 2 in its round"),
            ("a second false square that cancels at a guessed coin", "cancel", None), ("the first coin listed before the squares", "cancel", "coin 0 in its round"))),
        ("1 and 2 bad, a list for a coin of their choice: a false sign passes", dict(move="own coin", bad=(1, 2)), false, False),
        ("the same where one of three honest dealers skips Own: a false sign passes", dict(move="own coin", bad=(1, 2), drop="Own"), false, True),
        ("a dealt share of three sources of trits off its polynomial: it passes", dict(working={(1, 5): 1}, first=6), ("passed",), False),
        ("a dealt share of an output off its polynomial, 1 and 2 bad: it passes", dict(output={(1, 6): 1}, bad=(1, 2)), ("passed",), False),
        ("the same with no Comb: honest shares that do not fit pass", dict(output={(1, 6): 1}, bad=(1, 2), drop="Comb"), ("passed", "not fit"), True),
        ("1 and 2 bad, the messages of squares give all signs", dict(bad=(1, 2)), ("read",), False),
        ("the same with no pads, in a batch that passes", dict(bad=(1, 2), drop="pads"), ("passed", "read"), True)))
    report.line("another sum for one party of six, shares under pads: the next message shows its share", 5, lambda: two_sums(True), False)
    report.line("the same with bare shares", 5, lambda: two_sums(False), True)
    report.line("a blind of degree 4: Comb gives three outputs", 5, lambda: blind(4), False)
    report.line("a blind from the base field: the same", 5, lambda: blind(1), True)
    print("shifts of dealt messages by the coordinator alone")
    for f in (1, 2, 3, 4):
        d = list(range(1, 2 * f + 2))
        print(f"  f = {f}, {2 * f + 1} dealers: counts of used outputs, of {f + 1} in a dealing, at which a shift fits:", [n for n in range(1, f + 2) if shift(d, d, f, n)])
    print("  f = 1, first deal of a resharing among four old parties: the same, of 3:", [n for n in (1, 2, 3) if shift(five[:4], five[:4], 1, n)])
    report.line("f = 3: a shifted batch passes, and its outputs are signs and trits", 2, lambda: both(plain(3, working=shift(seven, seven, 3, 4)[0]), *ok, "moved"), True)
    sizes = [(m, (t - 1) // 2, n, (u - 1) // 2) for m in range(3, 9) for t in range(3, m + 1, 2) for n in range(3, 10) for u in range(3, n + 1, 2)]
    fitting = sum(bool(shift(list(range(1, m + 1)), list(range(1, n + 1)), f2, m - f, True)) for m, f, n, f2 in sizes)
    report.line(f"second deal of a resharing, 3 to 8 old and 3 to 9 new parties: a shift fits at all {len(sizes)} sizes", 1, lambda: fitting == len(sizes), True)
    print("key generation")
    report.line("three roots give three trits, two trits give -4..4", 50, trit_map_is_uniform, True)
    report.line("comparison under a mask", 5, comparison, True)
    report.line("the same with a bound off by one", 5, lambda: comparison(1), False)
    lines(5, conversion, (
        ("conversion from P to q: Tie passes, and the shares are true", {}, ok, True),
        ("party 1 takes other integers modulo q: Tie passes", dict(move="other"), ("passed",), False),
        ("the same with no Tie: shares moved by its vector are stored", dict(move="other", drop="Tie"), (*false, "known"), True),
        ("it also moves its blinds, for a guessed matrix: Tie passes", dict(move="rows"), ("passed",), False),
        ("the same with the seed open before the sums: shares moved by its vector pass Tie", dict(move="rows", drop="late seed"), (*false, "known"), True)))
    print("resharing, 6 old parties to 7 new ones")
    lines(5, resharing, (
        ("honest run: it passes, and the key is true", {}, ok, True),
        *(row for text, move in (("an error in the opened sum", "sum"), ("an old party takes another share in step 4", "share"), ("the coordinator shifts the second deal", "shift"))
          for row in ((text + ": it passes", dict(move=move), ("passed",), False), ("the same with no Agree: a false key is stored", dict(move=move, drop="Agree"), false, True))),
        ("an old party takes another share in steps 4 and 6: it passes", dict(move="listed"), ("passed",), False),
        ("the same with no Fit on the old list: a false key is stored", dict(move="listed", drop="Fit"), false, True),
        ("the shift, taken off the opened sum again: it passes, and the key is true", dict(move="mended"), ok, True)))
    print("packed batch, f = 2, three slots, ten parties")
    lines(2, packed, (
        ("honest run: it passes, and all signs are signs", {}, ok, True),
        *((text + ": it passes", dict(move=move), ("passed",), False) for text, move in (
            ("an error in the map across slots", "mix"), ("an error in unpacking", "unpack"), ("a false message under a mask", "message"), ("a false offset", "offset"),
            ("a false sum of corrections", "sum"), ("the same on an output value", "output sum"),
            ("a returned share off its polynomial", "dip"), ("false sums that fit beside a cheater, on a mixing mask", "mixing mask"),
            ("the same on an unpacking mask", "unpacking mask"), ("two errors that cancel across slots", "cancel"))),
        ("the same two errors with no coin across slots: false signs pass", dict(move="cancel", drop="slot coin"), false, True),
        ("false sums that fit beside a cheater, on a source: it moves and passes, and all signs are signs", dict(move="source"), (*ok, "moved"), True),
        ("the messages of squares give all sources", {}, ("read",), False),
        ("the same with no mask, in a batch that passes", dict(drop="mask"), ("passed", "read"), True),
        ("a returned share off by one: the next message shows a share of party 10", dict(move="dip"), ("miss",), False),
        ("the same under masks of degree 8", dict(move="dip", drop="full degree"), ("miss",), True),
        ("the same, and the batch passes", dict(move="dip", drop="full degree"), ("miss", "passed"), False)))
    report.end()
