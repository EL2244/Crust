"""Robust packed signing: moves against near forms, each beside the same move under the rule.

Run: python3 attacks-robust-packed-near-forms.py

The primes P and q are real. Dealing, tags, signatures and links are ideal, and coins lie in the prime field. The
coordinator and f members are corrupt, but for part 4, where the coordinator is honest.

1. A member tests a returned share against its listed hash, and not against the published combination. The model has
   groups of 2(f + k) - 1 members, masks made at use with one value in a block, padded sums, returned shares, folds of
   arity 13, 13 and 2 and five ends, on a circuit of six sources and a key of twelve coefficients.
2. The pads of a padded sum do not read the class of the sum. The model is one fold and the opening of key less mask.
3. The points of the tie come with no tags. The model is the move of 16 values and 20 rows, which hash the opened
   difference and no seed.
4. A robust opening is decoded once, on public weights, and not again on the coordinate that misfits. The model is
   one opening of six coordinates. The lines on a queue of f parties, with no cap of N - T, are a count, which fails
   just for N <= 3f.
5. No rule is dropped: the fresh bytes of one member repeat under one task, and it shows its batch seed on votes. The
   model is the extraction among four dealers, with each dealt value a hash of the seed.
"""
import hashlib
import itertools
import random
import sys

Q = 8380417
P = 240 * Q * 2**13 + 1
failed = []


def want(name, good):
    print(f"{'pass' if good else 'FAIL'}: {name}")
    if not good:
        failed.append(name)


def digest(*parts):
    return hashlib.shake_256(repr(parts).encode()).digest(32)


def prf(*parts):
    return int.from_bytes(digest(*parts), "little") % P


def centred(x):
    return (x + P // 2) % P - P // 2


def weights(xs, x, p=P):
    out = []
    for a in xs:
        w = 1
        for b in xs:
            w = w if a == b else w * (x - b) * pow(a - b, -1, p) % p
        out.append(w)
    return out


def at(xs, ys, x, p=P):
    return sum(w * y for w, y in zip(weights(xs, x, p), ys)) % p


def fits(xs, ys, d, p=P):
    return all(at(xs[: d + 1], ys[: d + 1], xs[j], p) == ys[j] % p for j in range(d + 1, len(xs)))


def share(values, places, degree, members, rng, p=P):
    xs = list(places) + [1000 + i for i in range(degree + 1 - len(values))]
    ys = list(values) + [rng.randrange(p) for _ in range(degree + 1 - len(values))]
    return {i: at(xs, ys, i, p) for i in members}


def root(a):
    """The lesser square root modulo P, by Cipolla's method."""
    t = next(t for t in itertools.count(1) if pow(t * t - a, (P - 1) // 2, P) == P - 1)
    n, x, base, e = (t * t - a) % P, (1, 0), (t, 1), (P + 1) // 2
    while e:
        if e & 1:
            x = ((x[0] * base[0] + x[1] * base[1] * n) % P, (x[0] * base[1] + x[1] * base[0]) % P)
        base, e = ((base[0] ** 2 + base[1] ** 2 * n) % P, 2 * base[0] * base[1] % P), e >> 1
    return min(x[0], P - x[0])


def solve(rows, values):
    """The unknowns that the equations fix, by index."""
    n, m, pivots = len(rows[0]), [r + [v] for r, v in zip(rows, values)], []
    for c in range(n):
        r = len(pivots)
        k = next((i for i in range(r, len(m)) if m[i][c]), None)
        if k is not None:
            m[r], m[k] = m[k], m[r]
            m[r] = [x * pow(m[r][c], -1, P) % P for x in m[r]]
            for i in range(len(m)):
                if i != r and m[i][c]:
                    m[i] = [(x - m[i][c] * y) % P for x, y in zip(m[i], m[r])]
            pivots.append(c)
    return {c: m[i][n] for i, c in enumerate(pivots) if not any(m[i][j] for j in range(n) if j not in pivots)}


class Net:
    def __init__(self, f, k, m, seed):
        self.f, self.k, self.d, self.members, self.rng = f, k, f + k - 1, list(range(1, m + 1)), random.Random(seed)
        self.slots = [0] + [128 + h for h in range(1, k)]
        self.keys = {pair: self.rng.randrange(2**256) for pair in itertools.combinations(self.members, 2)}

    def key(self, i, j):
        return self.keys[min(i, j), max(i, j)]

    def plain(self, value):
        return share([value], [0], self.f, self.members, self.rng)

    def packed(self, values):
        return share(values, self.slots, self.d, self.members, self.rng)

    def answer(self, h, view, group, block, value):
        others = [j for j in group if j != h]
        out = [prf(self.key(h, j), view, group, block, h, j) for j in others]
        into = sum(prf(self.key(h, j), view, group, block, j, h) for j in others)
        part = lambda x: at([0] + others, [0] + out, x)
        return (value - part(h) - into) % P, [0] + [part(x) for x in self.slots[1:]]

    def open(self, view, group, values):
        """What the coordinator reads in the slots from the answers of a group."""
        out = []
        for block, v in enumerate(values):
            got = [self.answer(h, view, group, block, v[h]) for h in group]
            out.append([(at(group, [g[0] for g in got], x) + sum(g[1][t] for g in got)) % P for t, x in enumerate(self.slots)])
        return out

    def padded(self, view, among, label, terms):
        sign = lambda i, j: 1 if i < j else -1
        pad = lambda i, c: sum(sign(i, j) * prf(self.key(i, j), view, among, label, c) for j in among if j != i)
        return {i: [(x + pad(i, c)) % P for c, x in enumerate(terms[i])] for i in among}

    def summed(self, view, among, label, points):
        terms = {i: [w * x % P for x in points(i)] for i, w in zip(among, weights(among, 0))}
        return [sum(column) % P for column in zip(*self.padded(view, among, label, terms).values())]

    def silent(self, n):
        return [self.members[(n + x) % len(self.members)] for x in range(self.f)]

    def returned(self, n, values):
        xs = self.slots[: len(values)] + self.silent(n)
        return {i: at(xs, list(values) + [0] * self.f, i) for i in self.members}


def take(net, view, polys, degree, shifts, combination):
    """A reply: the private parts, the members that take theirs, and the next view. The listed hashes are those of the
    parts as sent, so each passes."""
    parts = {i: [(p[i] + shifts.get((i, n), 0)) % P for n, p in enumerate(polys)] for i in net.members}
    hashes = [digest(view, i, parts[i]) for i in net.members]
    weigh = lambda row: sum(pow(prf(view, hashes), n + 1, P) * x for n, x in enumerate(row)) % P
    base = net.members[: degree + 1]
    published = [weigh([p[i] for p in polys]) for i in base]
    takers = [i for i in net.members if not combination or at(base, published, i) == weigh(parts[i])]
    return parts, takers, digest(view, hashes, published)


def shifted_return(route, combination, seed):
    """At f = 3, k = 2 and m = 10. It gives None if member 4 refuses, and else the gain and whether the others lock."""
    net, sources, step, h, corrupt = Net(3, 2, 10, seed), 6, 3619, 4, [1, 2, 3]
    f, k, d, all_, rng, n = net.f, net.k, net.d, net.members, net.rng, 12
    s = [rng.randint(-4, 4) for _ in range(n)]
    key, a = [net.plain(x % P) for x in s], [net.packed([rng.randrange(1, P) for _ in range(k)]) for _ in range(sources)]
    pairs = [rng.randrange(P) for _ in range(n)]
    outputs, targets = [net.plain(x) for x in pairs], [net.packed(pairs[k * j : k * j + k]) for j in range(sources)]
    mask, covers = [net.plain(rng.randrange(P)) for _ in range(n)], [net.plain(rng.randrange(P)) for _ in range(n)]
    with_h, without = all_[: 2 * d + 1], [i for i in all_ if i != h]
    view = digest("fit", seed)
    roots = [[root(x) for x in row] for row in net.open(view, with_h, [{i: x[i] ** 2 % P for i in all_} for x in a])]
    polys = [net.returned(j, roots[j]) for j in range(sources)]
    polys += [net.returned(sources + j, [pow(x, -1, P) for x in roots[j]]) for j in range(sources)]
    aimed = [j for j in range(sources) if route == "signs" and h not in net.silent(sources + j)]
    parts, takers, view = take(net, view, polys, d, {(h, sources + j): 1 for j in aimed}, combination)
    if h not in takers:
        return None
    values = [{i: (step * a[j][i] * parts[i][sources + j] - targets[j][i]) % P for i in all_} for j in range(sources)]
    opened, gain = net.open(view, without, values), None
    if route == "signs":
        again, gain = net.open(view, with_h, values), 0
        for j in aimed:
            point = (again[j][0] - opened[j][0]) * pow(weights(with_h, 0)[with_h.index(h)] * step, -1, P) % P
            through = lambda e: at(net.slots + corrupt, [e[t] * roots[j][t] for t in range(k)] + [a[j][c] for c in corrupt], h)
            found = [e for e in itertools.product((1, -1), repeat=k) if through(e) == point]
            true = tuple(1 if at(all_[: d + 1], [a[j][i] for i in all_[: d + 1]], x) == roots[j][t] else -1 for t, x in enumerate(net.slots))
            gain += found == [true]
        gain = gain == len(aimed) > 0
    first = next(c for c in range(n) if h not in net.silent(c))
    polys = [net.returned(c, [opened[c // k][c % k]]) for c in range(n)]
    given, takers, view = take(net, view, polys, f, {(h, first): 1} if route == "key" else {}, combination)
    if h not in takers:
        return None
    x = [{i: (outputs[c][i] + given[i][c]) % P for i in all_} for c in range(n)]
    correlation = lambda i: [(sum(x[c][i] * mask[(c + t) % n][i] for c in range(n)) - covers[t][i]) % P for t in range(n)]
    set_with, set_without = all_[: 2 * f + 1], without[: 2 * f + 1]
    u = net.summed(view, set_without, "correlation", correlation)
    if route == "key":
        again, over = net.summed(view, set_with, "correlation", correlation), pow(weights(set_with, 0)[set_with.index(h)], -1, P)
        points = {(first + t) % n: (again[t] - u[t]) * over % P for t in range(n)}
        read = [at(corrupt + [h], [mask[c][i] for i in corrupt] + [points[c]], 0) for c in range(n)]
    view = digest(view, u)
    gamma, sigma = prf(view, "relations"), prf(view, "slots")

    def relations(i):
        one, two, z, constant, power = [], [], 0, 0, (pow(gamma, e, P) for e in itertools.count(1))
        for j in range(sources):
            r, inverse = parts[i][j], parts[i][sources + j]
            one.append((next(power) * (a[j][i] - r) % P, (a[j][i] + r) % P))
            w = next(power)
            one.append((w * inverse % P, r))
            constant -= w
            w = next(power)
            one.append((w * step * a[j][i] % P, inverse))
            z += sum(w * pow(sigma, t + 1, P) * x[k * j + t][i] for t in range(k))
        for t in range(n):
            w = next(power)
            two += [(w * x[c][i] % P, mask[(c + t) % n][i]) for c in range(n)]
            z += w * (covers[t][i] + u[t])
        return [one + [(constant % P, 1)], two, z % P]

    state = {i: relations(i) for i in all_}
    mu = {i: sum(pow(sigma, t + 1, P) * weights(without, y)[without.index(i)] for t, y in enumerate(net.slots)) % P for i in without}
    for label, arity, last in (("a", 13, 25), ("b", 13, 25), ("c", 2, 3)):
        if arity == 2:
            blinds = [net.packed([rng.randrange(P) for _ in range(k)]) for _ in range(2)] + [net.plain(rng.randrange(P)) for _ in range(2)]
            for i in all_:
                state[i][:2] = [[state[i][t][0], (blinds[2 * t][i], blinds[2 * t + 1][i])] for t in range(2)]
        nodes, points = list(range(arity)), list(range(1, last))
        folded = lambda part, w: [tuple(sum(a * b[c] for a, b in zip(w, part[o : o + arity])) % P for c in (0, 1)) for o in range(0, len(part), arity)]
        inner = lambda part: [sum(a * b for a, b in folded(part, weights(nodes, y))) % P for y in points]
        masks = [[net.plain(rng.randrange(P)) for _ in points] for _ in range(2)]
        terms = {i: [(mu[i] * v - w * masks[0][e][i]) % P for e, v in enumerate(inner(state[i][0]))] for i, w in zip(without, weights(without, 0))}
        sums = [[sum(column) % P for column in zip(*net.padded(view, without, (label, 0), terms).values())]]
        sums.append(net.summed(view, set_without, (label, 1), lambda i: [v - masks[1][e][i] for e, v in enumerate(inner(state[i][1]))]))
        view = digest(view, sums)
        coin = prf(view, label)
        for i in all_:
            hs = [(masks[0][e][i] + masks[1][e][i] + sums[0][e] + sums[1][e]) % P for e in range(len(points))]
            h0 = state[i][2] - (sum(hs[: arity - 1]) if arity > 2 else 0)
            state[i] = [folded(state[i][0], weights(nodes, coin)), folded(state[i][1], weights(nodes, coin)), at([0] + points, [h0] + hs, coin)]
    ends = [[state[i][0][0][0], state[i][0][0][1], state[i][1][0][0], state[i][1][0][1], state[i][2]] for i in without]
    end = lambda c, y: at(without[: d + 1], [e[c] for e in ends[: d + 1]], y)
    locked = all(fits(without, [e[c] for e in ends], d if c < 2 else f) for c in range(5))
    locked &= (sum(pow(sigma, t + 1, P) * end(0, y) * end(1, y) for t, y in enumerate(net.slots)) + end(2, 0) * end(3, 0) - end(4, 0)) % P == 0
    if route == "key" and locked:
        less = [at(without[: f + 1], [key[c][i] - mask[c][i] for i in without[: f + 1]], 0) for c in range(n)]
        gain = [centred(a + b) for a, b in zip(less, read)] == s
    return gain, locked


def coefficients(xs, ys):
    found = solve([[pow(x, j, P) for j in range(len(xs))] for x in xs], ys)
    return [found[j] for j in range(len(xs))]


def product(a, b, length):
    out = [0] * length
    for (i, x), (j, y) in itertools.product(enumerate(a), enumerate(b)):
        out[i + j] = (out[i + j] + x * y) % P
    return out


def one_pad(f, key, seed, classes):
    """One fold of arity 8 at k = 1, with four entries in the packed part and one in the part on output values, both over
    one set. It gives one equation on the key, or None."""
    net, arity, entries = Net(f, 1, 3 * f + 1, seed), 8, 4
    rng, corrupt, among, top = net.rng, net.members[:f], net.members[: 2 * f + 1], 2 * f + 1
    fresh = lambda count: [net.plain(rng.randrange(P)) for _ in range(count)]
    mask, public = fresh(len(key)), [rng.randrange(P) for _ in key]
    parts = [fresh(entries), fresh(entries), fresh(1), [{i: sum(w * m[i] for w, m in zip(public, mask)) % P for i in net.members}]]
    rows, sigma, view = [weights(list(range(arity)), y) for y in range(1, 2 * arity - 1)], rng.randrange(P), digest(seed)
    masks, lagrange = [fresh(len(rows)), fresh(len(rows))], dict(zip(among, weights(among, 0)))
    value = lambda t, row, i: sum(w * v[i] for w, v in zip(row, parts[t])) % P
    term = lambda c, i: [lagrange[i] * ((sigma, 1)[c] * value(2 * c, row, i) * value(2 * c + 1, row, i) - masks[c][e][i]) % P for e, row in enumerate(rows)]
    sent = [net.padded(view, among, c * classes, {i: term(c, i) for i in among}) for c in (0, 1)]
    # Each shared value is a known polynomial through the corrupt points plus an unknown times z, which vanishes there.
    z, known = coefficients([0] + corrupt, [1] + [0] * f), [[coefficients(corrupt, [v[c] for c in corrupt]) for v in part] for part in parts]
    left, right, square = [], [], product(z, z, top)
    for e, row in enumerate(rows):
        gap = coefficients(among, [(sent[0][i][e] - sent[1][i][e]) * pow(lagrange[i], -1, P) % P for i in among])
        x1, y1, x2, y2 = [[sum(w * k[t] for w, k in zip(row, part)) % P for t in range(f)] for part in known]
        base = [(sigma * a - b) % P for a, b in zip(product(x1, y1, top), product(x2, y2, top))]
        zy1, zx1, zy2, zx2 = [product(z, t, top) for t in (y1, x1, y2, x2)]
        for t in range(f + 1, 2 * f):
            left.append([sigma * w * zy1[t] % P for w in row[:entries]] + [sigma * w * zx1[t] % P for w in row[:entries]] + [-row[0] * zy2[t] % P, -row[0] * zx2[t] % P])
            right.append((gap[t] - base[t] - gap[2 * f] * pow(square[2 * f], -1, P) * square[t]) % P)
    found, base = solve(left, right).get(2 * entries + 1), net.members[: f + 1]
    if found is None:
        return None
    less = [at(base, [k[i] - m[i] for i in base], 0) for k, m in zip(key, mask)]
    return public, (found + known[3][0][0] + sum(a * b for a, b in zip(public, less))) % P


def pads(f, classes):
    rng = random.Random(f)
    s = [rng.randint(-4, 4) for _ in range(12)]
    key = [share([x % P], [0], f, range(1, 3 * f + 2), rng) for x in s]
    equations = [one_pad(f, key, 100 * f + t, classes) for t in range(12)]
    if None in equations:
        return False
    found = solve([e[0] for e in equations], [e[1] for e in equations])
    return [centred(found[c]) for c in range(12)] == s


def tie(false, made_up, tags):
    """Among ten members at f = 3, the honest members that pass the tie. Made-up points modulo q go through the value that
    ties and the true points of the member and of up to two other honest members."""
    rng, f, all_, n, count = random.Random(5), 3, list(range(1, 11)), 16, 20
    s, wide = [rng.randint(-4, 4) for _ in range(n)], [int(rng.gauss(0, 2**36.9 * 10**0.5)) for _ in range(n + count)]
    key = [share([x % P], [0], f, all_, rng) for x in s]
    wide_p, wide_q = [[share([x % p], [0], f, all_, rng, p) for x in wide] for p in (P, Q)]
    told = [(s[c] - wide[c] + false * rng.randrange(1, Q)) % P for c in range(n)]
    moved = [{i: (wide_q[c][i] + centred(told[c])) % Q for i in all_} for c in range(n)]
    rows = [[prf(told, l, c) % 256 - 128 for c in range(n)] for l in range(count)]
    sums = lambda x, w, p: [{i: (sum(r * v[i] for r, v in zip(rows[l], x)) + w[n + l][i]) % p for i in all_} for l in range(count)]
    mod_p, mod_q, passed = sums(key, wide_p, P), sums(moved, wide_q, Q), 0
    due = [centred(at(all_[: f + 1], [row[i] for i in all_[: f + 1]], 0)) % Q for row in mod_p]
    for me in all_[f:]:
        kept = [me] + [i for i in all_[f:] if i != me][:2]
        listed = [share([x] + [row[i] for i in kept], [0] + kept, f, all_, rng, Q) if made_up else row for row, x in zip(mod_q, due)]
        # A tag holds on the points that an honest sender sent, and on all that a corrupt one names.
        left = [i for i in all_ if not tags or i <= f or all(a[i] == b[i] for a, b in zip(listed, mod_q))]
        ties = all(fits(left, [row[i] for i in left], f, Q) and at(left[: f + 1], [row[i] for i in left[: f + 1]], 0, Q) == x for row, x in zip(listed, due))
        passed += len(left) >= 2 * f + 1 and ties
    return passed


def stalled_openings(public, again):
    """Of 20 openings among ten members at f = 3, those that fail beside nine true vectors. Member 1 lies, and the first
    f + 1 members that agree are the basis."""
    rng, f, all_, stalls = random.Random(1), 3, list(range(1, 11)), 0

    def agreeing(among, value):
        sets = (list(c) for size in range(len(among), 2 * f, -1) for c in itertools.combinations(among, size))
        return next(c for c in sets if fits(c, [value(i) for i in c], f, Q))

    for _ in range(20):
        mix = [rng.randrange(Q) for _ in range(6)]
        guess = mix if public else [rng.randrange(Q) for _ in range(6)]
        shared = [share([rng.randrange(Q)], [0], f, all_, rng, Q) for _ in range(6)]
        vectors = {i: [x[i] for x in shared] for i in all_}
        vectors[1][:2] = [(vectors[1][0] + guess[1]) % Q, (vectors[1][1] - guess[0]) % Q]
        agree = agreeing(all_, lambda i: sum(a * b for a, b in zip(vectors[i], mix)) % Q)
        for c in range(6 if again else 0):
            agree = agreeing(agree, lambda i: vectors[i][c])
        basis = agree[: f + 1]
        kept = [j for j in agree if all(at(basis, [vectors[b][c] for b in basis], j, Q) == vectors[j][c] for c in range(6))]
        stalls += len(kept) < 2 * f + 1
    return stalls


def opens(n, f, cap):
    """Whether a batch opens after f honest parties have each missed one deadline."""
    queue = list(range(1, f + 1))[f - min(f, cap) :]
    return len([p for p in range(1, n + 1) if p not in queue][: 3 * f + 1]) >= 2 * f + 1


def repeated_seed(repeats):
    """Among four dealers at f = 1, the rows of three coefficients on which the derived equation is true of the key."""
    rng, true = random.Random(9), 0
    fresh = [rng.randrange(2**256) for _ in range(2)]
    shown, used = digest("batch seed", 1, fresh[0]), digest("batch seed", 1, fresh[0 if repeats else 1])
    seeds = {1: used, **{i: digest(rng.randrange(2**256)) for i in (2, 3, 4)}}
    for row in range(20):
        s = [rng.randint(-4, 4) for _ in range(3)]
        less = [s[h] - sum(i**h * prf(seeds[i], "locked batch", i, row) for i in seeds) for h in range(3)]
        # X^2 - 5 X + 6 vanishes at the dealers 2 and 3, and is 2 at the dealers 1 and 4.
        known = 2 * prf(shown, "locked batch", 1, row) + 2 * prf(seeds[4], "locked batch", 4, row)
        true += (6 * less[0] - 5 * less[1] + less[2] + known - (6 * s[0] - 5 * s[1] + s[2])) % P == 0
    return true


want("honest runs lock, with either test", all(shifted_return(None, c, seed) == (None, True) for c in (False, True) for seed in (1, 2)))
for route, gain in (("signs", "the signs of each attacked source"), ("key", "the key")):
    runs = [[shifted_return(route, c, seed) for seed in (1, 2, 3)] for c in (False, True)]
    want(f"1. a shifted share and two groups give {gain}, and the others lock: {runs[0].count((True, True))} of 3", runs[0] == [(True, True)] * 3)
    want(f"   control: the member refuses the reply in {runs[1].count(None)} of 3", runs[1] == [None] * 3)
for f in (3, 4):
    want(f"2. one pad for both classes gives a key of 12 coefficients from 12 batches at f = {f}", pads(f, 0))
    want("   control: not with the class in the pad", not pads(f, 1))
want("   at f = 2 the equations do not fix the entry", not pads(2, 0))
want(f"3. made-up points pass a false move at {tie(1, 1, 0)} of 7 honest members", tie(1, 1, 0) == 7)
want(f"   control: with tags at {tie(1, 1, 1)} of 7, and on true points at {tie(1, 0, 1)} of 7", tie(1, 1, 1) == tie(1, 0, 1) == 0)
want(f"   a true move passes on true points with tags at {tie(0, 0, 1)} of 7", tie(0, 0, 1) == 7)
want(f"4. an error in the kernel of public weights stalls {stalled_openings(1, 0)} of 20 openings", stalled_openings(1, 0) == 20)
want(f"   control: {stalled_openings(1, 1)} of 20 if coordinates that misfit are decoded, and {stalled_openings(0, 0)} on secret weights", stalled_openings(1, 1) == stalled_openings(0, 0) == 0)
sizes = ((3, 1), (6, 2), (9, 3), (20, 8), (24, 8), (99, 33))
want("   a queue of f parties leaves no batch at " + ", ".join(f"N = {n}, f = {f}" for n, f in sizes), not any(opens(n, f, f) for n, f in sizes))
want("   control: with the cap min(f, N - T) a batch opens at each", all(opens(n, f, min(f, n - 2 * f - 1)) for n, f in sizes))
want(f"5. a repeated batch seed gives a true equation on {repeated_seed(True)} of 20 rows of the key", repeated_seed(True) == 20)
want(f"   control: on fresh bytes {repeated_seed(False)} of 20", repeated_seed(False) == 0)
sys.exit(1 if failed else 0)
