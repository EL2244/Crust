"""Helped Gyre on binary adders: the matrices, the public addend and its carry-ins, the windows of the test, widths, pass rates and rounds, extracted wires, trace claims, the terms of the tests with the union over sets of corrupt helpers, and the size of the second key.

Run: python3 gyre_helped_adders.py
"""
import itertools, random
from collections import Counter
from math import comb, exp, gcd, log, log2

Q, BETA, GAMMA1, GAMMA2 = 8380417, 196, 1 << 19, 261888
G = 2 * GAMMA2
rng = random.Random(1)

# Columns with their numbers of copies, for (M, h, outputs).
MATRIX = {
    (13, 6, 4): [((1, 0, -1, -1), 2), ((1, 1, 0, 0), 2), ((0, 0, 1, 0), 1), ((1, 1, 1, 1), 1), ((0, 1, -1, 0), 2), ((1, 1, 0, 1), 1),
                 ((0, 1, 0, -1), 2), ((1, 0, -1, 0), 1), ((1, 0, 1, -1), 1)],
    (17, 8, 4): [((0, 1, 0, 1), 1), ((1, 1, 1, 1), 3), ((0, 1, -1, 1), 2), ((1, 1, 0, -1), 2), ((1, 0, 1, -1), 2), ((1, 0, 0, -1), 1),
                 ((0, 0, 0, 1), 1), ((1, -2, -1, -1), 2), ((1, -1, 0, 0), 2)],
    (17, 8, 5): [((0, 1, 0, -1, -1), 2), ((0, 0, 1, 0, 0), 1), ((0, 0, 0, 1, 2), 1), ((1, 0, 0, 1, -1), 2), ((1, 1, -1, 0, -1), 2),
                 ((0, 2, 0, 1, 0), 2), ((0, 0, 1, -1, -1), 1), ((2, 1, -1, -1, 1), 2), ((0, 0, 1, 1, 1), 1), ((1, 1, 0, -1, 0), 1),
                 ((1, 0, 1, 0, 0), 1), ((1, 0, -1, 0, -1), 1)],
    (25, 12, 4): [((1, 1, 1, 0), 4), ((1, 1, 0, -1), 2), ((0, 0, 1, 0), 2), ((1, 0, 1, 0), 1), ((0, 1, -1, 1), 3), ((1, -1, -1, 1), 3),
                  ((0, 1, -1, 0), 2), ((1, 0, -1, 1), 1), ((1, -1, 0, -1), 3), ((1, 0, 0, 0), 1), ((0, 0, 0, 2), 1)],
    (49, 24, 4): [((1, 0, -1, 0), 4), ((1, 0, 1, -1), 6), ((1, 1, -1, -1), 4), ((0, 1, 1, -1), 5), ((1, -1, 0, -1), 3), ((1, -1, -1, 0), 2),
                  ((1, 1, 0, 1), 4), ((0, 1, 0, 0), 2), ((1, 1, 1, 1), 4), ((0, 1, 0, -1), 3), ((1, 1, -1, 1), 1), ((1, 0, 0, 1), 2),
                  ((1, 0, 0, 0), 1), ((1, -1, 0, 0), 1)],
    (13, 4, 4): [((1, 0, 0, 0), 2), ((0, 1, -1, -1), 2), ((1, -1, -1, 0), 2), ((0, 0, 1, -1), 2), ((1, 0, -1, 0), 1), ((0, 0, 0, 1), 1),
                 ((0, 1, -1, 0), 1)],
    (25, 8, 5): [((1, 0, -1, 1, 1), 3), ((1, 1, 0, -1, -1), 3), ((1, 0, -1, 0, 0), 2), ((0, 1, -1, 0, -1), 3), ((0, 1, 0, 0, 2), 2),
                 ((0, 1, 0, 0, 0), 2), ((1, -1, 0, 0, 0), 2), ((0, 0, 0, 2, 0), 1), ((0, 0, 0, 1, 0), 1), ((1, -1, -1, 1, 0), 1),
                 ((1, 0, 0, -1, 0), 1)],
}
# (matrix, b, b', W, W') without reuse of nonces, with reuse, and with reuse in three stages.
CELL = {
    "7 of 13": [((13, 6, 4), 19, 17, 72, 3), ((13, 6, 4), 21, 16, 72, 9), ((13, 6, 4), 20, 16, 72, 9)],
    "9 of 17": [((17, 8, 4), 20, 18, 72, 3), ((17, 8, 5), 21, 17, 72, 3), ((17, 8, 5), 21, 17, 72, 3)],
    "13 of 25": [((25, 12, 4), 20, 18, 36, 1), ((25, 12, 4), 21, 18, 36, 1), ((25, 12, 4), 21, 18, 36, 3)],
    "25 of 49": [((49, 24, 4), 21, 19, 18, 1)] * 3,
    "5 of 13": [((13, 4, 4), 19, 17, 144, 3), ((13, 4, 4), 21, 16, 144, 9), ((13, 4, 4), 20, 16, 144, 9)],
    "9 of 25": [((25, 8, 5), 20, 18, 72, 1), ((25, 8, 5), 21, 18, 72, 3), ((25, 8, 5), 21, 18, 72, 3)],
}


def rank(vectors):
    rows, r = [list(v) for v in vectors], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c] % Q), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = pow(rows[r][c], -1, Q)
        for i in range(r + 1, len(rows)):
            f = rows[i][c] * inv % Q
            rows[i] = [(a - f * b) % Q for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def keeps_rank(cols, k, removed):  # rank falls only when whole groups of equal columns go
    return all(rank([p for i, (p, _) in enumerate(cols) if not s >> i & 1]) == k for s in range(1 << len(cols))
               if sum(c for i, (_, c) in enumerate(cols) if s >> i & 1) <= removed)


def chain(cols, k):
    """Merges equal columns, then shares the commonest pair of terms among rows. Gives the steps and each row's terms."""
    steps, node, dealers = [], {}, []
    for i, (p, c) in enumerate(cols):
        names = [("d", len(dealers) + j) for j in range(c)]
        dealers += [p] * c
        node[i] = names[0]
        for u in names[1:]:
            steps.append((("s", len(steps)), [(1, node[i]), (1, u)]))
            node[i] = steps[-1][0]
    rows, nxt = [{i: p[r] for i, (p, _) in enumerate(cols) if p[r]} for r in range(k)], len(cols)
    while True:
        pairs = Counter()
        for r in rows:
            for a, b in itertools.combinations(sorted(r), 2):
                g, s = gcd(abs(r[a]), abs(r[b])), 1 if r[a] > 0 else -1
                pairs[(a, b, r[a] * s // g, r[b] * s // g)] += 1
        if not pairs or max(pairs.values()) < 2:
            break
        (a, b, x, y), _ = max(pairs.items(), key=lambda kv: (kv[1], kv[0]))
        steps.append((("s", len(steps)), [(x, node[a]), (y, node[b])]))
        node[nxt] = steps[-1][0]
        for r in rows:
            if a in r and b in r and r[a] * y == r[b] * x:
                r[nxt] = r.pop(a) // x
                del r[b]
        nxt += 1
    return dealers, steps, [[(v, node[i]) for i, v in r.items()] for r in rows]


def run(steps, outs, words, places):
    """Runs the chain on words of the given width, with a complement for a minus sign and then a shift for a 2."""
    top = (1 << places) - 1
    term = lambda c, w: ((w ^ top if c < 0 else w) << (abs(c) - 1)) & top
    val = {("d", j): w for j, w in enumerate(words)}
    for name, rhs in steps:
        val[name] = sum(term(c, val[t]) for c, t in rhs) & top
    return [sum(term(c, val[t]) for c, t in o) & top for o in outs]


def margins(row, kappa, extra=0):
    p, n = sum(c for c in row if c > 0) + extra, -sum(c for c in row if c < 0)
    wt, off = p + n, (p - n - 1) // 2
    return p, n, off, wt + (p - off - 1) * (kappa - 1) + 1 + max(-off - 1, 0), wt + n * (kappa - 1) + off * kappa + max(-off, 0)


gamma = lambda f: f - (f >> 10)
print("1. Matrices and the public addend. e is minus the output of a row's chain on zero words.")
SHORT = {}
for (m, h, k), cols in MATRIX.items():
    dealers, steps, outs = chain(cols, k)
    rows = [[p[r] for p in dealers] for r in range(k)]
    places = 22
    e = [(-v + (1 << places - 1)) % (1 << places) - (1 << places - 1) for v in run(steps, outs, [0] * len(dealers), places)]
    SHORT[m, h, k] = dealers, steps, outs, rows, e
    wrong = {"e": 0, "N": 0}
    for _ in range(200):
        words = [rng.getrandbits(places) for _ in dealers]
        for row, got, short in zip(rows, run(steps, outs, words, places), e):
            want = sum(c * w for c, w in zip(row, words)) % (1 << places)
            wrong["e"] += (got + short) % (1 << places) != want
            wrong["N"] += (got + margins(row, 1)[1]) % (1 << places) != want
    print(f"({m}, {h}): outputs {k}, dealers {len(dealers)}, additions {len(steps) + sum(len(o) - 1 for o in outs)},"
          f" largest wt {max(sum(map(abs, r)) for r in rows)}, rank after h columns {keeps_rank(cols, k, h)}, after h + 1 {keeps_rank(cols, k, h + 1)}")
    print("   rows (P, N-, off, e):", [margins(r, 1)[:3] + (s,) for r, s in zip(rows, e)],
          f"; wrong sums of {200 * k}: {wrong['e']} with e, {wrong['N']} with N-")

print("\n2. Lift on the rounding side: h dealers at the edges of their cells, the least representative and -Up'.")
for key, bw in (((25, 12, 4), 18), ((49, 24, 4), 19)):
    dealers, steps, outs, rows, e = SHORT[key]
    h, kappa, places = key[1], 1 << 23 - bw, bw + 4
    for r, row in enumerate(rows):
        p, n, off, lo, up = margins(row, kappa, 1)
        corrupt = sorted(range(len(row)), key=lambda j: (row[j] >= 0, row[j] == 0))[:h]
        least, most = {"e": 0, "N": 0}, 0
        for _ in range(4000):
            f = [rng.getrandbits(23) for _ in dealers]
            down = rng.getrandbits(1)
            for j in corrupt:
                f[j] = f[j] | kappa - 1 if (row[j] < 0) == bool(down) else f[j] & -kappa
            a = [-gamma(x) % 16 for x in f]
            total = run(steps, outs, [(y << bw) + (x >> 23 - bw) for x, y in zip(f, a)], places)[r]
            u = rng.randrange(15 * (h + 1) + 1)
            # X_D is chosen so that the top places are about to turn, where the window's edges show
            index = (-total - off - e[r] - rng.randrange(n + 2)) % (1 << bw) + (rng.randrange(16) << bw)
            xd = -(-index * Q >> bw) + (0 if down else kappa - 2)
            assert (xd << bw) // Q == index
            x = sum(c * (Q * y + gamma(z)) for c, y, z in zip(row, a, f)) + xd + Q * u
            for name, addend in (("e", off + e[r]), ("N", off + n)):
                g = (total + index + addend + (u << bw)) % (1 << places) >> bw
                rep = (x - Q * g + 8 * Q) % (16 * Q) - 8 * Q
                least[name] = min(least[name], rep)
                most = max(most, rep - Q) if name == "e" else most
        print(f"{key[:2]} row {r + 1}: off' {off}, -Up' {-up}, least {least['e']} with off + e, {least['N']} with off + N-; Lo' {lo}, most above q {most}")

print("\n3. Widths, centring, pass rates (0.99 for the hints) and rounds after the message: 2/p + 1 without reuse."
      " With reuse psi takes a round of its own once the low part has passed, and in three stages so does each block once those before it have passed.")
B = GAMMA1 - BETA - 1
for name, forms in CELL.items():
    for form, (key, b, bw, w, w2) in zip(("no reuse", "reuse", "three stages"), forms):
        h, rows = key[1], SHORT[key][3]
        n1 = h + 1
        r0, r2 = h * (w - 1) + 287, h * (w2 - 1) + 17
        c0, c2 = (r0 + 7 * n1 // 8) // 2, (r2 + 15 * n1 // 16) // 2
        loss = low = 0
        for row in rows:
            lo, up = margins(row, 1 << 23 - b)[3:]
            loss -= 1280 / len(rows) * log((min(Q - up - 8 * BETA, 8 * (G - c0 + B) - 6) - max(lo + 8 * BETA, 8 * (G + r0 - c0 - B) + 7 * n1)) / Q)
            lo, up = margins(row, 1 << 23 - bw, 1)[3:]
            size = [min(Q - up - 16 * BETA, 8 * G + 16 * (GAMMA2 - BETA - c2) - w1)
                    - max(lo + 16 * BETA, 8 * G + 16 * (r2 - c2 - GAMMA2 + BETA) + 15 * n1 + 1 - w1) for w1 in range(16)]
            low -= 1536 / len(rows) * log(sum(size) / 16 / Q)
        p, blocks = 0.99 * exp(-loss - low), 3 if form == "three stages" else 1
        rounds = 1 + sum(exp(-low * i / blocks) for i in range(blocks)) + (0 if form == "no reuse" else 0.99 * exp(-low))
        print(f"{name}, {form}: matrix {key}, b {b}, b' {bw}, W {w}, R0 {r0}, c0 {c0}, W' {w2}, R0' {r2}, c0' {c2}, pass {p:.3f}, rounds {rounds / p + 1:.1f}"
              + (f", hand-off below {n1 * (8 * w - 1) + 1}" if form == "no reuse" else ""))


class Field:  # GF(2^m) with the embedding of three bits by the points 0, 1 and infinity, scaled so that (1, 1, 1) goes to 1
    def __init__(s, m, poly):
        s.m, s.poly, s.size = m, poly, 1 << m
        raw = lambda x: x[0] | (x[0] ^ x[1] ^ x[2]) << 1 | x[2] << 2
        one = raw((1, 1, 1))
        s.image = {x: s.mul(raw(x), s.inv(one)) for x in itertools.product((0, 1), repeat=3)}
        s.square = s.mul(one, one)

    def mul(s, x, y):
        r = 0
        for i in range(s.m):
            r ^= x << i if y >> i & 1 else 0
        for i in range(2 * s.m - 2, s.m - 1, -1):
            r ^= s.poly << i - s.m if r >> i & 1 else 0
        return r

    def power(s, x, n):
        r = 1
        for _ in range(n):
            r = s.mul(r, x)
        return r

    def inv(s, x): return s.power(x, s.size - 2)
    def trace(s, x):
        r = 0
        for _ in range(s.m):
            r, x = r ^ x, s.mul(x, x)
        return r

    def out(s, z):
        g = s.mul(z, s.square)
        return g & 1, bin(g & 31).count("1") & 1, g >> 4 & 1

    def share(s, secret, h, m):
        coef = [secret] + [rng.randrange(s.size) for _ in range(h)]
        points = []
        for x in range(1, m + 1):
            v = 0
            for c in reversed(coef):
                v = s.mul(v, x) ^ c
            points.append(v)
        return points

    def open(s, points, h):  # the value at 0 through the first h + 1 points, or None if the others do not fit
        def at(x):
            v = 0
            for i in range(1, h + 2):
                num = den = 1
                for j in range(1, h + 2):
                    if j != i:
                        num, den = s.mul(num, x ^ j), s.mul(den, i ^ j)
                v ^= s.mul(points[i - 1], s.mul(num, s.inv(den)))
            return v
        return at(0) if all(at(x) == points[x - 1] for x in range(h + 2, len(points) + 1)) else None


def rank2(rows):
    basis = []
    for v in rows:
        for u in basis:
            v = min(v, v ^ u)
        basis += [v] if v else []
    return len(basis)


print("\n4. Extracted wires and trace claims.")
for fld, m, h in ((Field(5, 0b100101), 25, 12), (Field(6, 0b1000011), 49, 24)):
    d, image = fld.m, set(fld.image.values())
    products = all(fld.out(fld.mul(u, v)) == tuple(a & b for a, b in zip(x, y)) for x, u in fld.image.items() for y, v in fld.image.items())
    theta = [next(t for t in range(fld.size) if all(fld.trace(fld.mul(t, z)) == fld.out(z)[i] for z in range(fld.size))) for i in range(3)]
    outside = [t for t in range(1, fld.size) if all(fld.trace(fld.mul(t, z)) == 0 for z in image)]
    print(f"GF({fld.size}): out(in(x) in(y)) = xy {products}; the bits of out are traces, with theta = {theta}; {len(outside)} nonzero theta vanish on the image")
    dealt = [[rng.choice(sorted(image)) for _ in range(d)] for _ in range(m)]  # each dealer deals d wires
    weight = [[fld.power(i + 1, o) for i in range(m)] for o in range(m - h)]
    plain = tensored = 0
    for o in range(m - h):
        v = 0
        for i in range(m):
            v ^= fld.mul(weight[o][i], dealt[i][0])
        plain += v not in image
        for r in range(d):  # row r of the binary matrix of each weight
            v = 0
            for i in range(m):
                for c in range(d):
                    v ^= dealt[i][c] if fld.mul(weight[o][i], 1 << c) >> r & 1 else 0
            tensored += v not in image
    full = 0
    for _ in range(20):
        honest = rng.sample(range(m), m - h)
        rows = [sum((fld.mul(weight[o][i], 1 << c) >> r & 1) << (n * d + c) for n, i in enumerate(honest) for c in range(d))
                for o in range(m - h) for r in range(d)]
        full += rank2(rows) == d * (m - h)
    print(f"   outputs outside the image: {plain} of {m - h} by weights in the field, {tensored} of {d * (m - h)} by their binary matrices;"
          f" full rank on {full} of 20 sets of honest dealers")
    # A claim on 30 bits in 10 shared wires, with weights of k = 24 bits.
    k, small, few = 24, 7, 3
    bits = [tuple(rng.getrandbits(1) for _ in range(3)) for _ in range(10)]
    wires = [fld.share(fld.image[x], few, small) for x in bits]
    zero = [z for z in range(fld.size) if fld.trace(z) == 0]

    def claim(flip, late):
        blind = [fld.share(rng.choice(zero), few, small) for _ in range(k)]
        lam = [[rng.getrandbits(k) for _ in range(3)] for _ in bits]
        said = [list(x) for x in bits]
        said[0][0] ^= flip
        y = 0
        for l, x in zip(lam, said):
            for a, v in zip(l, x):
                y ^= a if v else 0
        if late:  # a dealer that sees the weights first puts the error into the traces of its blinds
            one = next(z for z in range(fld.size) if fld.trace(z))
            blind = [[p ^ (one if lam[0][0] >> s & 1 else 0) for p in b] for s, b in enumerate(blind)]
        for s in range(k):
            points = list(blind[s])
            for l, w in zip(lam, wires):
                t = 0
                for i in range(3):
                    t ^= theta[i] if l[i] >> s & 1 else 0
                points = [p ^ fld.mul(t, x) for p, x in zip(points, w)]
            value = fld.open(points, few)
            if value is None or fld.trace(value) != y >> s & 1:
                return False
        return True
    print(f"   trace claims that pass, of 20: {sum(claim(0, 0) for _ in range(20))} true, {sum(claim(1, 0) for _ in range(20))} with one false bit,"
          f" {sum(claim(1, 1) for _ in range(20))} with one false bit and blinds chosen after the weights")

print("\n5. Terms, as log2, with the union U over sets of at most h helpers.")
for m, h in ((13, 6), (25, 12), (31, 15), (49, 24), (63, 31)):
    rows, k, k0, k2 = (11, 290, 256, 260) if m <= 31 else (12, 324, 257, 258)
    u = log2(sum(comb(m, j) for j in range(h + 1)))
    print(f"M {m}, h {h}: U {u:.1f}; per batch: {rows} rows {u + rows * log2(2 / Q):.1f}, exponent in GF(2^{k}) {u + 67 - k:.1f}, ANDs {u - k0:.1f};"
          f" per call: tree {u + log2(3) - k:.1f}; per key: form of the second key {u - k2:.1f};"
          f" nine rows {u + 9 * log2(2 / Q):.1f}, exponent in GF(2^256) {u + 67 - 256:.1f}")
print("second key: elements", -(-2048 // 52), "of GF(2^260),", -(-2048 // 43), "of GF(2^258); bytes", -(-2048 // 52) * 260 // 8, "and", -(-2048 // 43) * 258 // 8)


def carries(steps, outs, target):
    """Finds the fewest public carries into the lowest places of the chain's additions that add target[r] to row r."""
    rhs = dict(steps)
    inside = lambda t, name: 1 if t == name else 0 if t[0] == "d" else sum(c * inside(u, name) for c, u in rhs[t])
    reach = {tuple(0 for _ in outs): ()}  # what carries into shared sums add to the rows, with the fewest sums that give it
    for name, _ in steps:
        v = [sum(c * inside(t, name) for c, t in o) for o in outs]
        for got, used in list(reach.items()):
            more = tuple(a + c for a, c in zip(got, v))
            if more not in reach or len(reach[more]) > len(used) + 1:
                reach[more] = used + (name,)
    fits = [(len(used) + sum(target) - sum(got), used, [t - a for t, a in zip(target, got)]) for got, used in reach.items()
            if all(0 <= t - a < len(o) for t, a, o in zip(target, got, outs))]
    return min(fits)[1:] if fits else None


def ripple(x, y, carry, ands):
    """Adds words of pairs (bit, secret), lowest place first. A carry takes an AND when two of its three inputs are secret."""
    out, c = [], (carry, False)
    for place, (a, b) in enumerate(zip(x, y)):
        known = [v for v, secret in (a, b, c) if not secret]
        out.append((a[0] ^ b[0] ^ c[0], len(known) < 3))
        ands[0] += len(known) < 2 and place + 1 < len(x)
        c = (a[0] + b[0] + c[0] >> 1, len(known) < 2 or len(known) == 2 and known[0] != known[1])
    return out


def run_bits(steps, outs, words, places, shared, own, addend=None):
    """Runs the chain place by place, with carries into the named shared sums and into the first own[r] additions of row r."""
    ands = [0]
    term = lambda c, w: ([(0, False)] * (abs(c) - 1) + [(v ^ (c < 0), secret) for v, secret in w])[:places]
    bits = lambda w, secret: [(w >> i & 1, secret) for i in range(places)]
    val = {("d", j): bits(w, True) for j, w in enumerate(words)}
    for name, ((c1, t1), (c2, t2)) in steps:
        val[name] = ripple(term(c1, val[t1]), term(c2, val[t2]), int(name in shared), ands)
    sums = []
    for r, o in enumerate(outs):
        acc = term(o[0][0], val[o[0][1]])
        for i, (c, t) in enumerate(o[1:]):
            acc = ripple(acc, term(c, val[t]), int(i < own[r]), ands)
        if addend and addend[r]:
            acc = ripple(acc, bits(addend[r] % (1 << places), False), 0, ands)
        sums.append(sum(v << i for i, (v, _) in enumerate(acc)))
    return sums, ands[0]


print("\n6. The addend of the nonce as carries into the lowest places of the chain's additions, on words of 23 places.")
places = 23
for key, (dealers, steps, outs, rows, e) in SHORT.items():
    addend = [margins(r, 1)[2] + s for r, s in zip(rows, e)]
    shared, own = carries(steps, outs, addend)
    none, flipped = [0] * len(rows), set(shared) ^ {steps[0][0]}
    wrong = Counter()
    for _ in range(100):
        words = [rng.getrandbits(places) for _ in dealers]
        want = [(sum(c * w for c, w in zip(r, words)) + margins(r, 1)[2]) % (1 << places) for r in rows]
        for name, form in (("carries", (shared, own)), ("flipped", (flipped, own)), ("added", ((), none, addend))):
            wrong[name] += sum(a != b for a, b in zip(run_bits(steps, outs, words, places, *form)[0], want))
    ands = [run_bits(steps, outs, words, places, *form)[1] for form in ((shared, own), ((), none), ((), none, addend))]
    print(f"{key}: addends {addend}; carries into shared sums {[i for _, i in shared]}, into each row's own additions {own}; wrong sums of {100 * len(rows)}:"
          f" {wrong['carries']}, {wrong['flipped']} with one carry flipped, {wrong['added']} by one more addition;"
          f" ANDs {ands[0]}, {ands[1]} with no carry, {ands[2]} by one more addition")
