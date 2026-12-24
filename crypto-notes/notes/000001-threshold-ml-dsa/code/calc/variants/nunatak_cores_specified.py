"""The programs of specs/nunatak-cores.md in the clear: chains, ranges, circuits, bounds for honest runs and tails of samplers.

Run:  python3 nunatak_cores_specified.py

It serves proofs/nunatak-cores-programs.md. A wire is a Python integer with one bit for each lane, beside the round after which it stands.
"""
import random
from fractions import Fraction
from itertools import combinations, product
from math import comb, log2

Q, G, BETA, GAMMA1 = 8380417, 523776, 196, 1 << 19
G2, BOUND, bad = G // 2, GAMMA1 - BETA - 1, []
rnd = random.Random(1)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def chain(text):
    """Additions as in the tables, where a leading minus stands for the bar."""
    return [[(abs(int(w)), -1 if w.startswith("-") else 1) for w in a.split()] for a in text.split(",") if a.strip()]


def one_line(f):
    return f + 1, [], [[(i, 1) for i in range(f + 1)]]


CODES = {
    ("seeds", 4): (9, chain("1 2,4 5,7 8"), chain("10 6 11,9 3 -10,0 -9 11")),
    ("seeds", 6): (13, chain("4 5,6 7,8 9,10 11,12 16,3 13"), chain("14 15 17,2 17 18,1 13 15 -16,0 14 -10 18")),
    ("seeds", 8): (17, chain("0 1,2 3,5 6 7,8 9,14 15 16,20 13,12 22,17 -10"), chain("10 11 21 23,4 19 -20 21,18 23 24,19 22 -24")),
    ("slots", 2): (4, [], chain("1 2 3,0 -1 3")),
    ("slots", 3): (6, chain("0 1,2 3,4 5"), chain("7 8,6 -7")),
    ("slots", 4): (7, chain("0 1,2 3,4 5"), chain("8 9 6,7 -8 6")),
    ("slots", 8): (14, chain("1 2 3,5 6,7 8,9 10,11 12,18 13,15 16"), chain("17 19 20,14 4 13 -20,0 -14 -15 19")),
    ("serac", 8): (20, chain("2 3,4 5,6 7 8,9 10,11 12,13 14,17 18 19,21 -24,16 26,25 15,0 27"),
                   chain("24 28 29,22 23 27,20 -21 -25 28,1 26 30,23 -29 -30")),
}
# f: exact (b, b', b2), (W, I, W', I'), coarse (b, b', b2), r
SEEDS = {1: ((18, 15, 14), (288, 1, 18, 1), (18, 16, 5), 10), 2: ((19, 15, 14), (288, 1, 18, 1), (18, 16, 5), 10),
         3: ((19, 14, 14), (180, 1, 27, 1), (19, 17, 5), 10), 4: ((20, 15, 13), (180, 1, 27, 1), (19, 17, 5), 10),
         6: ((20, 15, 13), (126, 1, 18, 2), (20, 18, 6), 10), 8: ((20, 16, 14), (72, 4, 9, 2), (20, 18, 5), 11)}
SLOTS = {2: ((20, 15, 14), (288, 1, 18, 1), (19, 17, 5), 10), 3: ((20, 15, 14), (144, 2, 18, 1), (20, 18, 6), 10),
         4: ((20, 16, 14), (144, 2, 9, 2), (20, 18, 6), 10), 8: ((20, 17, 16), (72, 4, 9, 2), (20, 19, 6), 11)}
ROWS = [(f"seeds f={f}", f, 1, CODES.get(("seeds", f), one_line(f)), v) for f, v in SEEDS.items()]
ROWS += [(f"slots f={f}", f, f + 1, CODES["slots", f], v) for f, v in SLOTS.items()]
ROWS += [(f"turns f={f}", f, f + 1, one_line(f), v) for f, v in SLOTS.items() if f <= 4]


def matrix(code):
    """E, and n_c for each line."""
    d, inner, lines = code
    rows, zeros = [[int(i == j) for j in range(d)] for i in range(d)], [0] * d
    for a in inner + lines:
        rows.append([sum(s * rows[w][j] for w, s in a) for j in range(d)])
        zeros.append(sum(s * zeros[w] + min(s, 0) for w, s in a))
    return rows[d + len(inner):], [-z for z in zeros[d + len(inner):]]


def rank(m):
    m, r = [list(x) for x in m], 0
    for c in range(len(m[0])):
        at = next((i for i in range(r, len(m)) if m[i][c] % Q), None)
        if at is None:
            continue
        m[r], m[at] = m[at], m[r]
        for i in range(r + 1, len(m)):
            if m[i][c] % Q:
                a, b = m[r][c], m[i][c]
                m[i] = [(a * x - b * y) % Q for x, y in zip(m[i], m[r])]
        r += 1
        if r == len(m):
            break
    return r


def up(a, b):
    return -(-a // b)


def ranges(code, b, sixteen):
    out, cell = [], 1 << (23 - b)
    for row, c in zip(*matrix(code)):
        p, n = sum(max(x, 0) for x in row), sum(max(-x, 0) for x in row)
        out.append((up(((p + n * cell) << b) - c * Q, 1 << b) + sixteen, up(((p * cell + n) << b) + (c - 1) * Q, 1 << b)))
    return out


class Clear:
    def __init__(self, lanes):
        self.all, self.kept = (1 << lanes) - 1, 0

    def word(self, values, n, ready):
        return [(sum((v >> i & 1) << l for l, v in enumerate(values)), ready) for i in range(n)]

    def xor(self, a, b):
        return a[0] ^ b[0], max(a[1], b[1])

    def no(self, a):
        return a[0] ^ self.all, a[1]

    def times(self, a, p):
        return a[0] & p[0], max(a[1], p[1])

    def keep(self, products, linear=(0, 0)):
        x, r = linear
        for a, b in products:
            x, r = x ^ a[0] & b[0], max(r, a[1], b[1])
        self.kept += 1
        return x, r + 1

    def add(self, columns):
        """Algorithm 1."""
        columns, n = [list(c) for c in columns], len(columns)
        for i in range(n - 2):
            col = columns[i]
            while len(col) > 1:
                take = lambda: col.pop(min(range(len(col)), key=lambda k: (col[k][1], k)))
                x, y = take(), take()
                if col:
                    z = take()
                    columns[i + 1].append(self.keep([(self.xor(x, z), self.xor(y, z))], z))
                    col.append(self.xor(self.xor(x, y), z))
                else:
                    columns[i + 1].append(self.keep([(x, y)]))
                    col.append(self.xor(x, y))
        out = []
        for i in range(n):
            s, products = columns[i][0], []
            for x in columns[i][1:]:
                products.append((x, s))
                s = self.xor(s, x)
            if i == n - 2 and products:
                columns[n - 1].append(self.keep(products))
            out.append(s)
        return out

    def lines(self, code, words, further):
        words, out = list(words), []
        cols = lambda a: [[self.no(words[w][i]) if s < 0 else words[w][i] for w, s in a] for i in range(len(words[0]))]
        for a in code[1]:
            words.append(self.add(cols(a)))
        for a, more in zip(code[2], further):
            c = cols(a)
            for e, bits in enumerate(more):
                c[len(c) - len(more) + e] += bits
            out.append(self.add(c))
        return out

    def carry(self, y, j, carried=False):
        """Step 5 of Algorithm 2 for the pairs, which a carried block brings, and step 6 of Algorithm 3."""
        pairs, out = [self.keep([(y[2 * i], y[2 * i + 1])]) for i in range(len(y) // 2)], None
        pairs = [(x, 0 if carried else r) for x, r in pairs]
        for i in range(up(len(y), 2)):
            if 2 * i + 1 < len(y):
                t = self.xor(pairs[i], self.times(y[2 * i], j[2 * i + 1]))
                g = self.xor(self.times(t, j[2 * i]), self.times(y[2 * i + 1], j[2 * i + 1]))
                p = self.xor(t, self.times(self.xor(y[2 * i + 1], j[2 * i + 1]), j[2 * i]))
            else:
                g, p = self.times(y[2 * i], j[2 * i]), self.xor(y[2 * i], j[2 * i])
            out = g if i == 0 else self.keep([(p, out)], g)
        return out


def number(digits, lane):
    return sum((d[0] >> lane & 1) << i for i, d in enumerate(digits))


def gamma(b):
    return b - (b >> 10)


def claims(low, high, a, tau):
    """The claims of step 2 of Algorithm 2 on bits l_e, h_e and a_e."""
    bit = lambda x, e: x >> e & 1
    o = [bit(a, e) ^ bit(high, e) ^ bit(low, e) for e in range(tau)]
    return o[0] == 0 and all(o[e] == ((1 ^ bit(high, e - 1) ^ o[e - 1]) & (bit(low, e - 1) ^ o[e - 1])) ^ o[e - 1] for e in range(1, tau))


def dealt(b, row, lane):
    """23 bits for each dealer: uniform, or at the ends of a cell, so that the gaps of Lemma 3 on cores add up."""
    out, cell = [], 1 << (23 - b)
    for x in row:
        v = rnd.getrandbits(23)
        if lane % 4 == 1:
            v = (v | cell - 1 | 1023) if x > 0 else v & ~(cell - 1) & ~1023 | rnd.getrandbits(1) << 22
        if lane % 4 == 2:
            v = (v & ~(cell - 1) & ~1023 | 1 << 22) if x > 0 else v | cell - 1 | 1023
        if lane % 64 == 3:
            v = rnd.choice([0, 1023, 1024, (1 << 23) - 1, (1 << 23) - 1024])
        out.append(v)
    return out


def item(code, b, tau, t, lanes):
    """Algorithm 2 on any bits with true ties and claims. It gives the circuit, and for each line the residues, digits and dithers."""
    c, (e, _), out = Clear(lanes), matrix(code), []
    bits = [dealt(b, e[l // 4 % len(e)], l) for l in range(lanes)]
    words = []
    for i in range(code[0]):
        ready = 0 if len(e) == 1 and i == code[0] - 1 else 1
        words.append(c.word([(x[i] >> (23 - b)) | (-gamma(x[i]) % (1 << tau)) << b for x in bits], b + tau, ready))
    u = [[[rnd.getrandbits(3) for _ in range(lanes)] for _ in range(t)] for _ in e]
    further = [[[c.word(x, 3, 0)[k] for x in u[r]] for k in range(3)] if tau == 3 else [] for r in range(len(e))]
    for r, digits in enumerate(c.lines(code, words, further)):
        xi = [sum(s * gamma(v) for s, v in zip(e[r], x)) % Q for x in bits]
        out.append((xi, digits, [sum(x[l] for x in u[r]) for l in range(lanes)]))
    return c, out


def lift(residue, low, arc, k):
    """The lift n = X - q arc modulo kq, nearest to [0, q), for X with this residue and with low modulo k."""
    x = residue + Q * ((low - residue) % k)
    n = (x - Q * arc) % (k * Q)
    return n if n < k * Q // 2 else n - k * Q


def grid(d, b2):
    j = ((d << (b2 + 5)) + Q) // (2 * Q)
    return j, Fraction(16 * d) - Fraction(j * Q, 1 << b2)


def rounds_and_lifts(f, code, digits, r, exact, lanes=1024):
    """Slack of the lifts against their ranges, least over lanes and lines, and the round of the tags."""
    (b, bp, b2), t, slack = digits, f + 1, []
    c, lines = item(code, b, 3, t, lanes)
    opened = 1 + max(d[1] for _, ds, _ in lines for d in ds[b:])
    for (xi, ds, u), (lo, hi) in zip(lines, ranges(code, b, 0)):
        n = [lift(xi[l], u[l], number(ds[b:], l), 8) for l in range(lanes)]
        slack += [min(n) + lo, Q + hi - 1 - max(n)]
    c, lines, last = *item(code, bp, 4, t, lanes), 0
    known = opened if exact else opened + 1
    for (xi, ds, _), (lo, hi) in zip(lines, ranges(code, bp, 0 if exact else 16)):
        if exact:
            d = [rnd.choice([0, Q - 1, rnd.randrange(Q), rnd.randrange(Q)]) for _ in range(lanes)]
            j, rest = zip(*(grid(x, b2) for x in d))
            x0 = [16 * x for x in d]
        else:
            j = [rnd.choice([0, (1 << b2 + 4) - 1, rnd.getrandbits(b2 + 4), rnd.getrandbits(b2 + 4)]) for _ in range(lanes)]
            rest, x0 = [0] * lanes, [16 * ((Q - 1) >> r) * (x << (r - b2 - 4)) for x in j]
        u = [[rnd.getrandbits(4) for _ in range(lanes)] for _ in range(t)]
        cols = [[ds[bp + e]] + [c.word(x, 4, 0)[e] for x in u] for e in range(4)]
        cols[0].append(c.carry(ds[bp - b2:bp], c.word(j, b2, known)))
        w = c.add(cols)
        last = max(last, 1 + max(x[1] for x in w))
        n = [lift((xi[l] + x0[l]) % Q, sum(x[l] for x in u), (number(w, l) + (j[l] >> b2)) % 16, 16) - rest[l] for l in range(lanes)]
        slack += [min(n) + lo, Q + hi - max(n) - Fraction(1, 1 << 20)]
    return min(slack), last


def tag_round(f, code, digits, exact, joint, new_nonce, new_block):
    """The round of the tags, where carried wires stand from the start."""
    (b, bp, b2), t = digits, f + 1
    opened = 1 + max(d[1] for _, ds, _ in item(code, b, 3, t, 4)[1] for d in ds[b:]) if new_nonce else 0
    known = max(opened, 1 + joint) if exact else opened + 1
    c, lines = item(code, bp, 4, t, 4)
    last = 0
    for _, ds, _ in lines:
        ds = ds if new_block else [(x, 0) for x, _ in ds]
        cols = [[ds[bp + e]] + [(0, 0)] * t for e in range(4)]
        cols[0].append(c.carry(ds[bp - b2:bp], [(0, known)] * b2, not new_block))
        last = max(last, 1 + max(x[1] for x in c.add(cols)))
    return last


def error_ends(t, r, r2):
    """The ends of epsilon in an honest run of the coarse form."""
    cell, gap = (Q - 1) >> r, 1 << (r - r2)
    shift, half = (t % 2 - (r2 < r)) * (cell // 2), gap // 2
    return (-4 * t + shift - t * (cell - 1) + cell * (t // 2 + half - gap + 1), 4 * t + Fraction(15 * t, 16) + shift + cell * (t // 2 + half) + t)


def high_low(x):
    x %= Q
    low = x % G
    low -= G * (low > G2)
    return (0, low - 1) if x - low == Q - 1 else ((x - low) // G, low)


def use_hint(h, x):
    high, low = high_low(x)
    return (high + (1 if low > 0 else -1)) % 16 if h else high


def honest(t, r, r2, n=20000):
    """Honest cut places: the formula for epsilon, its mean, and the hint that leads back to w_1."""
    cell, gap, inv, good, total = (Q - 1) >> r, 1 << (r - r2), pow(16, -1, Q), True, 0
    shift, (lo, hi) = (t % 2 - (r2 < r)) * (cell // 2), error_ends(t, r, r2)
    for _ in range(n):
        ay, xi, m, u = rnd.randrange(Q), rnd.randrange(Q), sum(rnd.randint(-4, 4) for _ in range(t)), sum(rnd.getrandbits(4) for _ in range(t))
        d = [rnd.randrange(Q - 1) for _ in range(t - 1)]
        d.append((ay + m + (u - xi) * inv + shift - sum(d)) % Q)
        if d[-1] == Q - 1:
            continue
        j = (sum(x // cell for x in d) + (1 << (r - 5)) + t // 2 + gap // 2) // gap % (1 << r2) * gap
        x = (xi + 16 * cell * j) % Q
        eps = ((x - u) * inv - ay - G2 + Q // 2) % Q - Q // 2 + Fraction(u, 16)
        w1, cs2, ct0 = (u - x) % 16, rnd.choice([-BETA, BETA]), rnd.choice([-1, 1]) * 49 * 4096
        good &= lo <= eps <= hi
        total += eps
        if 16 * BETA <= x - 16 * cs2 < Q - 16 - 16 * BETA:
            w = ay - cs2 + ct0
            good &= use_hint(high_low(w)[0] != w1, w) == w1
    return good, float(total / n) / cell


def leaves_values(t, masks, b, bp, b2, code):
    w, i, w2, i2 = masks
    big, big2, good, edge = t * (w - 1) + w * (i - 1), t * (w2 - 1) + w2 * (i2 - 1), True, G2 - BETA
    for (lo, hi), (lo2, hi2) in zip(ranges(code, b, 0), ranges(code, bp, 0)):
        c0, c2 = (8 * big + 7 * t - hi + lo) // 16, (16 * big2 + 15 * t - hi2 + lo2) // 32
        good &= max(hi + 8 * BETA, 8 * (G + big - c0 - BOUND) + 7 * t) < min(Q - lo - 8 * BETA, 8 * (G - c0 + BOUND) - 6)
        for rest, w1 in product([-(Q >> (b2 + 1)) - 1, (Q >> (b2 + 1)) + 1], range(16)):
            low = max(0, rest + hi2 + 16 * BETA, 15 * t + 1 - 16 * (edge - big2 + c2) + 8 * G - w1)
            v = low + w1 - 8 * G
            good &= low < min(Q, rest + Q - lo2 - 16 * BETA) and up(v - 15 * t, 16) - big2 + c2 > -edge and v // 16 + c2 < edge
    return good and 16 * big2 + 15 * t >= 188 and w * i % 9 == 0 and w2 * i2 % 9 == 0 and i & (i - 1) == 0 and i2 & (i2 - 1) == 0


def in_range(w):
    """The inputs for v name the values of [0, W_1) and no other, and the printed rule reaches each of them."""
    odd = w >> ((w & -w).bit_length() - 1)
    n = (odd - 1).bit_length()
    last = odd - (1 << n - 1)
    named = {x % (1 << n - 1) + last * (x >> n - 1) for x in range(1 << n)}
    return named == set(range(odd)) and n <= 8 and all(0 <= v - last * (v >= 1 << n - 1) < 1 << n - 1 for v in range(odd))


def by_slot(places, lines, slots):
    groups = up(places, lines)
    each = up(groups, slots)
    return [[l for l in range(places) if l % groups // each == s] for s in range(slots)]


def short(trials, need, p):
    """The chance of fewer than need successes."""
    return sum(comb(trials, k) * p ** k * (1 - p) ** (trials - k) for k in range(need))


def bits(x):
    return log2(x.numerator) - log2(x.denominator)


print("1. gates")
check("gamma maps 23 bits onto [0, q), and xi - B q / 2^23 lies in (-1, 1)",
      all(0 <= gamma(b) < Q and -(1 << 23) < (gamma(b) << 23) - b * Q < 1 << 23 for b in range(1 << 23))
      and all(gamma(min(x + x // 1023, (1 << 23) - 1)) == x for x in range(Q)))
check("the claims hold exactly for a = h - l modulo 8 and 16",
      all(claims(l, h, a, tau) == (a == (h - l) % (1 << tau)) for tau in (3, 4) for l, h, a in product(range(1 << tau), repeat=3)))
good = True
for n, words, more in [(2, 3, 1), (3, 3, 1), (4, 2, 1), (4, 1, 2), (5, 2, 0)]:
    cases = list(product(range(1 << n), repeat=words + more))
    c = Clear(len(cases))
    ws = [c.word([x[k] for x in cases], n, k % 2) for k in range(words + more)]
    out = c.add([[w[i] for w in ws] for i in range(n)])
    good &= all(number(out, l) == sum(x) % (1 << n) for l, x in enumerate(cases))
check("Algorithm 1 adds modulo 2^n, on all inputs of five small shapes", good)
good = True
for n in range(1, 8):
    cases = list(product(range(1 << n), repeat=2))
    c = Clear(len(cases))
    out = c.carry(c.word([y for y, _ in cases], n, 0), c.word([j for _, j in cases], n, 0))
    good &= all(out[0] >> l & 1 == (y + j) >> n for l, (y, j) in enumerate(cases))
check("the carry in groups of two, on all inputs of 1 to 7 digits", good)

print("2. chains: dealers, lines, entries, n_c")
for (kind, f), code in CODES.items():
    e, nc = matrix(code)
    full = all(rank([[row[j] for j in keep] for row in e]) == len(e) for keep in combinations(range(code[0]), code[0] - f))
    room = 2 * f + 1 if kind == "seeds" else 3 * f + 1
    check(f"{kind} f={f}: D={code[0]}, k'={len(e)}, n_c={nc}; entries in 0, 1, -1; rank k' off any f columns",
          full and code[0] <= room and all(abs(x) <= 1 for row in e for x in row))
check("one line: the f families and U_0 hold each set of f holders once, for N up to 13",
      all(sum(all(p in u for p in range(i)) and i not in u for i in range(f)) + (set(u) == set(range(f))) == 1
          for f in (1, 2, 3, 4) for n in range(2 * f + 1, 14) for u in combinations(range(n), f)))

print("3. rows: widest ranges of a nonce and of a block, least slack of a lift, last round of the tags on new and carried items")
for name, f, slots, code, (exact, masks, coarse, r) in ROWS:
    t = f + 1
    for form, digits in (("coarse", coarse), ("exact", exact)):
        (b, bp, b2), is_exact = digits, form == "exact"
        first, second = ranges(code, b, 0), ranges(code, bp, 0 if is_exact else 16)
        slack, last = rounds_and_lifts(f, code, digits, r, is_exact)
        last = max([last] + [tag_round(f, code, digits, is_exact, masks[1] * masks[3] > 1, *new) for new in product([0, 1], repeat=2)])
        good = slack >= 0 and b2 <= bp and all(x >= 0 for p in first + second for x in p) and last <= 35
        if is_exact:
            good &= leaves_values(t, masks, b, bp, b2, code) and in_range(masks[0]) and in_range(masks[2])
            good &= 8 * t * masks[0] + 8 * masks[0] * masks[1] < Q
        else:
            good &= max(map(sum, first)) <= 8000 and max(map(sum, second)) < Q - 64 and 5 <= r <= 11 and r - 2 <= b2 + 4 <= r
            good &= min(lo for lo, _ in second) >= 16
        check(f"{name} {form}: {max(map(sum, first))}, {max(map(sum, second))}; {float(slack):.1f}; {last}", good)

print("4. honest runs of the coarse form: ends of epsilon, its mean in cells")
check("hints lead back while |epsilon| < 61,000, and |z| < gamma_1 - beta up to T = 31",
      G2 - BETA + 61000 + 49 * 4096 < G - 1 and G - BETA + 31 * 7 / 8 + 4 * 31 + 1 < GAMMA1 - BETA)
for t, r, r2 in sorted({(f + 1, v[3], v[2][2] + 4) for _, f, _, _, v in ROWS}):
    (lo, hi), (good, mean) = error_ends(t, r, r2), honest(t, r, r2)
    check(f"T={t}, r={r}, r2={r2}: {lo} to {float(hi):.0f}; {mean:+.2f}", good and max(-lo, hi) <= ((Q - 1) >> r + 1) * (t + (1 << r - r2) - 1) + 6 * t < 28700 and abs(mean) < 0.03)

print("5. slots: places of the least slot for items of 1,280, 1,536, 512 and 256 places; elements of K' at 1, 3 and 6 stages")
for name, f, slots, code, _ in ROWS:
    if slots > 1:
        cut = [by_slot(n, len(code[2]), slots) for n in (1280, 1536, 512, 256)]
        words = [sum(up(4 * st * len(x), 256) for x in c) for st, c in zip((1, 3, 6), cut[1:])]
        check(f"{name}: {[min(map(len, c)) for c in cut]}; {words}", all(min(map(len, c)) > 0 for c in cut) and all(24 <= w <= 27 for w in words))
check("a dealer has at most 3 * 64 * 2,816 < 2^20 numbers", 3 * 64 * 2816 < 1 << 20)

print("6. key generation and the check")
check("s = (a^3)^1862315 is a cube root of a^3, and 1898495^2 = -3", 3 * 1862315 == 2 * (Q - 1) // 3 + 1 and (1898495 ** 2 + 3) % Q == 0)
a = 5
w = pow(10, (Q - 1) // 3, Q)
trits = set()
for k in range(3):
    x = a * pow(w, k, Q) % Q
    s = pow(pow(x, 3, Q), 1862315, Q)
    y = x * pow(s, -1, Q) % Q
    trits.add((y - y * y) * pow(1898495, -1, Q) % Q)
check("the three roots of one cube give the trits -1, 0 and 1", trits == {0, 1, Q - 1})
call = 14 * (Fraction(1, 1 << 256) + Fraction(1, Q ** 11))
link = Fraction(1, Q ** 9) + Fraction((Q + 1) << 43, (1 << 256) - 1)
check(f"eps_call = 2^{bits(call):.3f}, eps_link = 2^{bits(link):.3f}", call < Fraction(1, 1 << 249) and link < Fraction(1, 1 << 190))

print("7. samplers and spares that run out, log2 of the chance")
tail = 11 * short(962, 256, Fraction(9, 16))
check(f"ExpandS, 11 polynomials of 481 bytes: {bits(tail):.2f}", tail < Fraction(1, 1 << 253))
tail = 30 * short(336, 256, Fraction(Q, 1 << 23))
check(f"ExpandA, 30 entries of 336 candidates: {bits(tail):.1f}", tail < Fraction(1, 1 << 500))
state = [Fraction(1)] + [Fraction(0)] * 49
for _ in range(248):
    state = [state[n] * (1 if n == 49 else Fraction(48 - n, 256)) + (state[n - 1] * Fraction(207 + n, 256) if n else 0) for n in range(50)]
tail = 1 - state[49]
check(f"SampleInBall, 256 bytes: {bits(tail):.1f}", tail < Fraction(1, 1 << 400))
for name, n in (("key generation, 5,632 trits", 5632), ("the largest batch of the exact form", 64 * (2 * 1280 + 1536))):
    print(f"     over eight zeros, {name}: {bits(comb(n + 8, 9) * Fraction(1, Q ** 9)):.1f}")
print(f"     a coin of a level meets a node, in either ring: {bits(15 * (Fraction(1, 1 << 256) + Fraction(1, Q ** 11))):.1f}")
print("all checks hold" if not bad else "a check failed")
