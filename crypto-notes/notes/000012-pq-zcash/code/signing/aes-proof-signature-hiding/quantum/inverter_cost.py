# The circuits by which the inverter of Theorem 5 answers a query (section S2, "The inverter's cost").
# We build them gate by gate, run them on basis states, and count gates and depth.
# Prices follow ePrint 2019/1146: X, H and CNOT are one gate of depth 1, and AND is 15 gates of depth 8.
# Undoing an AND by measurement is charged 6 gates of depth 6.
import random
from functools import cache
from math import ceil, log2

PRICE = {'x': (1, 1), 'cx': (1, 1), 'and': (15, 8), 'unand': (6, 6)}
UNDO = {'x': 'x', 'cx': 'cx', 'and': 'unand', 'unand': 'and'}
lg = lambda n: (n - 1).bit_length()


class Circuit:
    """A list of stages that run one after another. A stage is (gates, k): its depth has k terms that
    grow as lg of the number of entries, so that the depth can be carried to sizes too large to build."""

    def __init__(self):
        self.wires, self.stages = 0, []

    def new(self, n=None):
        self.wires += n or 1
        return list(range(self.wires - n, self.wires)) if n else self.wires - 1

    def stage(self, k=0):
        self.stages.append(([], k))

    def gate(self, *g):
        self.stages[-1][0].append(g)

    def undo(self, start, end=None):
        """Appends the inverse of stages start..end-1."""
        for gates, k in self.stages[start:end][::-1]:
            self.stages.append(([(UNDO[g[0]],) + g[1:] for g in gates[::-1]], k))

    def fan(self, w, n):
        """n copies of wire w, w among them, by doubling."""
        out = [w]
        while len(out) < n:
            for c in out[: n - len(out)]:
                out.append(self.new())
                self.gate('cx', c, out[-1])
        return out

    def fold(self, regs):
        """Xors all the registers into the first, along a tree."""
        step = 1
        while step < len(regs):
            for i in range(0, len(regs) - step, 2 * step):
                for a, b in zip(regs[i], regs[i + step]):
                    self.gate('cx', b, a)
            step *= 2

    def xor_of(self, wires, target):
        """target ^= the xor of the wires."""
        n = len(self.stages)
        self.stage(1), self.fold([[w] for w in wires])
        self.stage(), self.gate('cx', wires[0], target)
        self.undo(n, n + 1)

    def toffoli(self, a, b, t):
        u = self.new()
        self.gate('and', a, b, u), self.gate('cx', u, t), self.gate('unand', a, b, u)

    def all_of(self, wires):
        """A wire that holds the AND of the wires."""
        while len(wires) > 1:
            nxt = wires[len(wires) & ~1 :]
            for a, b in zip(wires[::2], wires[1::2]):
                nxt.append(self.new())
                self.gate('and', a, b, nxt[-1])
            wires = nxt
        return wires[0]

    def run(self, val, ones):
        """Runs many basis states at once: bit i of val[w] is wire w in case i."""
        val += [0] * (self.wires - len(val))
        for gates, _ in self.stages:
            for g in gates:
                if g[0] == 'x':
                    val[g[1]] ^= ones
                elif g[0] == 'cx':
                    val[g[2]] ^= val[g[1]]
                else:
                    want = val[g[1]] & val[g[2]]
                    assert val[g[3]] == (0 if g[0] == 'and' else want)
                    val[g[3]] ^= want
        return val

    def cost(self):
        """Gates, depth, and the number of terms in the depth that grow as lg of the size."""
        total = depth = 0
        for gates, _ in self.stages:
            free = {}
            for g in gates:
                n, d = PRICE[g[0]]
                t = max(free.get(w, 0) for w in g[1:]) + d
                free.update((w, t) for w in g[1:])
                total += n
            depth += max(free.values(), default=0)
        return total, depth, sum(k for _, k in self.stages)


def record(s, a, n):
    """One query to the record: s places (flag, point of a bits, value of n bits), sorted by point, empty
    places last and zero, the last place empty. If route is set, xors y into the value at point x."""
    C = Circuit()
    x, y, route = C.new(a), C.new(n), C.new()
    v, d, eta = C.new(s), [C.new(a) for _ in range(s)], [C.new(n) for _ in range(s)]
    gt, e = C.new(s), C.new()

    # 1. Compare. Each place now holds its point xor x; gt marks the places after x, and e says that x is present.
    C.stage(1)
    xs = list(zip(*[C.fan(w, s) for w in x]))
    C.stage()
    for j in range(s):
        for b in range(a):
            C.gate('cx', xs[j][b], d[j][b])
    tree = len(C.stages)
    C.stage()
    eq = []
    for j in range(s):
        for w in d[j]:
            C.gate('x', w)
        # (the points agree on these bits, the bit of x where they first differ); an empty place differs at the top
        row = [(v[j], C.new())] + list(zip(d[j], xs[j]))
        while len(row) > 1:
            nxt = []
            for (eh, sh), (el, sl) in zip(row[::2], row[1::2]):
                c, e2, s2 = C.new(3)
                C.gate('cx', eh, c), C.gate('cx', sh, sl)
                C.gate('and', eh, el, e2), C.gate('and', c, sl, s2), C.gate('cx', sh, s2)
                nxt.append((e2, s2))
            row = nxt + row[len(row) & ~1 :]
        eq.append(row[0])
    C.stage()
    for j, (e2, s2) in enumerate(eq):
        C.gate('x', e2), C.gate('x', s2), C.gate('and', e2, s2, gt[j]), C.gate('x', e2), C.gate('x', s2)
    C.xor_of([e2 for e2, _ in eq], e)
    C.undo(tree, tree + 1)

    # 2. Open a gap. If x is absent, clear the last place and move the marked places up by one.
    spread = len(C.stages)
    C.stage(), C.gate('x', e)
    C.stage(1)
    absent = C.fan(e, s)
    top = len(C.stages)
    C.stage()
    more = C.fan(absent[-1], a)
    C.stage()
    for b in range(a):
        C.toffoli(more[b], xs[-1][b], d[-1][b])
    C.gate('cx', more[0], gt[-1])
    C.undo(top, top + 1)
    place = [[v[j], gt[j]] + d[j] + eta[j] for j in range(s)]
    C.stage()
    move = C.new(s - 1)
    for j in range(s - 1):
        C.gate('and', gt[j], absent[j], move[j])
    copies = len(C.stages)
    C.stage()
    cs = [C.fan(w, a + n + 2) for w in move]
    C.stage()
    held = [C.new(a + n + 2) for _ in move]
    for j in range(s - 1):
        for c, w, h in zip(cs[j], place[j], held[j]):
            C.gate('and', c, w, h), C.gate('cx', h, w)
    C.stage()
    for j in range(s - 1):
        for c, w, h in zip(cs[j], place[j + 1], held[j]):
            C.gate('cx', h, w), C.gate('unand', c, w, h)
    C.undo(copies, copies + 1)
    C.stage()
    for j in range(s - 1):
        C.gate('unand', gt[j + 1], absent[j], move[j])
    C.undo(spread, spread + 2)

    # 3. Forget whether x was present. The place of x is the last unmarked one.
    C.stage()
    here = C.new(s)
    for j in range(s):
        C.gate('cx', gt[j], here[j])
    for j in range(s):
        C.gate(*(('cx', gt[j + 1], here[j]) if j < s - 1 else ('x', here[j])))
    pick = len(C.stages)
    C.stage()
    t = C.new(s)
    for j in range(s):
        C.gate('and', here[j], v[j], t[j])
    C.xor_of(t, e)
    C.undo(pick, pick + 1)
    zero = len(C.stages)
    C.stage()
    z = []
    for j in range(s):
        for w in eta[j]:
            C.gate('x', w)
        z.append(C.all_of(eta[j]))
    C.stage()
    for j in range(s):
        C.gate('cx', z[j], v[j]), C.gate('x', v[j])
    C.undo(zero, zero + 1)
    middle = len(C.stages)

    # 4. Write, and run steps 1 to 3 backward.
    C.stage()
    ry = C.new(n)
    for r, w, u in zip(C.fan(route, n), y, ry):
        C.gate('and', r, w, u)
    C.stage(1)
    ys = list(zip(*[C.fan(w, s) for w in ry]))
    C.stage()
    hs = [C.fan(w, n) for w in here]
    C.stage()
    for j in range(s):
        for b in range(n):
            C.toffoli(hs[j][b], ys[j][b], eta[j][b])
    C.undo(middle, middle + 3)
    C.undo(0, middle)
    return C, (x, y, route, v, d, eta)


def table(entries, a, n, c=32, g=32):
    """One lookup in a classical table of (point, value) pairs. Xors into hit whether x is in the table,
    and into out its value. A tree on the bits where points differ selects the only candidate."""
    C = Circuit()
    x, hit, out = C.new(a), C.new(), C.new(n)
    levels, level = [], [sorted(entries)]
    while any(len(p) > 1 for p in level):
        split = []
        for p in level:
            if len(p) > 1:
                b = a - (p[0][0] ^ p[-1][0]).bit_length()
                k = next(i for i, q in enumerate(p) if q[0] >> (a - 1 - b) & 1)
                split.append((p, b, p[:k], p[k:]))
        levels.append(split)
        level = [h for _, _, lo, hi in split for h in (lo, hi)]
    C.stage(1)
    uses = [0] * a
    for split in levels:
        for _, b, _, _ in split:
            uses[b] += 1
    copies = [C.fan(x[b], max(1, uses[b])) for b in range(a)]
    C.stage()
    flag = {tuple(sorted(entries)): C.new()}
    C.gate('x', C.wires - 1)
    for split in levels:
        C.stage()
        for p, b, lo, hi in split:
            f, r = flag.pop(tuple(p)), C.new()
            C.gate('and', f, copies[b].pop(), r), C.gate('cx', r, f)
            flag[tuple(lo)], flag[tuple(hi)] = f, r
    w = a + n
    m = max(g, ceil(w / c))
    C.stage()
    rows = [(p << n | val, C.fan(f, ceil(w / m))) for ((p, val),), f in flag.items()]
    C.stage()
    regs = []
    for i in range(0, len(rows), g):
        regs.append(C.new(w))
        for time in range(m):  # entry u writes bit (u + time) mod m of each block, so no two meet
            for u, (bits, fs) in enumerate(rows[i : i + g]):
                for k, f in enumerate(fs):
                    b = k * m + (u + time) % m
                    if b < w and bits >> (w - 1 - b) & 1:
                        C.gate('cx', f, regs[-1][b])
    C.stage(1), C.fold(regs)
    C.stage()
    for b in range(a):
        C.gate('cx', x[b], regs[0][b]), C.gate('x', regs[0][b])
    same = C.fan(C.all_of(regs[0][:a]), n)
    middle = len(C.stages)
    C.stage(), C.gate('cx', same[0], hit)
    for b in range(n):
        C.toffoli(same[b], regs[0][a + b], out[b])
    C.undo(0, middle)
    return C, (x, hit, out), len(levels)


def slices(numbers, width):
    return [sum((u >> (width - 1 - b) & 1) << i for i, u in enumerate(numbers)) for b in range(width)]


def test_record(s, a, n, cases):
    C, (x, y, route, v, d, eta) = record(s, a, n)
    near = lambda base: base ^ random.choice([0, 1 << random.randrange(a), random.getrandbits(a)])
    runs = []
    for _ in range(cases):
        base = random.getrandbits(a)
        D = {near(base): random.randrange(1, 2**n) for _ in range(random.randrange(s))}
        p = near(base)
        runs.append((D, p, random.choice([D.get(p, 0), random.getrandbits(n)]), random.getrandbits(1)))

    def layout(which):
        val = [0] * C.wires
        lists = []
        for D, p, u, r in runs:
            E = dict(D)
            if which:
                E[p] = E.get(p, 0) ^ u * r
            E = sorted(q for q in E.items() if q[1])
            lists.append(E + [None] * (s - len(E)))
        for wires, numbers in (
            [(x, [r[1] for r in runs]), (y, [r[2] for r in runs]), ([route], [r[3] for r in runs])]
            + [([v[j]], [E[j] is not None for E in lists]) for j in range(s)]
            + [(d[j], [(E[j] or (0, 0))[0] for E in lists]) for j in range(s)]
            + [(eta[j], [(E[j] or (0, 0))[1] for E in lists]) for j in range(s)]
        ):
            for w, u in zip(wires, slices(numbers, len(wires))):
                val[w] = u
        return val

    return C.run(layout(0), 2**cases - 1) == layout(1)


def test_table(N, a, n, cases):
    T = {random.getrandbits(a): random.getrandbits(n) for _ in range(N)}
    C, (x, hit, out), height = table(T.items(), a, n)
    ps = [random.choice(list(T)) ^ random.choice([0, 1 << random.randrange(a)]) for _ in range(cases)]
    val = [0] * C.wires
    for w, u in zip(x, slices(ps, a)):
        val[w] = u
    want = list(val)
    for w, u in zip([hit] + out, slices([p in T for p in ps], 1) + slices([T.get(p, 0) for p in ps], n)):
        want[w] = u
    return C.run(val, 2**cases - 1) == want, C.cost(), height


@cache
def record_cost(a, n=256):
    """(gates per place, depth at one place, terms in lg s)."""
    (g2, d2, k), (g4, d4, _) = record(2, a, n)[0].cost(), record(4, a, n)[0].cost()
    assert d4 - d2 == k
    return (g4 - g2) / 2, d2 - k, k


def entry_gates(a, n, stored, c=32, g=32):
    """Gates of a lookup per entry, when half the bits of the point and of a stored value are set."""
    w = a + n
    return 2 * (ceil(w / max(g, ceil(w / c))) - 1) + a + n * stored + 2 * w / g + 25


def table_depth(N, height, a, n, c=32, g=32):
    w = a + n
    m = max(g, ceil(w / c))
    test = 2 + 8 * lg(a) + lg(n) + 16 + lg(n) + 6 * lg(a) + 2
    return 2 * (lg(N) + 1 + lg(ceil(w / m)) + m + lg(ceil(N / g))) + 16 * height + test


def calls(suite, N, ht, l):
    """The calls that verify one signature, apart from sid: (bits of the point, count, stored digest).
    Each column has its own path, which is the most that a signature can need."""
    d = 8 + l - 1
    messages = [12, 5 * (d + 1), 6] + [4] * 5 + [2, 10] + [2] * 5 + [4] * 3 + [2 * d]  # words, S1 part 5
    if suite == 'C':
        chain = sum(ceil((w + 1) / 8) for w in messages)
        return [(832, 2 * l + l * ht + (N >> ht) // 2 + chain, 0), (832, l, 1)], 832
    head = 64 + 256  # role and offset; sid or the state
    pieces = [w for m in messages for w in ([116, m - 116] if m > 116 else [m])]
    root = head + 256 * (N >> ht)
    return [(head + 64 * 23, l, 1), (head + 512, l * ht, 0), (root, 1, 0)] + [
        (head + 64 * w, 1, 0) for w in pieces
    ], root


SETS = ((3328, 7, 15), (1024, 6, 20))
# allowance: reading the address, comparing nonces, steering the answer
ROUTE_GATES, ROUTE_DEPTH = 2**16, 2**9


@cache
def per_signature(suite):
    """Over the two sets: the most entries, gates per lookup and widest entry, and the widest recorded point."""
    out = []
    for s in SETS:
        rows, a = calls(suite, *s)
        out.append(
            (
                sum(k for _, k, _ in rows),
                sum(k * entry_gates(b, 256, st, c=ceil((b + 256) / 34)) for b, k, st in rows),
                max(b for b, _, _ in rows),
                a,
            )
        )
    return tuple(map(max, zip(*out)))


def added(Q, layers, q, qram, suite='C'):
    """The gates and the depth that the inverter adds to an adversary with Q queries in this many layers."""
    entries, gates, widest, a = per_signature(suite)
    place, depth, k = record_cost(a)
    N = 1 if qram else int(entries * q)
    look = table_depth(N, 0 if qram else lg(N) + 17, widest, 256, c=ceil((widest + 256) / 34)) + ROUTE_DEPTH
    return (
        Q * (place * Q / 2 + (0 if qram else gates * q) + ROUTE_GATES),
        Q * (depth + k * max(1, log2(Q))) + layers * look,
    )


if __name__ == '__main__':
    random.seed(1)
    print('The record: correct on all cases, with every other wire back at zero')
    for s, a, n, cases in ((2, 3, 2, 2000), (5, 4, 2, 4000), (8, 5, 3, 4000), (13, 9, 4, 4000), (6, 832, 256, 500)):
        print(f'  {s} places, points of {a} bits, values of {n}, {cases} cases: {test_record(s, a, n, cases)}')
    place, depth, k = record_cost(832)
    print(f'  832 and 256 bits: {place:.0f} gates per place, depth {depth} + {k} lg s')
    for s in (8, 16, 32):
        g, d, _ = record(s, 832, 256)[0].cost()
        print(f'    built at s = {s}: {g} gates, depth {d}; formula {depth + k * lg(s)}')

    print('The table')
    for N, a, n, cases in ((50, 8, 3, 2000), (256, 832, 256, 500), (2048, 832, 256, 500)):
        ok, (g, d, _), height = test_table(N, a, n, cases)
        print(
            f'  {N} draws, points of {a} bits, {cases} cases: {ok}; height {height}, {g / N:.0f} gates per entry '
            f'(formula {entry_gates(a, n, 1):.0f}), depth {d} (formula {table_depth(N, height, a, n)})'
        )
    print(f'  log2 Pr[height above lg N + 17] at N = 2^102: at most {102 + log2(3.5) - 17 * 18 / 2:.1f}')

    for suite in 'CP':
        entries, gates, widest, a = per_signature(suite)
        place, depth, k = record_cost(a)
        print(
            f'Suite {suite}: {entries} entries and 2^{log2(gates):.2f} gates per signature; '
            f'record of {a}-bit points, 2^{log2(place):.2f} gates per place'
        )
        print(f'  depth of the record at s = 2^64: {depth + 64 * k}')
        for x, qram in ((94, False), (64, False), (94, True)):
            look = added(2, 1, 2**x, qram, suite)[1] - added(2, 0, 2**x, qram, suite)[1]
            print(f'  depth of a lookup, q = 2^{x}, {"with" if qram else "no"} QRAM: {look}')
