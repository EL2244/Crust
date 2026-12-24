#!/usr/bin/env python3
"""The rules L1 to L5 on the eleven layouts of the unaided Moulin engine (specs/moulin-unaided-engine.md, sections 5.2 to 5.4).

Run: python3 engine_layout_rules.py
It places each value slot by slot by the rule of section 5.3, and runs each program of Table 6 at one holder of all values.
A formula carries its value, the last round and the last place in the order of Lemma 1 of proofs/moulin-unaided-engine.md at which a mask
that it reads is tied, and marks for candidates, bl and R. A linear map counts as reading all its inputs, and the entries of a block as reading
all sources of the block, so a formula reads at least what the specification lets it read. Each opening is tested as it is made.
It compares the places with a copy of the closed forms in Lean and with the hashes that the crate pins, and the opened values on four tapes
with the crate's vectors. All views are true ones. Each of L1 to L5, items 1 to 6 and the comparisons has at least one planted fault.
All arithmetic is on integers. Only the standard library is used.
"""
import hashlib
import random
import sys
from array import array

N, Q = 16384, 8380417
P = 240 * Q * 2**13 + 1
HALF, INV2 = P // 2, (P + 1) // 2
FIRST, LATER, MASK, BARE, SQM, FACTOR, COPY, R, BL, M2, SIGN, LAST, TRIT = range(1, 14)
TIES = {LATER, MASK, SQM, FACTOR, COPY, R}
WT = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
WT2 = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
TH = (35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929, 34757904388039, 34331561979729,
      33479753327689, 31783118078596, 28444844837152, 22182373592940, 14379542418763, 2514429550063)
CUBE, ROOT3, RT = 3661460056747, 15615747618011, pow(7, (P - 1) // 512, P)
SETS = {"key": [((5, 20), (181888, 3184000000))], "lopsided key": [((4, 20), (205062, 2441406250)), ((5, 30), (250040, 3600000000))]}


class Broken(Exception):
    pass


def need(holds, rule):
    if not holds:
        raise Broken(rule)


class Layout:
    """Section 5.3. An address is N times the number of a ciphertext plus the slot."""

    def __init__(self, kind, plant=None):
        self.kind, self.na = kind, kind if isinstance(kind, int) else 0
        na, wd = self.na, 3 if self.na else 2
        self.role, self.rows, taken = bytearray(200 * N), {}, bytearray(8 * N)

        def lay(name, k, places):
            for v in places:
                need(not taken[v], "L2")
                taken[v] = 1
            self.rows[name] = (k, list(places))
        if not na:
            rows = [(("conv", g), 1283) for g in range(7)] + [(("sd", g), 3) for g in range(4)]
            rows += [(("key", j), 9) for j in range(982)] if kind == "reshare" else [(("bits",), 2)] + [(("t", g), 8) for g in range(512)]
            v = 0
            for name, k in rows + [(("prod",), 2946)]:
                lay(name, k, range(v, v + (k + 1) // 2))
                v += (k + 1) // 2
            widths = [2] * (v // N + 1)
            twins = {"key": [("gamma", 1408), ("trit", 5632)], "lopsided key": [("gamma", 1408)], "reshare": []}[kind]
            plain = [(BL, 6), (M2, 2946)] if kind == "reshare" else [(R, 5895 if plant != "too many plain values" else 40000), (BL, 6)]
            runs = [] if kind == "reshare" else [(SIGN, 30984 + (12544 if kind != "key" else 0)), (SQM, 649)]
        else:
            for j in range(982):
                lay(("key", j), 9, range(3 * j, 3 * j + 3))
            for i in range(na):
                v = N * ((i + 3) // 12) + 1363 * ((i + 3) % 12) + (plant == "second stack one place up" and i >= 9)
                lay(("test", i), 3201, range(v, v + 1067))
                lay(("cell", i), 120, range(v + 1067, v + 1107))
                for d in range(256):
                    lay(("digit", i, d), 3, [v + 1107 + d])
            grid = (na + 2) // 12 + 1
            left = [v for v in range(grid * N) if not taken[v]] + list(range(grid * N, 8 * N))
            lay(("prod",), 2946, left[:982])
            at = 981 if plant == "a cover row on the product row" else 982
            for i in range(na):
                for j in range(429):
                    lay(("cover", i, j), 1, [left[at + 429 * i + j]])
            widths = [3] * grid + [1] * max(0, left[at + 429 * na - 1] // N + 1 - grid)
            twins, plain = [("entry", 2816 * na), ("last", 2816 * na)], [(M2, 2946)]
            runs = [(SIGN, 21 * 11264)] * (na // 4) + [(SIGN, 764), (SQM, 1165)] * na
        self.widths, self.first = widths, [sum(3 + w for w in widths[:s]) for s in range(len(widths) + 1)]
        for name, (k, places) in self.rows.items():
            for u in range(len(places)):
                for l in range(3):
                    self.put(self.key(name, u, l), LATER if u else FIRST)
            for i in range(k):
                bare = name[0] in ("sd", "digit") or (name[0], i // 1280) == ("conv", 1) or (name[0], i // 3) == ("key", 0) or name[0] == "cover" and name[2] < 3
                self.put(self.mask(name, i), BARE if bare else MASK)
        n = self.first[-1]
        self.copies, self.copy = n, {}
        for i in range(na):
            for k in range(2816):
                a = N * (n + k % 3) + self.mask(("test", i), k) % N
                need(self.copy.setdefault(a, k) == k, "L2")
                self.role[a] = COPY
        n += 3 if na else 0
        spare = [(v, l) for v in range(len(widths) * N) if not taken[v] for l in range(widths[v // N])]
        if plant == "spare positions sorted by index":
            spare.sort(key=lambda x: x[::-1])
        self.twin, used, rest = {}, 0, 0
        for name, count in twins:
            out = self.twin[name] = []
            for t in range(count):
                if name != "last" and used < len(spare):
                    v, l = spare[used]
                    used += 1
                    a = N * (self.first[v // N] + l) + v % N
                    b = a + 3 * N
                else:
                    a = N * (n + 2 * (rest // N)) + rest % N
                    b = a + N if plant != "right factors one slot up" else a + N + 1 - N * (rest % N == N - 1)
                    rest += 1
                out.append((a, b))
        self.twins_at, n = n, n + 2 * -(-rest // N)
        if plant == "plain values ahead of twins":
            self.plain = self.fill(plain, [a for a in range(n * N) if not self.role[a]])
        for name, out in self.twin.items():
            for a, b in out:
                self.put(a, LAST if name == "last" else FACTOR)
                self.put(b, TRIT if name == "trit" else FACTOR)
        if plant != "plain values ahead of twins":
            self.plain = self.fill(plain, [a for a in range(n * N) if not self.role[a]])
        want, have, self.squared = sum(c for _, c in runs), 0, []
        for j in range(n):
            part = self.role[N * j:N * j + N]
            if LAST in part or TRIT in part or part.count(0) >= 5461 and have < want:
                self.squared.append(j)
                have += part.count(0)
        self.cts = n - (-max(0, want - have) // N)
        self.squared += range(n, self.cts)
        self.free = [a for j in self.squared for a in range(N * j, N * j + N) if not self.role[a]][:want]
        self.runs = self.fill(runs, self.free)
        f = self.first
        self.pairs = [(f[s] + l, f[s] + 3 + g) for s, w in enumerate(widths) for g in range(w) for l in range(3)]
        self.pairs += [(f[s] + 3 + g, self.copies + g) for s, w in enumerate(widths) if w == 3 for g in range(3)]
        self.pairs += [(j, j + 1) for j in range(self.twins_at, n, 2)] + [(j, j) for j in self.squared]
        if plant == "a pair twice":
            self.pairs.append(self.pairs[0][::-1])
        if plant == "four more pairs":
            self.pairs += [(0, 1), (0, 2), (1, 2), (3, 4)]
        if plant == "sources of signs are not squared":
            self.pairs.remove((2, 2))
        self.shown = (SIGN, LAST, TRIT) if plant == "squares of trits open" else (SIGN, LAST)
        self.paired = {tuple(sorted(p)) for p in self.pairs}
        deg = [0] * self.cts
        for a, b in self.pairs:
            deg[a] += 1
            deg[b] += 1
        sums = [0] * self.cts
        for a, b in self.pairs:
            sums[a] += deg[b]
            sums[b] += deg[a]
        self.row_sum = max(sums)
        need(self.cts <= 176 and len(self.pairs) <= 192 and len(self.paired) == len(self.pairs) and self.row_sum <= 24, "L1")

    def put(self, a, role):
        need(not self.role[a], "L2")
        self.role[a] = role

    def fill(self, groups, slots):
        need(len(slots) >= sum(c for _, c in groups), "L2")
        out, k = [], 0
        for role, count in groups:
            out.append(slots[k:k + count])
            for a in out[-1]:
                self.put(a, role)
            k += count
        return out

    def key(self, name, u, l):
        v = self.rows[name][1][u]
        return N * (self.first[v // N] + l) + v % N

    def mask(self, name, i):
        places = self.rows[name][1]
        w = self.widths[places[0] // N]
        v = places[i // w]
        return N * (self.first[v // N] + 3 + i % w) + v % N

    def opened(self):
        """The opened slots, counted through the pairs."""
        return [N * p + c for p, (a, b) in enumerate(self.pairs) if a == b for c in range(N) if self.role[N * a + c] in self.shown]


def lean_agrees(L):
    """The closed forms of lean/MoulinUnaided/Layout/Placing.lean give the same addresses."""
    na, c = L.na, 3 if L.na else 2
    nb, full = na // 4, (na + 2) // 12
    gap = lambda w: (6551 if L.kind == "key" else 9412) + w if not na else 2946 + w if w < 1143 else \
        N * ((w - 1143) // 28) + 16356 + (w - 1143) % 28 if w - 1143 < 28 * full else N * full + 1363 * (na + 3 - 12 * full) + w - 1143 - 28 * full
    gaps = N - gap(0) if not na else 1143 + 28 * full + N - 1363 * (na + 3 - 12 * full)
    rowed = 2946 // c + 429 * na
    covers = (max(0, rowed - gaps) + N - 1) // N
    first = lambda s: (3 + c) * min(s, full + 1) + 4 * max(0, s - full - 1)
    at = lambda v, j: N * (first(v // N) + j) + v % N
    start = lambda i: N * ((i + 3) // 12) + 1363 * ((i + 3) % 12)
    row = {"prod": lambda x, u: gap(u), "cover": lambda x, u: gap(2946 // c + 429 * x[1] + x[2] + u), "key": lambda x, u: 3 * x[1] + u if na else 4502 + 5 * x[1] + u,
           "conv": lambda x, u: 642 * x[1] + u, "sd": lambda x, u: 4494 + 2 * x[1] + u, "bits": lambda x, u: 4502 + u, "t": lambda x, u: 4503 + 4 * x[1] + u,
           "test": lambda x, u: start(x[1]) + u, "cell": lambda x, u: start(x[1]) + 1067 + u, "digit": lambda x, u: start(x[1]) + 1107 + x[2] + u}
    ok = all(L.mask(x, i) == at(row[x[0]](x, i // c), 3 + i % c) for x, (k, _) in L.rows.items() for i in range(k))
    ok &= all(L.key(x, u, l) == at(row[x[0]](x, u), l) for x, (k, v) in L.rows.items() for u in range(len(v)) for l in range(3))
    copies = first(full + 1 + covers)
    blind, each = 7040 if L.kind == "key" else 11264 * nb, c if rowed <= gaps else 1
    spare, tw = min(blind, each * (gaps + N * covers - rowed)), copies + (3 if na else 0)
    twin = lambda t, s: at(gap(rowed + t // each), t % each + 3 * s) if t < spare else N * (tw + 2 * ((t - spare) // N) + s) + (t - spare) % N
    ok &= [p for out in L.twin.values() for p in out] == [(twin(t, 0), twin(t, 1)) for t in range(blind + 11264 * nb)]
    ok &= L.copy == {N * (copies + k % 3) + 1363 * ((i + 3) % 12) + k // 3: k for i in range(na) for k in range(2816)}
    table = {"key": ([2, 3, 4], 1), "reshare": ([], 0), 4: ([6, 7, 8, 9], 13), 8: ([7, 8, 10, 11, 12, 13, 15], 27), 12: ([15, 17, 19], 45),
             16: ([11, 19, 21, 23, 25, 26], 59), 20: ([13, 14, 23, 25, 27, 29, 31, 32], 73), 24: ([16, 17, 27, 29, 31, 33, 35], 89),
             28: ([17, 19, 20, 33, 35, 37, 39, 41], 103), 32: ([35, 37, 39, 41, 43, 45], 120)}
    old, new = table[L.kind]
    top = tw + 2 * ((blind - spare + 11264 * nb + N - 1) // N)
    pairs = [(first(s) + l, first(s) + 3 + j) for s in range(full + 1 + covers) for j in range(c if s <= full else 1) for l in range(3)]
    pairs += [(first(s) + 3 + j, copies + j) for s in range(full + 1) for j in range(3) if na] + [(j, j + 1) for j in range(tw, top, 2)]
    return ok and L.pairs == pairs + [(j, j) for j in old + list(range(top, top + new))]


def lean_blind(tag):
    """Kind.blindNo: the place of a square mask in its run."""
    kind, c, r, u = tag
    if kind == "join":
        return [648 + 12 * c, 835 + 105 * c][r] + u
    if kind in ("pair U", "pair try", "pair key", "gram"):
        return {"pair U": 23 * c, "pair try": 276 + 22 * c, "pair key": 22 * c, "gram": 318}[kind] + u
    base = {"th": (320, 672, 1045, 1120, 1150), "try": (606, 815, 1110, 1146, 1163), "key": (132, 258, 445, 475, 487), "cap": (493, 577, 617, 637, 645)}
    return base[kind][r] + ((22, 11, 5, 2, 1) if kind == "th" else (21, 10, 5, 2, 1))[r] * c + u


# Hashes of pairs, opened slots and free slots in code/moulin/unaided/src/placement/tests.rs, and for the standard key the lines of vectors/layouts.txt
CRATE = {"lopsided key": "adf3917424971766 b3612b5b7cd7036b a842424b8f57cec3", "reshare": "10858ad9b4c2f05c a7ffc6f8bf1ed766 a7ffc6f8bf1ed766",
         4: "3bfebde6de6bef8b 9357e9caa22ea170 239a6a65670f29e2", 8: "d6686c80fd568aa2 8fca59db22dcd228 a5d0f2320e8e2556",
         12: "cabe99efb3a4b99c a5d930517ba864b9 a7c63527f06a3022", 16: "ef5a648174271be8 1e35fb77fd94333f 201e313c5b986fd3",
         20: "396ecfdce898c0cf 615cd84046ec0146 0d8f3fb97e482d09", 24: "b30467c511cc403d 48e1b105a53b11cf eb31a0642bb74360",
         28: "6eb10ceb52224534 34a1a182286b6e0d 500816c7216613e1", 32: "101cf5d99a728c7d 5b4427b1d3c7a236 42d396afe0f6c209"}
digest = lambda v: hashlib.sha3_256(array("Q", v).tobytes()).hexdigest()[:16]


def crate_agrees(L, opened):
    if L.kind != "key":
        return " ".join(digest(v) for v in ([x for p in L.pairs for x in p], opened, L.free)) == CRATE[L.kind]
    ends, seen = [], set(opened)
    for a in opened:
        if a % N == 0 or a - 1 not in seen:
            ends.append(L.cts * N + a)
        if a % N == N - 1 or a + 1 not in seen:
            ends.append(L.cts * N + a + 1)
    return digest(ends) == "9477e41a23021181" and [x for p in L.pairs for x in p] == [0, 3, 1, 3, 2, 3, 0, 4, 1, 4, 2, 4, 2, 2, 3, 3, 4, 4, 5, 5]


def fft(v, w):
    if len(v) == 1:
        return v
    e, o, out, t = fft(v[::2], w * w % P), fft(v[1::2], w * w % P), [0] * len(v), 1
    for k in range(len(e)):
        out[k], out[k + len(e)], t = (e[k] + t * o[k]) % P, (e[k] - t * o[k]) % P, t * w % P
    return out


TWIST = [pow(RT, i, P) for i in range(256)]
UNTWIST = [pow(256 * t, -1, P) for t in TWIST]
ntt = lambda x: fft([a * t % P for a, t in zip(x, TWIST)], RT * RT % P)          # entry k is the value at RT^(2k+1)
intt = lambda y: [a * t % P for a, t in zip(fft(y, pow(RT, -2, P)), UNTWIST)]
SQUARES = {a * a % 43 for a in range(1, 43)}
H44 = [[1 if a == b or a == 0 else -1 if b == 0 else 1 if (b - a) % 43 in SQUARES else -1 for b in range(44)] for a in range(44)]


def mix(en):
    """(H44 x H256) en."""
    rows = [en[256 * a:256 * a + 256] for a in range(44)]
    for v in rows:
        h = 1
        while h < 256:
            for i in range(0, 256, 2 * h):
                a, b = v[i:i + h], v[i + h:i + 2 * h]
                v[i:i + h], v[i + h:i + 2 * h] = [x + y for x, y in zip(a, b)], [x - y for x, y in zip(a, b)]
            h *= 2
    cols = list(zip(*rows))
    return [sum(h * x for h, x in zip(H44[a], col)) % P for a in range(44) for col in cols]


def negacyclic(a, b):
    out = [0] * 512
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return [out[i] - out[i + 256] for i in range(256)]


conj = lambda a: [a[0]] + [-x for x in a[:0:-1]]
F_BL, F_R, ZERO = 1 << 12, 1 << 13, (0, 0, 0, 0)
ROUND = 10**7


def lin(terms, c=0):
    v, r, p, f = c, 0, 0, 0
    for k, x in terms:
        v += k * x[0]
        r, p, f = max(r, x[1]), max(p, x[2]), f | x[3]
    return v % P, r, p, f


def mapped(fn, xs):
    """A linear map: each output reads all inputs."""
    _, r, p, f = lin((0, x) for x in xs)
    return [(v, r, p, f) for v in fn([x[0] for x in xs])]


class Run:
    def __init__(self, L, seed, picks=(), plant=None, vec=None):
        self.L, self.picks, self.plant, self.rnd, self.vec = L, picks, plant, random.Random(seed), vec
        size = L.cts * N
        self.val = array("Q", tape(vec.name, size) if vec else (self.rnd.randrange(1, P) if x else 0 for x in L.role[:size]))
        self.tied, self.early, self.pos, self.flag = bytearray(size), bytearray(size), array("Q", bytes(8 * size)), array("H", bytes(2 * size))
        self.round, self.seq, self.count, self.summed, self.next, self.diff = 3, 0, {}, set(), {}, {}
        self.count[1] = sum(L.role.count(x) for x in L.shown)
        self.same, self.roles = True, set()

    def rd(self, a):
        if not self.tied[a]:
            self.early[a] = 1
        return self.val[a], self.tied[a], self.pos[a], self.flag[a]

    def pr(self, a, b):
        need(a % N == b % N and (min(a, b) // N, max(a, b) // N) in self.L.paired, "L4")
        need(a != b or self.L.role[a] not in self.L.shown, "L3")
        x, y = self.rd(a), self.rd(b)
        return x[0] * y[0] % P, max(x[1], y[1]), max(x[2], y[2]), x[3] | y[3]

    def sign(self, a):
        need(self.L.role[a] == SIGN and (a // N, a // N) in self.L.paired, "L3")
        need(a not in self.roles, "item 1")
        self.roles.add(a)
        x = self.rd(a)
        return (1 if x[0] <= HALF else P - 1,) + x[1:]

    def bit(self, a):
        x = self.sign(a)
        return (int(x[0] == 1),) + x[1:]

    def force(self, at, r):
        for j, a in enumerate(at):
            x = self.rnd.randrange(1, HALF)
            self.val[a] = x if r >> j & 1 else P - x

    def held(self, at):
        return sum((self.val[a] <= HALF) << j for j, a in enumerate(at))

    def step(self, n):
        if n == 4 and self.vec:
            self.vec[3, 1] = [self.val[N * self.L.pairs[o // N][0] + o % N]**2 % P for o in self.L.opened()]
        self.round, self.seq = n, 0

    def note(self, entry, value):
        if self.vec:
            self.vec.setdefault((self.round, entry), []).append(value)
        return value

    def show(self, entry, x, cand=None):
        """The tests on each opened value. It gives the place in the order."""
        self.seq += 1
        self.count[entry] = self.count.get(entry, 0) + 1
        p = ROUND * self.round + self.seq
        if entry in (14, 21, 23) and cand in self.picks and self.plant != "no move in the order":
            p = 11 * ROUND + 10**5 * self.round + self.seq
        need(x[1] < self.round, "L5")
        for c in self.picks:
            own = cand == c and entry in (14, 21, 23, 24)
            need(entry > 24 or own or not x[3] >> c & 1, "L5")
            need(entry > 24 or own and entry != 24 or not x[3] >> 6 + c & 1, "L5")
            need(p > 11 * ROUND + 2 or entry == 24 or not x[3] >> c & 1, "item 2")
        need(x[2] < p, "item 2")
        need(entry == 2 or not x[3] & (F_BL | F_R), "item 3")
        return p

    def tie(self, entry, x, m, cand=None):
        need(self.L.role[m] in TIES and not self.tied[m] and not self.early[m], "L5")
        self.pos[m], self.tied[m] = self.show(entry, x, cand), self.round
        if cand is not None and entry in (14, 21):
            self.flag[m] = 1 << 6 + cand
        return self.note(entry, (x[0] - self.val[m]) % P)

    def bare(self, entry, x, cand=None):
        need(entry in (5, 23, 24), "item 6")
        if entry == 24:
            need(cand not in self.summed, "L5")
            self.summed.add(cand)
        self.show(entry, x, cand)
        return self.note(entry, x[0])

    def square(self, entry, x, run, tag, cand=None):
        """Ties x now, and gives a function that forms the result."""
        k = self.next.get(run, 0)
        self.next[run] = k + (self.plant != "a square mask serves twice" or k != 7)
        self.same &= k == lean_blind(tag)
        m = self.L.runs[run][k]
        t = self.tie(entry, x, m, cand)
        return lambda: lin(((2 * t, self.rd(m)), (1, self.pr(m, m))), t * t)

    def conj(self, entry, x, y, run, tag, cand=None):
        s = self.square(entry, lin(((1, x), (1, y))), run, tag, cand)
        return lambda: lin(((INV2, s()), (P - INV2, x), (P - INV2, y)))

    def product(self, t, u, l, r):
        return lin(((t, self.rd(r)), (u, self.rd(l)), (1, self.pr(l, r))), t * u)

    def keys(self):
        """Entry 3."""
        L = self.L
        later = sorted((v, x, u) for x, (k, places) in L.rows.items() for u, v in enumerate(places) if u)
        for _, x, u in later:
            if self.plant == "a void attempt keeps its keys shut" and x == ("cell", 2):
                continue
            for l in range(3):
                self.diff[L.key(x, u, l)] = self.tie(3, self.rd(L.key(x, 0, l)), L.key(x, u, l))

    def row(self, entry, name, at, xs):
        return [self.tie(entry, x, self.L.mask(name, at + i)) for i, x in enumerate(xs)]

    def keyed(self, name, i, l, t=0):
        """Coordinate l of the first key times the value that mask i carries."""
        L = self.L
        m = L.mask(name, i)
        k = L.key(name, i // L.widths[L.rows[name][1][0] // N], l)
        return lin(((1, self.pr(k, m)), (self.diff.get(k, 0), self.rd(m)), (t, self.rd(L.key(name, 0, l)))))

    def tagged(self, ties):
        """The key of the product row times each of 982 elements."""
        out = []
        for j in range(982):
            z = [[self.keyed(("prod",), 3 * j + b, l, ties[3 * j + b]) for b in range(3)] for l in range(3)]
            out += [lin((7 if l + b > 2 else 1, z[l][b]) for l in range(3) for b in range(3) if (l + b) % 3 == c) for c in range(3)]
        return out

    def segments(self, bits, prods, k):
        segs = []
        for d in reversed(range(len(prods))):
            lo, hi, m, digit = bits[2 * d], bits[2 * d + 1], prods[d], k >> 2 * d & 3
            hot = [lin(((-1, lo), (-1, hi), (1, m)), 1), lin(((1, lo), (-1, m))), lin(((1, hi), (-1, m))), m]
            segs.append((lin([(0, m)] + [(1, h) for h in hot[:digit]]), hot[digit]))
        return segs

    def merge(self, entry, segs, run, kind, c, r, cand=None):
        """One round of Less. It gives a function that forms the next segments."""
        ands = [(self.conj(entry, segs[i][1], segs[i + 1][0], run, (kind, c, r, i), cand),
                 self.conj(entry, segs[i][1], segs[i + 1][1], run, (kind, c, r, i + 1), cand) if i + 2 < len(segs) else None) for i in range(0, len(segs) - 1, 2)]
        return lambda: [(lin(((1, segs[2 * i][0]), (1, a()))), b and b()) for i, (a, b) in enumerate(ands)] + segs[len(segs) - len(segs) % 2:]

    def sums(self, at):
        """Entry 2. Its reads of R are tested at the end."""
        bl = self.L.plain[0 if self.L.kind == "reshare" else 1]
        for a in bl:
            self.flag[a] = F_BL
        for a in bl:
            self.show(2, lin([(1, self.rd(a))] + [(self.rnd.randrange(P), (self.val[m], 0, 0, F_R)) for m in at]))

    def finish(self, counts, dealt=()):
        L = self.L
        need(all(self.tied[m] == 17 for m in dealt), "item 2")
        need(all(self.tied[a] == 4 for a in range(L.cts * N) if L.role[a] == LATER), "item 4")
        need(all(self.early[a] and not self.tied[a] for a in range(L.cts * N) if L.role[a] in (SIGN, LAST, TRIT)), "item 1")
        need(self.count == {k: v for k, v in counts.items() if v or k == 1}, "Table 6")
        for x, (k, _) in L.rows.items():
            for i in range(k):
                for l in range(3):
                    need(self.keyed(x, i, l)[0] == self.val[L.key(x, 0, l)] * self.val[L.mask(x, i)] % P, "item 5")


number = lambda bits: lin((1 << j, x) for j, x in enumerate(bits))
centre = lambda v: v if v <= HALF else v - P
slots = lambda xs: [y for b in range(0, len(xs), 256) for y in mapped(ntt, xs[b:b + 256])]


def times(a, b):
    z = [0] * 5
    for i in range(3):
        for j in range(3):
            z[i + j] += a[i] * b[j]
    return [(z[0] + 7 * z[3]) % P, (z[1] + 7 * z[4]) % P, z[2] % P]


def keygen(L, params, picks, plant=None, vec=None):
    X, wide = Run(L, "%s %s" % (params, picks), picks, plant, vec), L.kind != "key"
    (g1, g2), caps = params
    src, (dealt, bl) = L.runs[0], L.plain
    at = [src[len(src) - 264 + 44 * c:][:44] for c in range(6)]
    rs = [X.rnd.randrange(P) if c in picks or c > picks[1] and c % 2 else X.rnd.randrange(P, 2**44) for c in range(6)]
    for c in range(6):
        if not vec:
            X.force(at[c], rs[c])
        for a in at[c]:
            X.flag[a] = 1 << c
            if vec and not wide and c < 2:
                X.val[a] = (1, P - 1)[c]
    rs = [X.held(a) for a in at]
    for a in dealt:
        X.flag[a] = F_R
    kappa = [number([X.bit(a) for a in src[len(src) - 30984 + 20 * i:][:20]]) for i in range(1536)]
    bits, st = [[X.bit(a) for a in at[c]] for c in range(6)], {}

    def on_s():
        s = st["s"]
        for g in range(7):
            X.row(6, ("conv", g), 0, s[:1280])
        sh, wrap = slots(s), slots([lin(((1, s[1280 + i]), (Q, kappa[i * (plant != "one quotient mask for all")]))) for i in range(1536)])
        for j in range(512):
            X.row(7, ("t", j), 0, [sh[256 * b + j // 2] for b in range(5)] + [wrap[256 * (3 * (j % 2) + b) + j // 2] for b in range(3)])
        st["t8"] = [(X.tie(8, sh[256 * (t // 128) + t % 128], l), X.tie(8, sh[256 * (t // 128) + 255 - t % 128], r)) for t, (l, r) in enumerate(L.twin["gamma"])]

    def on_gamma():
        u = [X.product(*t, *lr) for t, lr in zip(st["t8"], L.twin["gamma"])]
        w = (g1 * g1, g2 * g2) if wide else (1, 16)
        half = [lin((w[b > 4], u[128 * b + k]) for b in range(11)) for k in range(128)]
        st["held"] = mapped(intt, half + half[::-1])[:128]
        st["gamma"] = [lin(((pow(w[0], -1, P), x),)) for x in st["held"]]
        st["hat"] = st["s"] + st["held"] + [ZERO, ZERO]
        st["t15"] = X.row(15, ("prod",), 0, st["hat"])
        if plant == "a value opens bare":
            X.bare(16, st["gamma"][1])
        st["sq"] = [X.square(16, x, 1, ("gram", 0, 0, i)) for i, x in enumerate(st["gamma"][1:])]

    def cubes():
        ys = [X.bare(5, lin(((t, X.rd(a)), (1, X.pr(l, a))))) for t, (l, a) in zip(t4, L.twin["trit"])]
        inv = pow(ROOT3 - ROOT3 * ROOT3, -1, P)
        st["later"] = lambda: [lin(((e * inv, X.rd(a)), (-e * e * inv, X.pr(a, a)))) for e, (l, a) in zip((pow(y, -CUBE, P) for y in ys), L.twin["trit"])]

    def trits():
        j = st["later"]()
        st["s"] = [lin(((1, j[i]), (3, j[2816 * (plant != "one trit twice") + i]))) for i in range(2816)]
        if plant == "the key reads a bit of a picked candidate":
            st["s"][0] = lin(((1, st["s"][0]), (0, bits[picks[0]][0])))
        on_s()
    X.step(4)
    X.sums(dealt)
    X.keys()
    if wide:
        sg = [X.sign(a) for a in src[:12544]]
        st["s"] = [lin((w * INV2, sg[1280 * z + i]) for z, w in enumerate((1, 2, 4, 8, 15))) for i in range(1280)]
        st["s"] += [lin((w * INV2, sg[6400 + 1536 * z + i]) for z, w in enumerate((1, 1, 2, 2))) for i in range(1536)]
        on_s()
    else:
        t4 = [X.tie(4, X.pr(a, a), l) for l, a in L.twin["trit"]]
    ands = [[X.conj(14, b[2 * d + 1], b[2 * d], 1, ("pair key", c, 0, d), c) for d in range(22)] for c, b in enumerate(bits)]
    prods = [[a() for a in row] for row in ands]
    segs = [X.segments(bits[c], prods[c], P) for c in range(6)]
    for n in range(5, 10):
        X.step(n)
        ({5: on_gamma} if wide else {5: cubes, 6: trits, 7: on_gamma}).get(n, lambda: 0)()
        segs = [f() for f in [X.merge(21, s, 1, "key", c, n - 5, c) for c, s in enumerate(segs)]]
    X.step(10)
    below = [X.bare(23, s[0][0], c) for c, s in enumerate(segs)]
    need(below == [int(r < P) for r in rs] and [c for c in range(6) if below[c]][:2] == list(picks), "item 5")
    X.step(11)
    used = (picks[0], picks[0]) if plant == "both tests take one candidate" else picks
    tested = [st["gamma"][0], lin((1, f()) for f in st["sq"])]
    if plant == "a tested value reads a tie of its candidate":
        tested[0] = lin(((1, tested[0]), (0, prods[picks[0]][0])))
    if plant == "a tested value reads a bit of its candidate":
        tested[1] = lin(((1, tested[1]), (0, bits[picks[1]][3])))
    xt = [X.bare(24, lin(((1, x), (1, number(bits[c])))), c) for x, c in zip(tested, used)]
    need(not any(x[3] for x in tested), "item 2")
    segs = [X.segments(bits[c], prods[c], k) for x, c, cap in zip(xt, used, caps) for k in (x + 1, (x - cap) % P)]
    for n in range(12, 17):
        X.step(n)
        segs = [f() for f in [X.merge(26, s, 1, "cap", c, n - 12) for c, s in enumerate(segs)]]
    X.step(17)
    K = st["hat"] + [X.rd(L.key(("prod",), 0, l)) for l in range(3)] + X.tagged(st["t15"])
    if plant == "bl enters K - R":
        K[0] = lin(((1, K[0]), (1, X.rd(bl[0]))))
    for x, m in list(zip(K, dealt))[plant == "a value of R is not tied":]:
        X.tie(27, x, m)
    passed = [lin(((1, segs[2 * m][0][0]), (-1, segs[2 * m + 1][0][0])), int(xt[m] < caps[m])) for m in range(2)]
    X.row(28, ("bits",), 0, passed)
    X.finish({1: len(src), 2: 6, 3: 22497, 4: 5632 * (not wide), 5: 5632 * (not wide), 6: 8960, 7: 4096, 8: 2816, 14: 132, 15: 2946, 16: 127,
              21: 234, 23: 6, 24: 2, 26: 156, 27: 5895, 28: 2}, dealt)
    s = [centre(x[0]) for x in st["s"]]
    need(max(map(abs, s[:1280])) == (15 if wide else 4) and max(map(abs, s[1280:])) == (3 if wide else 4), "item 5")
    gram = [sum((g2 * g2 // g1**2 if b > 4 else 1) * x for b, x in enumerate(col)) for col in
            zip(*(negacyclic(s[256 * b:256 * b + 256], conj(s[256 * b:256 * b + 256]))[:128] for b in range(11)))]
    chi = [x[0] for x in K[2946:2949]]
    need(gram == [centre(x[0]) for x in st["gamma"]] and [x[0] for x in passed] == [gram[0] <= caps[0], sum(x * x for x in gram[1:]) <= caps[1]], "item 5")
    need([x[0] for x in K[2949:]] == [y for j in range(982) for y in times(chi, [x[0] for x in K[3 * j:3 * j + 3]])], "item 5")
    return wide or X.same


def loading(X, L, step):
    """Entries 9, 10 and 17."""
    m1 = lambda: [X.rd(L.key(("prod",), 0, l)) for l in range(3)]
    if step == 4:
        X.m = [X.rd(L.mask(("key", j // 3), j % 3)) for j in range(2946)]
        for j in range(982):
            X.row(9, ("key", j), 3, m1())
        X.t10 = X.row(10, ("prod",), 0, X.m)
        return
    z = X.tagged(X.t10)
    need([x[0] for x in z] == [y for j in range(982) for y in times([x[0] for x in m1()], [x[0] for x in X.m[3 * j:3 * j + 3]])], "item 5")
    for j in range(982):
        X.row(17, ("key", j), 6, [lin(((1, z[3 * j + b]), (-1, X.rd(L.plain[-1][3 * j + b])))) for b in range(3)])


def reshare(L, plant=None, vec=None):
    X = Run(L, "reshare", (), plant, vec)
    X.step(4)
    X.sums([L.mask(("key", j // 3), j % 3) for j in range(2946)] + [L.key(("prod",), 0, l) for l in range(3)] + L.plain[1])
    X.keys()
    for g in range(7):
        xs = [X.rd(L.mask(("key", j // 3), j % 3)) for j in range(1280)]
        if plant == "a value reads a mask ahead of its tie":
            xs[0] = lin(((1, xs[0]), (1, X.rd(L.mask(("prod",), 5)))))
        X.row(6, ("conv", g), 3 * (plant == "a tie under a bare mask"), xs)
    loading(X, L, 4)
    X.step(4 if plant == "entry 17 opens in round 4" else 5)
    loading(X, L, 5)
    X.finish({1: 0, 2: 6, 3: 29673, 6: 8960, 9: 2946, 10: 2946, 17: 2946})
    return True


def batch(L, out, g, plant=None, vec=None):
    """out(a, c) says whether candidate c of attempt a lies at P or above, and g holds the scales."""
    X, na = Run(L, "batch %d" % L.na, (), plant, vec), L.na
    nb, A = na // 4, range(L.na)
    src, run = [L.runs[nb + 2 * a] for a in A], [nb + 2 * a + 1 for a in A]
    for a in A:
        for c in range(2):
            at = src[a][676 + 44 * c:][:44]
            if not vec:
                X.force(at, X.rnd.randrange(P, 2**44) if out(a, c) else X.rnd.randrange(P))
            elif out(a, c):
                for x in at:
                    X.val[x] = 1
    rs = [[X.held(src[a][676 + 44 * c:][:44]) for c in range(2)] for a in A]
    take = lambda a, at, n: [X.bit(x) for x in src[a][at:at + n]]
    nums = [[take(a, 46 * i, 46) for i in range(12)] + [take(a, 676, 44), take(a, 720, 44)] for a in A]
    low = [[number(take(a, (551 if plant == "a bit serves two numbers" else 552) + 31 * j, 31)) for j in range(4)] for a in A]
    if plant == "attempts share the low noise":
        low = [low[0]] * na
    X.step(4)
    X.keys()
    loading(X, L, 4)
    sm = slots(X.m[:2816])
    t11 = {c: X.tie(11, sm[k if plant == "copies carry entry k" else k - k % 256 + 255 - k % 256], c) for c, k in sorted(L.copy.items())}
    first, t12, plain = [], [], []
    for b in range(nb):
        sg = [X.sign(x) for x in L.runs[b]]
        meta, v = lin((0, x) for x in sg)[1:], [1 - 2 * (x[0] != 1) for x in sg]
        cols = list(zip(*(v[11264 * j:11264 * j + 11264] for j in range(21))))
        dot = lambda w, col: sum(x * y for x, y in zip(w, col)) // 2
        first.append([(dot(WT, c) % P,) + meta for c in cols])
        plain.append([dot(WT, c) + dot(WT2, c) * (7 + sum(c[14:])) // 2 for c in cols])
        t12.append([(X.tie(12, (dot(WT2, c) % P,) + meta, l), X.tie(12, ((7 + sum(c[14:])) // 2,) + meta, r)) for c, (l, r) in zip(cols, L.twin["entry"][11264 * b:])])
    for a in A:
        X.row(13, ("test", a), 3072, X.m[2816:2944])
    for a in A:
        phi = [X.rd(L.mask(("cover", a, j), 0)) for j in range(3)]
        for j in range(4, 430 - (plant == "a cover row stays bare")):
            X.row(13, ("cover", a, j - 1), 0, [lin(zip(((j - 2) * (j - 3) // 2, -(j - 1) * (j - 3), (j - 1) * (j - 2) // 2), phi))])
    ands = [[[X.conj(14, x[2 * d + 1], x[2 * d], run[a], ("pair U", i, 0, d) if i < 12 else ("pair try", i - 12, 0, d)) for d in range(len(x) // 2)]
             for i, x in enumerate(nums[a])] for a in A]
    prods = [[[f() for f in row] for row in ands[a]] for a in A]
    which = list(range(12)) + [11, 12, 13]
    segs = [[X.segments(nums[a][i], prods[a][i], (TH + (P, P))[j]) for j, i in enumerate(which)] for a in A]
    mono = [[{**{1 << k: nums[a][12 + c][37 + k] for k in range(7)}, 6: prods[a][12 + c][19], 24: prods[a][12 + c][20], 96: prods[a][12 + c][21]} for c in range(2)] for a in A]
    sub = lambda m: [v for v in range(1, 128) if v & m == v]
    joins = [[(x, y) for x in sub(96) for y in sub(24)] + [(x, 1) for x in sub(6)], [(x, y) for x in sub(120) for y in sub(7)]]
    for n in range(5, 10):
        X.step(n)
        if n == 5:
            loading(X, L, 5)
            t18, clear = [], []
            for b in range(nb):
                en = [lin(((1, f), (1, X.product(*t, *lr)))) for f, t, lr in zip(first[b], t12[b], L.twin["entry"][11264 * b:])]
                need([x[0] for x in en] == [x % P for x in plain[b]], "item 5")
                xs = mapped(mix, en)
                clear += [x[0] for x in xs]
                t18 += [X.tie(18, x, r) for x, (l, r) in zip(xs, L.twin["last"][11264 * b:])]
        if n == (5 if plant == "entry 19 opens in round 5" else 6):
            xs = []
            for t, y, (l, r) in zip(t18, clear, L.twin["last"]):
                need((l // N, l // N) in L.paired, "L3")
                root = pow(min(X.val[l], P - X.val[l]), -1, P)
                xs.append(lin(((t * root, X.rd(l)), (root, X.pr(l, r)))))
                need(xs[-1][0] in (y, -y % P), "item 5")
            t19 = [X.row(19, ("test", a), 0, slots(xs[2816 * a:2816 * a + 2816])) for a in A]
        if n == 7:
            for a in A:
                mask = [L.mask(("test", a), k) for k in range(2816)]
                copy = [N * (L.copies + k % 3) + m % N for k, m in enumerate(mask)]
                u = [lin((g[b > 4], X.product(t19[a][256 * b + k], t11[copy[256 * b + k]], mask[256 * b + k], copy[256 * b + k])) for b in range(11)) for k in range(256)]
                X.row(20, ("test", a), 2816, u)
                if a in (0, na - 1):
                    poly = lambda v, b: [x[0] for x in v[256 * b:256 * b + 256]]
                    due = [sum(g[b > 4] * x for b, x in enumerate(col)) % P for col in zip(*(negacyclic(poly(xs[2816 * a:], b), conj(poly(X.m, b))) for b in range(11)))]
                    need(intt([x[0] for x in u]) == due, "item 5")
        more = [[X.merge(21, s, run[a], "th" if j < 13 else "try", j if j < 13 else j - 13, n - 5) for j, s in enumerate(segs[a])] for a in A]
        if n < 7:
            new = [[[X.conj(22, mono[a][c][x], mono[a][c][y], run[a], ("join", c, n - 5, i)) for i, (x, y) in enumerate(joins[n - 5])] for c in range(2)] for a in A]
            for a in A:
                for c in range(2):
                    mono[a][c].update((x | y, f()) for (x, y), f in zip(joins[n - 5], new[a][c]))
        segs = [[f() for f in more[a]] for a in A]
    X.step(10)
    below = [[X.bare(23, s[0][0]) for s in segs[a][13:]] for a in A]
    need(below == [[int(r < P) for r in rs[a]] for a in A], "item 5")
    X.step(11)
    live = [(a, below[a].index(1)) for a in A if 1 in below[a]]
    for a, c in live:
        E = lin([(2**(31 + min(j, 11)), segs[a][j][0][0]) for j in range(13)] + [(1, x) for x in low[a]])
        whole = lambda v: sum(x[0] << j for j, x in enumerate(v))
        need(E[0] == sum(2**(31 + min(j, 11)) * (whole(nums[a][min(j, 11)]) < TH[j]) for j in range(13)) + sum(x[0] for x in low[a]), "item 5")
        X.row(25, ("test", a), 3200, [lin(((1, E), (1, number(nums[a][12 + c]))))])
    for a, c in live:
        cells = [lin((((-1)**bin(x & ~j).count("1"), mono[a][c][x]) for x in range(1, 128) if x & j == j), int(j == 0)) for j in range(120)]
        need([x[0] for x in cells] == [int(rs[a][c] >> 37 == j) for j in range(120)], "item 5")
        X.row(25, ("cell", a), 0, cells)
    X.finish({1: 62716 * na, 3: 8835 + 3315 * na, 9: 2946, 10: 2946, 11: 2816 * min(na, 12), 12: 5632 * na, 13: 554 * na, 14: 320 * na, 17: 2946,
              18: 2816 * na, 19: 2816 * na, 20: 256 * na, 21: 611 * na, 22: 234 * na, 23: 2 * na, 25: 121 * len(live)})
    return X.same


MIXED = lambda a, c: (a % 3 > c)          # in turn: the first candidate serves, the second serves, the attempt is void
PLANTS = [("a pair twice", "key", "L1"), ("four more pairs", "key", "L1"), ("too many plain values", "key", "L2"),
          ("sources of signs are not squared", "key", "L3"), ("the key reads a bit of a picked candidate", "key", "L5"), ("a tie under a bare mask", "reshare", "L5"),
          ("plain values ahead of twins", "key", "L2"), ("a cover row on the product row", 4, "L2"),
          ("second stack one place up", 16, "L2"), ("squares of trits open", "key", "L3"), ("right factors one slot up", 4, "L4"),
          ("a square mask serves twice", 4, "L5"), ("entry 17 opens in round 4", "reshare", "L5"), ("entry 19 opens in round 5", 4, "L5"),
          ("both tests take one candidate", "lopsided key", "L5"), ("a tested value reads a tie of its candidate", "key", "L5"),
          ("a value reads a mask ahead of its tie", "reshare", "L5"), ("a tested value reads a bit of its candidate", "lopsided key", "item 2"),
          ("a bit serves two numbers", 4, "item 1"), ("no move in the order", "key", "item 2"), ("a value of R is not tied", "key", "item 2"), ("bl enters K - R", "key", "item 3"),
          ("a void attempt keeps its keys shut", 4, "item 4"), ("copies carry entry k", 4, "item 5"), ("a value opens bare", "lopsided key", "item 6"),
          ("a cover row stays bare", 4, "Table 6"), ("spare positions sorted by index", 4, "the match with Lean and the crate")]


class Vec(dict):
    def __init__(self, name):
        self.name = name

    def __bool__(self):
        return True


def tape(name, n):
    """The tape P("program NAME slots") of code/moulin/unaided/vectors/README.md."""
    raw = hashlib.shake_256(b"\0moulin vectors program %s slots" % name.encode()).digest(6 * (n + n // 8 + 2000))
    words = (int.from_bytes(raw[k:k + 6], "little") & 2**44 - 1 for k in range(0, len(raw), 6))
    return [x for x in words if x < P][:n]


def pack(v):
    return b"".join((v[i] | v[i + 1] << 44).to_bytes(11, "little") if i + 1 < len(v) else v[i].to_bytes(6, "little") for i in range(0, len(v), 2))


# The count and the first 16 digits of SHA3-256 of the lines "NAME round R entry E" of vectors/programs.txt, but for entry 2
PROGRAMS = {"key": (24, "ffefd62ce19563b6"), "wide": (22, "0332ae309440985c"), "reshare": (6, "71773224fca2c5c2"), "batch4": (23, "9668507576a3e684")}


def vectors(name, plant=None):
    """Whether the opened values on the crate's tape give the crate's lines."""
    vec = Vec(name)
    if name == "batch4":
        batch(Layout(4), lambda a, c: (a, c) in ((1, 0), (2, 0), (2, 1)), (5, 20), plant, vec)
    elif name == "reshare":
        reshare(Layout(name), plant, vec)
    else:
        kind = "key" if name == "key" else "lopsided key"
        keygen(Layout(kind), SETS[kind][0], (1, 2) if name == "key" else (0, 2), plant, vec)
    lines = []
    for (r, e), v in sorted(vec.items()):
        cut = {13: 512, 25: 3}.get(e, len(v))
        for then, part in (("", v[:cut]), (" then", v[cut:]))[:1 + (cut < len(v))]:
            b = pack(part)
            lines.append(f"{name} round {r} entry {e}{then}: {len(b)} {hashlib.sha3_256(b).hexdigest()}\n")
    return (len(lines), hashlib.sha3_256("".join(lines).encode()).hexdigest()[:16]) == PROGRAMS[name]


def views(L, plant=None):
    """The number of views that were run, and whether square masks were taken at Lean's numbers."""
    if L.kind == "reshare":
        return 1, reshare(L, plant)
    if not L.na:
        picks = [(0, 2)] if plant else [(a, b) for a in range(6) for b in range(a + 1, 6)]
        return len(picks) * len(SETS[L.kind]), all([keygen(L, s, p, plant) for s in SETS[L.kind] for p in picks])
    outs = [MIXED] + ([lambda a, c: False, lambda a, c: True, lambda a, c: c == 0] if L.na == 4 and not plant else [])
    return len(outs), all([batch(L, o, g, plant) for o, g in zip(outs, [(5, 20), (6, 24), (4, 20), (5, 30)])])


if __name__ == "__main__":
    bad = 0
    for kind in ["key", "lopsided key", "reshare", *range(4, 33, 4)]:
        try:
            L = Layout(kind)
            n, same = views(L)
            opened = L.opened()
            lean = "none" if kind == "lopsided key" else "same" if same and lean_agrees(L) else "DIFFERENT"
            crate = "same" if crate_agrees(L, opened) else "DIFFERENT"
            shut = len(L.pairs) - sum(a == b and all(x in L.shown for x in L.role[N * a:N * a + N]) for a, b in L.pairs)
            print(f"pass {kind}: {L.cts} ciphertexts, {len(L.pairs)} pairs, {shut} with a hidden slot, row sum {L.row_sum}, {len(L.widths)} stacks, "
                  f"{L.cts * N - L.role[:L.cts * N].count(0):,} values, {len(opened):,} opened slots, {n} views; Lean {lean}, crate {crate}")
            bad += "DIFFERENT" in (lean, crate)
        except Broken as rule:
            print(f"FAIL {kind}: {rule}")
            bad += 1
    for name in PROGRAMS:
        same = vectors(name)
        print(f"{'pass' if same else 'FAIL'} vectors {name}: the {PROGRAMS[name][0]} lists of opened values have the crate's hashes")
        bad += not same
    for plant, name in (("one trit twice", "key"), ("one quotient mask for all", "key"), ("attempts share the low noise", "batch4")):
        same = vectors(name, plant)
        print(f"plant {plant} ({name}): breaks " + ("nothing MISSED" if same else "the match with the vectors"))
        bad += same
    for plant, kind, rule in PLANTS:
        try:
            L = Layout(kind, plant)
            views(L, plant)
            seen = "nothing" if lean_agrees(L) or crate_agrees(L, L.opened()) else "the match with Lean and the crate"
        except Broken as broken:
            seen = str(broken)
        print(f"plant {plant} ({kind}): breaks {seen}" + ("" if seen == rule else " MISSED"))
        bad += seen != rule
    sys.exit(1 if bad else 0)
