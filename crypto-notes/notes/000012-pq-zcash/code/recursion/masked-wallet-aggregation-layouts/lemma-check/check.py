#!/usr/bin/env python3
"""check.py PROGRAM [RECORD_FILE OFFSET] : the mechanical check of Section S5, parts (a), (b) and (c).

With a record that passes, it also computes the long form and reads the record back from it, as Lemma S2 does.
An affine form over F_2 is an integer: bit 0 is the constant, and each variable gets a bit when it first appears.
Part (b) uses only the constraints near the lanes in question. A smaller span can refuse more, and never accepts more.
"""
import sys
from collections import defaultdict

from validator import NOL, frobenius, load, mul, validate

IDENTITY = tuple(1 << i for i in range(128))
NEAR = 24                                                  # constraints that read more lanes than this are not used


class Refused(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Refused(why)


def part_a(C):
    """Returns the classes: for each, its lanes, its ops and its swap bits."""
    call_in = lambda l: l % 2 == 0 and l < 50 * C.ncall
    parent, last, made, read, reader = {}, {}, {}, [0] * C.rec, {}

    def find(l):
        while parent[l] != l:
            l = parent[l]
        return l
    for i, (t, d, a, b, c) in enumerate(C.ops):
        need(t <= 5, '(a) an unknown op')
        if t == 4:
            continue
        if t == 2:
            need(d < C.ncall and d not in made, '(a) a call is made twice')
            made[d] = i
            continue
        written = [x + j for x in (d, b) for j in (0, 2, 4, 6)] if t == 3 else [d]
        need(all(map(call_in, written)), '(a) a write outside the In lanes of calls')
        last.update((l, i) for l in written)
        if t == 3:
            need(a % 2 == 1 and c < 64, '(a) a swap bit that is not a bit of an Out lane')
            for l in written:
                parent.setdefault(l, l)
            for l in written:
                parent[find(l)] = find(d)
        if t == 0:
            need(c % 16 <= 8 and a + c % 16 <= C.rec, '(a) a read past a lane or the record')
            for j in range(a, a + c % 16):
                read[j] += 1
                reader[j] = d
    need(all(n == 1 for n in read), '(a) a byte of the record is not read once')
    need(len(made) == C.ncall, '(a) a call is not made')
    need(all(last.get(50 * d + 2 * l, len(C.ops)) < i for d, i in made.items() for l in range(25)),
         '(a) an In lane is unwritten at its call, or written after it')
    name = lambda l: ('swap', find(l)) if l in parent else ('call', l // 50)
    classes = defaultdict(lambda: ([], [], []))
    for l in range(0, 50 * C.ncall, 2):
        classes[name(l)][0].append(l)
    for i, (t, d, a, b, c) in enumerate(C.ops):
        if t == 2:
            continue
        if t == 4:                                         # a comparison joins the class that reads its bytes
            need(b + 8 <= C.rec and len({name(reader[j]) for j in range(b, b + 8)}) == 1, '(a) a comparison spans two classes')
            d = reader[b]
        for l in {0: [b], 1: [a, b], 3: [a], 4: [a], 5: [a]}[t]:
            if l != NOL and (t == 4 or l % 2 or not call_in(l) or name(l) != name(d)):
                need(l < 50 * C.ncall, '(a) an op reads a lane outside the calls')
                need((made[l // 50] if l % 2 else last[l]) < i, '(a) a lane is read before its last write')
        _, ops, bits = classes[name(d)]
        ops.append((t, d, a, b, c))
        if t == 3 and (a, c) not in bits:
            bits.append((a, c))
            need(len(bits) <= 2, '(a) more than two swap bits in a class')
    hints = {C.hint_lane(h) + j for h in range(C.nhint) for j in (0, 2)}
    seen = [l for w in C.wires if w[0] == 'view' for l in w[2]] + [l for h in C.halves for l in h[0]]
    need(all(l == NOL or l < 50 * C.ncall or l in hints for l in seen), '(a) a lane of no call or hint is read')
    for i, w in enumerate(C.wires):
        if w[0] == 'sum':
            need(all(x < i for x, _ in w[2]) and all(max(p) < i for p in w[3]), '(a) a wire reads a later wire')
        need(w[0] != 'public' or w[1] < C.npub, '(a) no such public word')
    return list(classes.values())


class Forms:
    """Affine forms of lanes and wires, with some bits of Out lanes fixed."""

    def __init__(self, C, fixed):
        self.C, self.fixed, self.index, self.names, self.memo = C, fixed, {}, [None], {}

    def var(self, key):
        if key in self.fixed:
            return self.fixed[key]
        if key not in self.index:
            self.index[key] = len(self.names)
            self.names.append(key)
        return 1 << self.index[key]

    def lane(self, l):
        return [0] * 64 if l == NOL else [self.var((l, z)) for z in range(64)]

    def byte(self, j):
        return [self.var(('public' if j < 8 * self.C.npub else 'record', 8 * j + z)) for z in range(8)]

    @staticmethod
    def through(m, v):
        if m == IDENTITY:
            return v
        out = [0] * 128
        for c, f in zip(m, v):
            while c and f:
                low = c & -c
                out[low.bit_length() - 1] ^= f
                c ^= low
        return out

    def times(self, c, v):
        return v if c == 1 else self.through([mul(c, 1 << i) for i in range(128)], v)

    def wire(self, i):
        """128 forms, or None if the wire is not affine."""
        if i not in self.memo:
            self.memo[i] = self.evaluate(self.C.wires[i])
        return self.memo[i]

    def evaluate(self, w):
        xor = lambda u, v: [x ^ y for x, y in zip(u, v)]
        if w[0] == 'public':
            return sum((self.byte(8 * w[1] + j) for j in range(8)), []) + [0] * 64
        if w[0] == 'view':
            a, b, c, d = map(self.lane, w[2])
            return self.through(self.C.maps[w[1]], xor(a, b) + xor(c, d))
        r = [w[1] >> i & 1 for i in range(128)]
        constant = lambda v: sum(f << i for i, f in enumerate(v)) if v and max(v) < 2 else None
        for x, c in w[2]:
            if self.wire(x) is None:
                return None
            r = xor(r, self.times(c, self.wire(x)))
        for x, y in w[3]:
            u, v = self.wire(x), self.wire(y)
            if constant(u) is None:
                u, v = v, u
            if constant(u) is None or (v is None and constant(u)):
                return None
            if constant(u):
                r = xor(r, self.times(constant(u), v))
        return r


class Span:
    def __init__(self):
        self.pivots = {}

    def reduce(self, f):
        while f and f.bit_length() in self.pivots:
            f ^= self.pivots[f.bit_length()]
        return f

    def add(self, f):
        f = self.reduce(f)
        if f:
            self.pivots[f.bit_length()] = f


def nearby(C):
    """For each lane, and each public word, the constraints that read it and few other lanes."""
    support, near = [], defaultdict(list)
    for w in C.wires:
        if w[0] == 'sum':
            parts = [support[x] for x, _ in w[2]] + [support[x] for p in w[3] for x in p]
            s = None if None in parts else frozenset().union(*parts)
            support.append(s if s is not None and len(s) <= NEAR else None)
        else:
            support.append(frozenset([('public', w[1])] if w[0] == 'public' else set(w[2]) - {NOL}))
    items = [(('wire', x), support[x]) for x in C.zero if support[x] is not None]
    items += [(('half', i), frozenset(h[0])) for i, h in enumerate(C.halves)]
    for item in items:
        for l in item[1]:
            near[l].append(item)
    return near


def run_class(C, lanes, ops, fixed, near):
    """Part (b) for one class at one value of its swap bits. Returns the forms and the definitions of record bits."""
    F = Forms(C, fixed)
    state, compared = {l: [0] * 64 for l in lanes}, []
    get = lambda l: state[l] if l in state else F.lane(l)
    for t, d, a, b, c in ops:
        if t == 0:
            v = sum((F.byte(j) for j in range(a, a + c % 16)), [])
            state[d] = [x ^ y for x, y in zip(v + [0] * (64 - len(v)), get(b))]
        elif t == 1:
            state[d] = [c >> z & 1 ^ x ^ y for z, (x, y) in enumerate(zip(get(a), get(b)))]
        elif t == 4:
            compared.append((F.lane(a), sum((F.byte(j) for j in range(b, b + 8)), [])))
        elif t == 5:
            field = get(a)[b % 64:][:b // 256]
            state[d] = [c >> z & 1 ^ x for z, x in enumerate(field + [0] * (64 - len(field)))]
        elif fixed[a, c]:
            for j in 0, 2, 4, 6:
                state[d + j], state[b + j] = state[b + j], state[d + j]
    record = sum(1 << i for key, i in F.index.items() if key[0] == 'record')
    defined, forced = {}, []
    for final, forms in [(F.lane(l), state[l]) for l in lanes] + compared:
        for x, f in zip(final, forms):
            f ^= x
            while f & record and (f & record).bit_length() in defined:     # put in the earlier definitions
                f ^= defined[(f & record).bit_length()]
            if f & record:
                defined[(f & record).bit_length()] = f
            elif f:
                forced.append(f)
    need(len(defined) == bin(record).count('1'), '(b) a bit of the record is not defined')
    span, used = Span(), set()
    where = lambda key: ('public', key[1] // 64) if key[0] == 'public' else key[0]
    every = 0
    for f in forced:
        every |= f
    todo = {where(key) for key, i in F.index.items() if every >> i & 1}
    for _ in range(3):                                     # widen the neighborhood at most twice
        if not forced:
            break
        wider = set()
        for item, support in (x for l in todo for x in near[l]):
            if item not in used:
                used.add(item)
                wider |= support
                if item[0] == 'half':
                    ls, c = C.halves[item[1]]
                    rows = [c >> z & 1 for z in range(64)]
                    for l in ls:
                        rows = [x ^ y for x, y in zip(rows, F.lane(l))]
                else:
                    rows = F.wire(item[1]) or []
                for f in rows:
                    span.add(f)
        forced, todo = [f for f in forced if span.reduce(f)], wider
    need(not forced, '(b) a bit of an input is neither defining nor forced')
    return F, defined, record


def part_b(C, classes, lanes=None):
    """Returns the number of defining bits, and the proof read off the given long form."""
    near, count, proof = nearby(C), 0, 0
    for members, ops, bits in classes:
        for v in range(2 ** len(bits)):
            fixed = {b: v >> j & 1 for j, b in enumerate(bits)}
            F, defined, record = run_class(C, members, ops, fixed, near)
            count += len(defined) * (v == 0)
            if lanes and all(lanes[0][a] >> c & 1 == x for (a, c), x in fixed.items()):
                point = 1
                for key, i in F.index.items():
                    if key[0] != 'record':
                        point |= (lanes[1] >> key[1] if key[0] == 'public' else lanes[0].get(key[0], 0) >> key[1]) % 2 << i
                for top in sorted(defined):                # each definition names only lower record bits
                    bit = bin(defined[top] & point).count('1') & 1
                    point |= bit << top - 1
                    proof |= bit << F.names[top - 1][1]
    return count, proof


def part_c(C):
    def meaning(m, ln):
        """A view as the images of the bits of each lane that it reads."""
        images = defaultdict(lambda: (0,) * 64)
        for j, l in enumerate(ln):
            if l != NOL:
                images[l] = tuple(x ^ y for x, y in zip(images[l], m[64 * (j // 2):][:64]))
        return frozenset(x for x in images.items() if any(x[1]))
    canon, ids = {}, []                                    # equal views get one number
    for i, w in enumerate(C.wires):
        ids.append(canon.setdefault(meaning(C.maps[w[1]], w[2]) if w[0] == 'view' else i, i))
    is_one = lambda x: C.wires[x] == ('sum', 1, [], [])

    def normal(x, keep):
        """A sum as a dictionary from monomials to coefficients. Inner sums are expanded, except those in keep."""
        out = defaultdict(int)

        def add(x, c, top):
            w = C.wires[x]
            if w[0] != 'sum' or (x in keep and not top):
                out[ids[x],] ^= c
                return
            out[()] ^= mul(c, w[1])
            for y, k in w[2]:
                add(y, mul(c, k), False)
            for y, z in w[3]:
                if is_one(y) or is_one(z):
                    add(z if is_one(y) else y, c, False)
                else:
                    out[tuple(sorted((ids[y], ids[z])))] ^= c
        add(x, 1, True)
        return {k: v for k, v in out.items() if v}
    readers, first = defaultdict(list), {}
    for x in C.zero:
        w = C.wires[x]
        if w[0] == 'sum':
            for y in {y for y, _ in w[2]} | {y for p in w[3] for y in p}:
                if C.wires[y][0] == 'view':
                    readers[C.wires[y][2][0]].append(x)
    for i, w in enumerate(C.wires):
        if w[0] == 'view':
            for l in w[2]:
                first.setdefault(l, i)
    hints = [(i, w) for i, w in enumerate(C.wires) if w[0] == 'view' and w[3]]
    need(sorted(w[2][0] for _, w in hints) == [C.hint_lane(h) for h in range(C.nhint)], '(c) a hint is not set once')
    copies, inverses, bases = {}, [], set()
    for i, (_, m, ln, (kind, k, src, x0)) in hints:
        need(ln[1:] == [NOL, ln[0] + 2, NOL] and C.maps[m] == C.maps[k] == IDENTITY, '(c) a hint is not set through identity maps')
        need(src < i and first[ln[0]] == first[ln[2]] == i, '(c) a hint is read before it is set')
        if kind == 0:
            want, keep = {(ids[i],): 1, (ids[src],): 1}, {src}
            copies[ids[i]] = src
        elif kind == 1:
            want, keep = {(): 1, tuple(sorted((ids[i], ids[src]))): 1}, {src}
            inverses.append(src)
        else:
            x = C.X[x0:x0 + 8]
            need(kind == 2 and len(x) == 8 and max(x) < i, '(c) a basis uses a later wire')
            want, keep = {(ids[src],): 1}, {src}
            for j in range(8):
                part = tuple(C.maps[C.emap][b % 16] if b // 16 == j else 0 for b in range(128))
                view = canon.get(meaning(part, ln))
                need(view is not None, '(c) coordinates without their constraint')
                want[(view,) if is_one(x[j]) else tuple(sorted((ids[x[j]], view)))] = 1
            bases.add(tuple(x))
        need(any(normal(z, keep) == want for z in readers[ln[0]]), '(c) a hint lacks its constraint')

    squarings = {tuple(frobenius(1 << i, s) for i in range(128)): 2 ** s for s in (1, 2)}

    def power(x, x1):
        """j if the constraints give x = x1^j."""
        w = C.wires[x]
        if ids[x] == ids[x1] or is_one(x):
            return int(not is_one(x))
        if ids[x] in copies:
            return power(copies[ids[x]], x1)
        if w[0] == 'view' and C.maps[w[1]] in squarings and meaning(IDENTITY, w[2]) in canon:
            a = power(canon[meaning(IDENTITY, w[2])], x1)
            return None if a is None else a * squarings[C.maps[w[1]]]
        if w[0] == 'sum' and not w[1] and not w[2] and len(w[3]) == 1:
            a, b = (power(y, x1) for y in w[3][0])
            return None if None in (a, b) else a + b
    for x in bases:
        b, span = C.maps[C.emap][:16], Span()
        for y in b:
            span.add(y)
        need(len(span.pivots) == 16 and all(frobenius(y, 16) == y for y in b), '(c) the constants are no basis of GF(2^16)')
        need([power(y, x[1]) for y in x] == list(range(8)), '(c) the wires of a basis are not powers')
        F, span = Forms(C, {}), Span()
        need(F.wire(x[1]) is not None, '(c) x_1 is not affine')
        for f in F.through([frobenius(1 << i, 64) ^ 1 << i for i in range(128)], F.wire(x[1])):
            span.add(f)
        need(any(F.wire(y) is not None and not any(map(span.reduce, F.wire(y))) for y in inverses),
             '(c) nothing keeps x_1 out of GF(2^64)')


def shake(C):
    """Whether the ops always give byte 167 of each input the value 0x9f, and the capacity the value 0."""
    free, value = defaultdict(int), defaultdict(int)       # bits that may vary, and the values of the others
    for t, d, a, b, c in C.ops:
        if t == 0:
            free[d], value[d] = (1 << 8 * (c % 16)) - 1 | free[b], value[b]
        elif t == 1:
            free[d], value[d] = free[a] | free[b], c ^ value[a] ^ value[b]
        elif t == 5:
            free[d], value[d] = (1 << b // 256) - 1, c
        else:
            free.update((l, 2 ** 64 - 1) for l in {2: range(50 * d + 1, 50 * d + 50, 2), 4: [],
                                                   3: [x + j for x in (d, b) for j in (0, 2, 4, 6)]}[t])
    return all(free[l + 40] >> 56 == 0 and value[l + 40] >> 56 == 0x9f and
               not any(free[l + j] | value[l + j] for j in (42, 44, 46, 48)) for l in range(0, 50 * C.ncall, 50))


def check(C, record=None):
    """Returns the number of defining bits, and whether the record was read back."""
    classes = part_a(C)
    part_c(C)
    if record is None:
        return part_b(C, classes)[0], None
    ok, lanes = validate(C, record)
    assert ok, 'the record does not pass'
    public = int.from_bytes(record[:8 * C.npub], 'little')
    count, proof = part_b(C, classes, (lanes, public))
    return count, (proof | public).to_bytes(C.rec, 'little') == record


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    if len(sys.argv) not in (2, 4) or sys.argv[3:] and not sys.argv[3].strip().isdigit():
        sys.exit('usage: check.py PROGRAM [RECORD_FILE OFFSET]')
    C, record = load(sys.argv[1]), None
    if len(sys.argv) > 2:
        record = open(sys.argv[2], 'rb').read()[int(sys.argv[3]):][:C.rec]
    try:
        count, back = check(C, record)
        print('passes: %d calls, %d input bits, %d define the proof of %d bytes' % (C.ncall, 1600 * C.ncall, count, C.rec - 8 * C.npub),
              {None: '', True: '; the record is read back', False: '; THE RECORD IS NOT READ BACK'}[back],
              '; every call is a last block of SHAKE128' * shake(C), sep='')
        sys.exit(back is False)
    except Refused as e:
        print('refused:', e)
        sys.exit(1)
