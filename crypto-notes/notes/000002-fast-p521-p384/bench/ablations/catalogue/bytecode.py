"""Turns programs over the field into bytecode for the interpreter of code/small (c/machine.h), and runs them."""
import ctypes as C, itertools, math, os, re, sys

NOTE = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..'))
SMALL = NOTE + '/code/small'
sys.path.insert(0, NOTE + '/formulas/tools')
from formula import poly
from check import P384, P521

CURVES = {384: P384, 521: P521}
K = {}      # the numbers that machine.h and fastp.h name
for text in re.findall(r'enum (?:code )?{(.*?)}', re.sub(r'/\*.*?\*/', '', open(SMALL + '/c/machine.h').read() + open(SMALL + '/c/fastp.h').read(), flags=re.S), re.S):
    value = -1
    for item in text.split(','):
        name, _, given = item.partition('=')
        value = K[name.strip()] = eval(given.strip(), K) if given else value + 1
slot = lambda name, more=0: K['SLOT'] * (K[name] + more)
T0, ONES, T3, ENTRIES = slot('T0'), slot('T1'), slot('T3'), 8192
LINEAR, PRODUCT, SHAPES = ('ADD', 'SUB'), ('MUL', 'SQR'), {}


class Node:
    """An element, or the operation that makes it. mark is the round that a formula's file gives to a product."""
    def __init__(self, code, args, const, made, weight=1, mark=None):
        self.code, self.args, self.const, self.made, self.weight, self.mark = code, args, const, made, weight, mark
        self.shape = SHAPES.setdefault((code,) + tuple(a.shape for a in args if code in LINEAR), len(SHAPES))     # alike sums go side by side


class Graph:
    """Equal operations on equal operands are made once. Operations on constants alone are constants."""
    def __init__(self, bits, public=False):
        self.bits, self.p, self.public = bits, CURVES[bits]['p'], public
        self.nodes, self.inputs, self.literals, self.mark = {}, [], {}, None
        SHAPES.clear()
        self.zero, self.one = self.literal(0), self.literal(1)

    def make(self, code, *args, weight=1):
        key = (code,) + tuple(a.made for a in args)
        if key not in self.nodes:
            const = all(a.const for a in args)
            self.nodes[key] = Node(code, args, const, len(self.nodes), weight, None if any(a.const for a in args) else self.mark)
        return self.nodes[key]

    def leaf(self, const=False):
        self.nodes[len(self.nodes)] = t = Node(None, (), const, len(self.nodes))
        return t

    def input(self, const=False):
        self.inputs.append(self.leaf(const))
        return self.inputs[-1]

    def literal(self, k):
        if k % self.p not in self.literals:
            self.literals[k % self.p] = self.leaf(True)
        return self.literals[k % self.p]

    def add(self, a, b):
        if self.zero in (a, b):
            return a if b is self.zero else b
        while a.weight + b.weight > K['MAX_WEIGHT']:    # a difference carries
            a, b = (self.sub(a, self.zero), b) if a.weight > b.weight else (a, self.sub(b, self.zero)) if a is not b else [self.sub(a, self.zero)] * 2
        return self.make('ADD', a, b, weight=a.weight + b.weight)

    def sub(self, a, b):
        return self.make('SUB', a, b)

    def mul(self, a, b):
        return a if b is self.one else b if a is self.one else self.make('MUL', a, b)

    def times(self, k, a):
        if k < 2:
            return a if k else self.zero
        if k > 128 and not a.const:
            return self.mul(a, self.times(k, self.one))
        if k % 3 == 0 and a.weight <= 2:
            return self.times(k // 3, self.add(self.add(a, a), a))
        return self.add(self.times(k - 1, a), a) if k % 2 else self.times(k // 2, self.add(a, a))

    def power(self, a, e):
        """a^e, by the runs of ones in e"""
        ones = {1: a}

        def shift(x, k):
            for _ in range(k):
                x = self.make('SQR', x)
            return x

        def run(k):     # a^(2^k - 1)
            if k not in ones:
                ones[k] = self.mul(shift(run(k - 1), 1), a) if k % 2 or k - 1 in ones else self.mul(shift(run(k // 2), k // 2), run(k // 2))
            return ones[k]
        x = None
        for i, o in re.findall('(1+)(0*)', bin(e)[2:]):
            x = shift(self.mul(shift(x, len(i)), run(len(i))) if x else run(len(i)), len(o))
        return x

    def root(self, u, v):
        """a root of u / v, if there is one (p is 3 modulo 4)"""
        w = self.make('COPY', self.mul(u, v))      # as a number, so that the proof has one unknown to raise to the power
        return self.power(w, (self.p + 1) // 4) if v is self.one else self.mul(u, self.power(w, (self.p - 3) // 4))

    def value(self, e, names):
        """an expression of formulas/tools/formula.py"""
        t, value = e[0], lambda x: self.value(x, names)
        if t == 'n':
            return self.times(e[1], self.one)
        if t == 'v':
            return names[e[1]]
        if t in ('+', '-', 'neg'):
            sides = [self.zero, self.zero]

            def terms(x, side):
                if x[0] in ('+', '-'):
                    terms(x[1], side), terms(x[2], side ^ (x[0] == '-'))
                elif x[0] == 'neg':
                    terms(x[1], 1 - side)
                else:
                    sides[side] = self.add(sides[side], value(x))
            terms(e, 0)
            return sides[0] if sides[1] is self.zero else self.sub(*sides)
        if t == '*':
            factors = sorted((value(x) for x in e[1] if x[0] != 'n'), key=lambda x: not x.const)
            product = self.one
            for x in factors:
                product = self.mul(product, x)
            return self.times(math.prod(x[1] for x in e[1] if x[0] == 'n'), product)
        if t == '^':
            return self.power(value(e[1]), e[2])
        if t == '/':
            return self.mul(value(e[1]), self.literal(pow(e[2], -1, self.p)))
        if t == 'br':
            return value(e[1])
        m, u, v = map(value, e[1:])     # sel
        mark, self.mark = self.mark, None
        x = self.add(v, self.mul(m, self.sub(u, v)))
        self.mark = mark
        return x

    def given(self, f, line, names):
        """The root r of a line "given": c r^2 = d, stated there or, where the line only fixes the sign, in a claim."""
        r = line['var']
        for l, s in [line['expr']] + [c[1:] for c in f.claims]:
            q = poly(('-', l, s))
            if {dict(m).get(r, 0) for m in q} == {0, 2}:
                part = lambda d, sign: self.value(expression({m: sign * c for m, c in q.items() if dict(m).get(r, 0) == d}, r), names)
                return self.root(part(0, -1), part(2, 1))

    def formula(self, f, args, after=0):
        """The values of the lines of a formula on these inputs. Its rounds count on from after."""
        names = dict(zip(f.ins, args))
        for l in f.lines:
            self.mark = None if l['round'] is None else after + l['round']
            if l['kind'] == 'given':
                names[l['var']] = self.given(f, l, names)
            elif l['kind'] != 'ghost':
                x = self.value(l['expr'], names)
                names[l['var']] = {'line': lambda: x, 'inv': lambda: self.make('INVERT', x), 'sqrt': lambda: self.root(x, self.one),
                                   'iszero': lambda: self.sub(self.literal((self.p + 1) // 2), self.make('SIGN', x))}[l['kind']]()
        self.mark = None
        return names


def expression(q, without):
    e = ('n', 0)
    for m, c in q.items():
        e = ('+' if c > 0 else '-', e, ('*', [('n', abs(int(c)))] + [('^', ('v', v), k) for v, k in m if v != without]))
    return e


class Program:
    """Instructions (code, n, d, a, b), with elements by number and slots in words. width: the products that stand side by side."""
    def __init__(self, g, width, marks=False):
        self.g, self.width, self.marks, self.size = g, width, marks, (g.bits + 7) // 8
        self.ops, self.at, self.uses, self.busy = [], {}, {}, bytearray(K['CAPACITY'] - 8)
        self.pool = b''         # the second input: literals

    def emit(self, code, n=1, d=0, a=0, b=0):
        self.ops.append((code, n, d, a, b))

    def take(self, n):
        step = 1 << min((n - 1).bit_length(), 3)
        places = range(0, len(self.busy) - n, step) if n > 1 else range(len(self.busy) - 1, -1, -1)     # single ones from the top
        at = next((i for i in places if not any(self.busy[i:i + n])), None)
        if at is None:
            raise MemoryError('more than %d elements' % len(self.busy))
        self.busy[at:at + n] = b'\1' * n
        return at

    def pin(self, t, at):
        self.at[t], self.uses[t] = at, math.inf

    def load(self):
        """reads the inputs and the literals; they keep their elements"""
        pool = [k for k in self.g.literals if k > 1]
        for t, name in ((self.g.zero, 'ZERO'), (self.g.one, 'ONE')):
            self.pin(t, self.take(1))
            self.emit('SET', 1, self.at[t], slot(name))
        for source, nodes in enumerate((self.g.inputs, [self.g.literals[k] for k in pool])):
            first = self.take(len(nodes)) if nodes else 0
            for i, t in enumerate(nodes):
                self.pin(t, first + i)
                self.emit('LOAD', self.size, T0, source, self.size * i)
                self.emit('SET', 1, first + i, T0)
        self.pool = b''.join(k.to_bytes(self.size, 'big') for k in pool)
        if any(t.code == 'SIGN' for t in self.g.nodes.values()):
            self.emit('LOAD', 68, ONES, 1, len(self.pool))
            self.pool += (2**540 - 1).to_bytes(68, 'big')

    def store(self, nodes):
        for i, t in enumerate(nodes):
            self.emit('GET', 1, T0, self.at[t])
            self.emit('STORE', self.size, self.size * i, T0)

    def release(self, nodes):
        for t in nodes:
            self.uses[t] -= 1
            if self.uses[t] == 0:
                self.busy[self.at.pop(t)] = 0

    def in_a_row(self, nodes):
        return all(t in self.at and self.at[t] == self.at[nodes[0]] + i for i, t in enumerate(nodes))

    def follows(self, t, u):
        """whether u can stand behind t in one instruction, with no copies of operands"""
        if t in self.at or u in self.at:
            return self.at.get(t, -2) + 1 == self.at.get(u)
        return t is not u and t.code == u.code and all(a is b or self.follows(a, b) for a, b in zip(t.args, u.args))

    def pieces(self, nodes):
        out = [[nodes[0]]]
        below = lambda t: set() if t in self.at else set(t.args).union(*map(below, t.args))
        for t in nodes[1:]:
            if self.follows(out[-1][-1], t) and t not in out[-1] and not any(t in below(u) or u in below(t) for u in out[-1]):
                out[-1].append(t)
            else:
                out.append([t])
        return out

    def row(self, nodes, spare):
        """Makes sums and differences, and puts the nodes side by side. Elements that hold copies go to the list spare."""
        if self.in_a_row(nodes):
            return self.at[nodes[0]]
        at, i = self.take(len(nodes)), 0
        while i < len(nodes):
            piece, t = self.pieces(nodes[i:])[0], nodes[i]
            if t not in self.at:
                self.apply(t.code, piece, at + i)
            else:
                same = len(list(itertools.takewhile(lambda u: u is t, nodes[i:])))
                piece = piece if same == 1 else [t] * same
                self.emit('MOV' if same == 1 else 'FILL', len(piece), at + i, self.at[t])
                spare += range(at + i, at + i + len(piece))
            i += len(piece)
        return at

    def apply(self, code, nodes, at=None):
        """one instruction for all nodes"""
        spare, n = [], len(nodes)
        a, b = ([t.args[i] for t in nodes] for i in (0, -1))
        if code == 'MUL' and len(set(b)) == 1 < n:
            code, b = 'MULBY', b[:1]
        x = self.row(a, spare)
        y = x if a == b else self.row(b, spare)
        at = self.take(n) if at is None else at
        if code == 'INVERT':
            self.emit('GET', 1, T3, x), self.emit('INVERT', self.g.public, T3, T3, slot('P')), self.emit('SET', 1, at, T3)
        elif code == 'COPY':
            self.emit('GET', 1, T0, x), self.emit('WADD', 0, T0, T0, slot('ZERO')), self.emit('SET', 1, at, T0)
        elif code == 'SIGN':    # -1/2 for zero and 1/2 otherwise, as choose in c/windows.c: bit 540 of the sum is clear for zero alone
            other = self.take(1)
            spare.append(other)
            self.emit('GET', 1, T0, x), self.emit('WADD', 0, T0, T0, ONES), self.emit('DIGITS', 1, 0, T0 + 8, 28 | 28 << 8)
            self.emit('DIGITS', 3, 1, slot('ONE')), self.emit('SCAN', 1, other, at, (0, 0, 8))
        else:
            self.emit(code, n, at, x, y)
        for i, t in enumerate(nodes):
            self.at[t] = at + i
            self.release(t.args)
        for i in spare:
            self.busy[i] = 0
        return at

    def compute(self, wanted):
        """List scheduling: of the products whose factors are there, those of the earliest round or on the longest path go first."""
        order, seen = [], set()
        for t in wanted:
            stack = [(t, False)]
            while stack:
                u, done = stack.pop()
                if done:
                    order.append(u)
                elif u not in seen and u not in self.at:
                    seen.add(u)
                    stack += [(u, True)] + [(a, False) for a in u.args]
        for t in order:
            for a in t.args:
                self.uses[a] = self.uses.get(a, 0) + 1
        for t in wanted:
            self.uses[t] = self.uses.get(t, 0) + 1      # until the caller releases it
        needs, key, after = {}, {}, {t: [] for t in order}
        for t in order:     # the products on which t waits
            needs[t] = set().union(*[needs[a] if a.code in LINEAR else {a} for a in t.args if a in seen])
        heavy = [t for t in order if t.code not in LINEAR]
        for t in heavy:
            for a in needs[t]:
                after[a].append(t)
        for t in reversed(heavy):
            later = min((key[u] for u in after[t]), default=0 if not self.marks else math.inf)
            key[t] = later - 1 if not self.marks else later - .001 if t.mark is None else t.mark
        if self.width > 8:      # long rows: each product as early as it can be
            for t in heavy:
                key[t] = 1 + max((key[a] for a in needs[t]), default=0)
        waits = {t: len(needs[t]) for t in heavy}
        ready = [t for t in heavy if not waits[t]]
        while ready:
            ready.sort(key=lambda t: (key[t], t.code, [a.shape for a in t.args], t.made))
            group = [t for t in ready if t.code in PRODUCT and (key[t] <= key[ready[0]] + .5 or not self.marks and self.width <= 8)][:self.width]
            group = group if ready[0].code in PRODUCT else ready[:1]
            self.orient(group)
            orders = [group] + [sorted(group, key=lambda t: self.at.get(t.args[i], math.inf)) for i in (0, -1)]
            group = min(orders, key=lambda o: sum(len(self.pieces([t.args[i] for t in o])) for i in (0, -1)))
            at = self.take(len(group))
            for long, pieces in itertools.groupby(self.pieces(group), lambda piece: len(piece) >= 4):
                for piece in pieces if long else [sum(pieces, [])]:     # long rows need no copies; short ones share an instruction
                    self.apply(piece[0].code if len({t.code for t in piece}) == 1 else 'MUL', piece, at)
                    at += len(piece)
            ready = [t for t in ready if t not in group]
            for u in (u for t in group for u in after[t]):
                waits[u] -= 1
                if not waits[u]:
                    ready.append(u)
        rest = sorted((t for t in set(wanted) if t not in self.at), key=lambda t: (t.shape, t.made))
        while rest:
            self.row(self.pieces(rest[:self.width])[0], [])
            rest = [t for t in rest if t not in self.at]

    def orient(self, group):
        """a factor that all products share goes second"""
        for c in [c for c in group[0].args if all(c in t.args for t in group)][:1]:
            for t in group:
                t.args = t.args[::-1] if t.args[0] is c else t.args

    def words(self, m, ops=None):
        """the program for a machine"""
        out, e = [], lambda i: K['FIELD_AT'] + i * m.unit
        for code, n, d, a, b in (self.ops if ops is None else ops) + [('END', 0, 0, 0, 0)]:
            more = []
            if code in ('MUL', 'MULBY', 'SQR', 'ADD', 'SUB'):
                d, a, b = e(d), e(a), e(b)
            elif code in ('MOV', 'FILL'):
                d, a = e(d), e(a)
            elif code == 'TWICE':
                d = e(d)
            elif code == 'SCAN':    # b: the first digit, the entries before the table, its size
                d, a, b, more = e(d), e(a), b[0], [b[1] * m.entry | b[2] << 32]
            elif code == 'INVERT':
                n, d = m.limbs | n << 4, d | m.passes << 11
            d, a = e(d) if code == 'SET' else d, e(a) if code == 'GET' else a
            assert n < 256 and max(d, a, b) < 65536
            out += [K[code] | n << 8 | d << 16 | a << 32 | b << 48] + more
        return (C.c_uint64 * len(out))(*out)


class Part(C.Structure):
    _fields_ = [('program', C.c_void_p), ('count', C.c_int), ('points', C.c_void_p)]


class Machine:
    """A backend of the interpreter on one curve, with room for tables. The first eight entries are (1/2, 1/2): a scan of them gives a sign."""
    def __init__(self, lib, h, bits, features):
        numbers = (C.c_int * 4)()
        self.lib, self.h, self.bits, self.size = lib, h, bits, (bits + 7) // 8
        self.name = lib.open_curve(h, bits, features, numbers).decode()
        self.unit, self.entry, self.limbs, self.passes = numbers
        self.room, self.out = (C.c_uint64 * (22 * ENTRIES + 8))(), C.create_string_buffer(65536)
        self.tables = C.c_void_p((C.addressof(self.room) + 63) & ~63)
        p = Program(Graph(bits), 1)
        p.emit('SET', 1, 0, slot('HALF_Y')), p.emit('SET', 1, 1, slot('ZERO')), p.emit('SUB', 1, 0, 0, 1)
        self.run(self.job([(p.words(self), [(0, 0, 0, i, 8) for i in range(8)])]), b'', b'', 0)

    def job(self, parts):
        """parts: programs, each with the points (x, y, entries before the table, entry, size) that it leaves for tables"""
        kept = [(w, (C.c_int * (5 * len(pts)))(*[v for x, y, at, i, n in pts for v in (x, y, at * self.entry, i, n)])) for w, pts in parts]
        job = (Part * len(kept))(*[Part(C.addressof(w), len(pts) // 5, C.addressof(pts)) for w, pts in kept])
        job.kept = kept
        return job

    def bytes(self, values):
        return b''.join(v.to_bytes(self.size, 'big') for v in values)

    def run(self, job, in0, in1, results):
        self.lib.run(self.h, job, len(job), self.tables, in0, in1, self.out)
        return [int.from_bytes(self.out[self.size * i:self.size * (i + 1)], 'big') for i in range(results)]

    def time(self, job, in0, in1, runs):
        return self.lib.least(runs, self.h, job, len(job), self.tables, in0, in1, self.out)


def machines():
    """The backends that this processor runs, by curve. REQUIRE in the environment names those that have to be there."""
    lib = C.CDLL(os.environ.get('OUT', NOTE + '/bench/build/ablations/catalogue') + '/machine.so')
    lib.open_curve.restype, lib.least.restype, lib.call.restype = C.c_char_p, C.c_double, C.c_double
    has, f = lib.cpu(), lambda *names: sum(K['FASTP_' + x] for x in names)
    mode = has & f('DIT', 'SB')
    masks = [mode] + [mode | m for m in (f('MULX'), f('A64'), f('A64', 'PAIRS'), f('A64', 'PAIRS', 'SVE2')) if has & m == m]
    masks += [f('MULX', 'AVX2')] * bool(has & f('MULX')) + [has, has | f('NARROW')] * bool(has & f('IFMA'))
    found = {bits: {} for bits in CURVES}
    for h, (bits, mask) in enumerate((b, m) for b in CURVES for m in masks):
        m = Machine(lib, h, bits, mask)
        m.name += '-pairs' * (m.name in found[bits])     # neon on P-521 with FASTP_PAIRS
        found[bits][m.name] = m
    lacking = [x for x in os.environ.get('REQUIRE', '').split() for bits in CURVES if x not in found[bits] and (x, bits) not in (('words', 521), ('neon-pairs', 384))]
    if lacking:
        sys.exit('required, and not run: ' + ' '.join(lacking))
    return {bits: list(ms.values()) for bits, ms in found.items()}
