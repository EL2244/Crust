"""ML-KEM for Neon, emitted as kem_neon.S. c/machine.h holds the contracts. c/kem_neon.h composes the
routines.

The index of a coefficient is 2i + p, with bits i6 ... i0 of i; bit n of the index is i(n - 1). A vector has
eight 16-bit halfwords. Vec records their indices (where) and a bound on their absolute values, so that tables
follow from the indices and every sum is checked against 2^15.

A factor holds, for 32 indices, six vectors: the halfwords with p = 0 and those with p = 1 of the first
sixteen indices, the same for the other sixteen, and the two vectors with p = 1 multiplied by the roots of
their pairs.

Between the routines of an NTT, and of an inverse NTT, a polynomial is stored in index order. The routines
whose names end in _with interleave a Keccak permutation (lone_a64.py) and need x29 and x30 for it, which they
save.

Start with files() at the end, go on to the arithmetic of Routine, then take the sections one by one.
Routine.loop and Table show how one iteration, written once, gets the constants of every iteration.
"""
import os
from core import PLAIN, File, Mem, new, newg
from a64 import A64
from lone_a64 import Lone
from stages_a64 import pace, paced, staged, touched, vectors

Q = 3329
HAT = 17600          # bound of NTT outputs (KEM_HAT_BOUND); files checks it
LOW = range(16)      # the registers whose 16-bit lanes can be operands of a multiplication
POLY, FACTOR = 576, 1024  # bytes of a kem_poly and a kem_factor
BITS = [1 << j % 8 for j in range(16)]
LIFT = Q // 2 + 3 * Q  # rounds the compression and keeps its argument positive
RECIPROCAL = 20159     # 2^26 / q, rounded
RECIPROCAL32 = round(2 ** 31 / Q)


def centred(x):
    return (x + Q // 2) % Q - Q // 2


def reversed7(k):
    return int(f'{k:07b}'[::-1], 2)


def zeta(e):
    return pow(17, e % 256, Q)


def barrett(w):
    """w centred, w' = 2^15 w / q rounded, and the error |2^15 w - q w'|."""
    w = centred(w)
    high = round(w * 2 ** 15 / Q)
    return w, high, abs(w * 2 ** 15 - high * Q)


def product_bound(bound, error):
    """Of y w - t q for |y| <= bound; see Routine.times."""
    return Q // 2 + 1 + (bound * error >> 15)


def halfwords(values):
    """As bytes."""
    return [b for x in values for b in (x & 255, x >> 8 & 255)]


def binomial2(n):
    """The coefficient that Algorithm 8 makes of the nibble n, for eta = 2."""
    return (n & 3).bit_count() - (n >> 2).bit_count()


def run(start):
    """Eight consecutive indices."""
    return range(start, start + 8)


def in_factor(p, start=0):
    """The eight indices with parity p among sixteen."""
    return range(start + p, start + 16, 2)


class Vec:
    """Eight halfwords: the register, their indices and a bound on their absolute values."""

    def __init__(self, reg, where, bound):
        assert bound < 2 ** 15, bound
        self.reg, self.where, self.bound = reg, list(where), bound


def partners(xs, bit):
    """The pairs of vectors whose indices differ in the bit."""
    return [(x, next(y for y in xs if y.where == [p + (1 << bit) for p in x.where]))
            for x in xs if not x.where[0] >> bit & 1]


class Routine:
    """A function with its constants and a loop."""

    def __init__(self, file, name, doc, public=False):
        self.file, self.name = file, name
        self.f = file.function(f'fastpq_kem_{name}_neon', doc, public)
        self.loaded = {}     # constants in registers, by their bytes
        self.data = []       # the bytes of all of them
        self.pointer = None  # to these bytes
        self.first_late = None  # see cut
        pace(self.f)

    def constant(self, values, among=None, count=1):
        """The single register, or row of count registers, that holds these bytes from here until the routine
        ends."""
        key = tuple(values)
        if key not in self.loaded:
            if self.pointer is None:
                self.pointer = self.f.FASTP_ADR(newg, Mem(f'L{self.file.name}_{self.name}'))
            regs = self.f.row(count, among) if count > 1 else [self.f.v(among=among)]
            for i, r in enumerate(regs):
                self.f.ldr(r.q, Mem(self.pointer, len(self.data)))
                self.data += values[16 * i:16 * i + 16]
            self.loaded[key] = regs if count > 1 else regs[0]
        return self.loaded[key]

    def same(self, value):
        """A constant with this value in all halfwords."""
        return self.constant(halfwords([value] * 8)).h8

    def numbers(self):
        """One register has the scalars below, as lanes."""
        low, high = RECIPROCAL32 & 0xffff, RECIPROCAL32 >> 16
        return self.constant(halfwords([Q, -pow(Q, -1, 2 ** 16), RECIPROCAL, 10, Q - 1, 0, low, high]), LOW)

    q = property(lambda self: self.numbers().h[0])
    minus_inverse = property(lambda self: self.numbers().h[1])  # -1 / q modulo 2^16
    over26 = property(lambda self: self.numbers().h[2])         # 2^26 / q
    over15 = property(lambda self: self.numbers().h[3])         # 2^15 / q
    q_less_one = property(lambda self: self.numbers().h[4])
    over31 = property(lambda self: self.numbers().s[3])         # 2^31 / q, in 32 bits

    def loop(self, count, stride, body, steps, early, beside=None):
        """count iterations of body(table). Each advances the indices by stride, and the registers in steps by
        their bytes. The fraction early of an iteration, or if early is not 0 the part before its cut,
        overlaps the previous iteration; FLAT=1 in the environment disables this. beside() writes code for the
        general registers and spreads it over the iteration."""
        f, table = self.f, Table(self, count, stride)
        block = f.blocks[-1]
        before, block.code = block.code, []
        body(table)
        self.hoist_constants(block, before)
        if PLAIN or os.environ.get('FLAT'):
            early = 0
        if self.first_late is None:
            constants = vectors(touched(before) & touched(block.code))
            block.code = [block.code[i] for i in paced(f, block, 32 - len(constants))]
            early *= len(block.code)
        elif early:
            early = block.code.index(self.first_late)
        loop = staged(f, before, count, dict(steps + table.close()), early)
        if beside:
            loop.code = [loop.code[i] for i in paced(f, loop, 30)]
            after = f.blocks.index(loop) + 1
            f.blocks, rest = f.blocks[:after], f.blocks[after:]
            beside()  # writes into the last block, which is now the loop
            f.blocks += rest
            loop.ordered = True

    def hoist_constants(self, block, before):
        """Moves the loads of constants from the block to the end of before."""
        moved = [i for i in block.code if i.op == 'FASTP_ADR' or i.load and i.load.base is self.pointer]
        before += moved
        block.code = [i for i in block.code if i not in moved]

    def cut(self, then):
        """The code of this iteration written before then() is its early part; returns the result of
        then()."""
        at = len(self.f.blocks[-1].code)
        out = then()
        self.first_late = self.f.blocks[-1].code[at]
        return out

    def close(self):
        if self.data:
            self.file.constant(self.name, self.data, 1)

    # Arithmetic

    def times(self, table, ys, w, onto=None):
        """y * w(index) + onto modulo q for each y, by Barrett's multiplication: y w - t q with t the nearest
        integer to y w' / 2^15, w' = 2^15 w / q. The sums are formed in the registers of onto."""
        f, out = self.f, []
        factors = [table.factor(y.where, w) for y in ys]
        quotients = [f.sqrdmulh(new.h8, y.reg.h8, high) for y, (_, high, _) in zip(ys, factors)]
        for y, t, e, (low, _, error) in zip(ys, quotients, onto or [None] * len(ys), factors):
            bound = product_bound(y.bound, error)
            if e:
                assert e.where == y.where
                r = f.mla(e.reg.h8, y.reg.h8, low)
                bound += e.bound
            else:
                r = f.mul(new.h8, y.reg.h8, low)
            f.mls(r.h8, t.h8, self.q)
            out.append(Vec(r, y.where, bound))
        return out

    def reduce(self, x):
        """x - t q in place, with t the nearest integer to 10 x / 2^15."""
        t = self.f.sqrdmulh(new.h8, x.reg.h8, self.over15)
        self.f.mls(x.reg.h8, t.h8, self.q)
        return Vec(x.reg, x.where, product_bound(x.bound, 10 * Q - 2 ** 15))

    def positive(self, x):
        """The residue in 0 to q - 1, for |x| < q: as unsigned numbers, the smaller of x and x + q."""
        assert x.bound < Q
        up = self.f.add(new.h8, x.reg.h8, self.same(Q))
        return Vec(self.f.umin(new.h8, x.reg.h8, up.h8), x.where, Q - 1)

    def add(self, x, y):
        return Vec(self.f.add(new.h8, x.reg.h8, y.reg.h8), x.where, x.bound + y.bound)

    def sums(self, x, y, where):
        """x + y and x - y, the latter at the indices where."""
        return self.add(x, y), Vec(self.f.sub(new.h8, x.reg.h8, y.reg.h8), where, x.bound + y.bound)

    def layer(self, table, xs, bit, w=None):
        """Butterflies x + w y, x - w y on the vectors whose indices differ in the bit; w = 1 if not given."""
        pairs, done = partners(xs, bit), {}
        upper = [y for _, y in pairs]
        products = self.times(table, upper, w) if w else upper
        for (x, y), t in zip(pairs, products):
            done[x], done[y] = self.sums(x, t, y.where)
        return [done[x] for x in xs]

    def shuffle(self, op, shape, xs, bit):
        """trn, zip or uzp, on elements of this shape, of the vectors whose indices differ in the bit."""
        n, done = 8 // int(shape[1:]), {}  # halfwords in an element
        for x, y in partners(xs, bit):
            a, b = ([z.where[i:i + n] for i in range(0, 8, n)] for z in (x, y))
            half = len(a) // 2
            for z, k in ((x, 0), (y, 1)):
                if op == 'trn':
                    elements = [c[i + k] for i in range(0, len(a), 2) for c in (a, b)]
                elif op == 'zip':
                    elements = [c[i + k * half] for i in range(half) for c in (a, b)]
                else:
                    elements = (a + b)[k::2]
                r = self.f.emit(f'{op}{k + 1}', *(getattr(v, shape) for v in (new, x.reg, y.reg)))
                done[z] = Vec(r, sum(elements, []), max(x.bound, y.bound))
        return [done[x] for x in xs]

    # Memory

    def load(self, at, count):
        """count registers, by pairs."""
        out = []
        for i in range(0, count, 2):
            a, b = self.f.v(2)
            self.f.ldp(a.q, b.q, at + 16 * i)
            out += [a, b]
        return out

    def load_vecs(self, at, count, bound):
        """The same, as the first vectors of an iteration, in index order."""
        return [Vec(r, run(8 * i), bound) for i, r in enumerate(self.load(at, count))]

    def load_split(self, at):
        """Sixteen halfwords in FIPS order, split into those at even and those at odd indices."""
        a, b = self.load(at, 2)
        return [self.f.uzp1(new.h8, a.h8, b.h8), self.f.uzp2(new.h8, a.h8, b.h8)]

    def store(self, base, offset, regs):
        for i in range(0, len(regs), 2):
            self.f.stp(regs[i].q, regs[i + 1].q, Mem(base, offset + 16 * i))

    def fields(self, source, first, d, up):
        """Eight d-bit fields starting at bit first of the register, each shifted left by up."""
        f, bits = self.f, [first + d * j for j in range(8)]

        def from_byte(k):
            """Bytes k and k + 1 of each field, shifted into place."""
            index = self.constant([min(b // 8 + k + i, 15) for b in bits for i in (0, 1)])
            x = f.tbl(new.b16, [source.b16], index.b16)
            return f.ushl(new.h8, x.h8, self.constant(halfwords([up + 8 * k - b % 8 for b in bits])).h8)
        x = from_byte(0)
        if max(b % 8 for b in bits) + d > 16:  # some reach into a third byte
            x = f.orr(new.b16, x.b16, from_byte(1).b16)
        return f.and_(new.b16, x.b16, self.constant(halfwords([(2 ** d - 1) << up] * 8)).b16)

    def decompress(self, source, first, d, where):
        """With the field times 2^(15 - d), sqrdmulh rounds as Decompress does."""
        x = self.fields(source, first, d, 15 - d)
        return Vec(self.f.sqrdmulh(new.h8, x.h8, self.q), where, Q - 1)


class Table:
    """A loop's factors, one register of halfwords (a slot) after another, per iteration. Factors that are the
    same in all lanes occupy one lane each and share slots."""

    def __init__(self, routine, count, stride):
        self.r, self.name = routine, routine.name + '_factors'
        self.starts = [stride * i for i in range(count)]  # what each iteration adds to the indices
        self.slots = []      # for each slot, for each iteration, its halfwords
        self.known = {}
        self.shared = None   # the slot that is being filled with lanes
        self.pointer = None

    def slot(self, among=None):
        f = self.r.f
        if self.pointer is None:
            self.pointer = f.FASTP_ADR(newg, Mem(f'L{self.r.file.name}_{self.name}'))
        reg = f.v(among=among)
        f.ldr(reg.q, Mem(self.pointer, 16 * len(self.slots)))
        self.slots.append([[] for _ in self.starts])
        return reg, self.slots[-1]

    def factor(self, where, w):
        """Operands for w and w', and the largest |2^15 w - q w'| over lanes and iterations."""
        each = [[barrett(w(p + start)) for p in where] for start in self.starts]
        low, high = ([[x[k] for x in row] for row in each] for k in (0, 1))
        error = max(x[2] for row in each for x in row)
        key = str(low)
        if key not in self.known:
            if all(len(set(row)) == 1 for row in low):
                self.known[key] = self.lanes(low, high)
            else:
                self.known[key] = self.whole(low), self.whole(high)
        return *self.known[key], error

    def lanes(self, low, high):
        if self.shared is None or len(self.shared[1][0]) == 8:
            self.shared = self.slot(LOW)
        reg, rows = self.shared
        lane = len(rows[0])
        for row, a, b in zip(rows, low, high):
            row += [a[0], b[0]]
        return reg.h[lane], reg.h[lane + 1]

    def whole(self, values):
        reg, rows = self.slot()
        for row, a in zip(rows, values):
            row += a
        return reg.h8

    def close(self):
        """Writes the table; returns the step of its pointer, if the iterations differ."""
        each = [[x for s in self.slots for x in (s[i] + [0] * 8)[:8]] for i in range(len(self.starts))]
        same = all(t == each[0] for t in each)
        if self.slots:
            self.r.file.constant(self.name, each[0] if same else sum(each, []), 2)
        return [] if same else [(self.pointer, 16 * len(self.slots))]


# The transform

def forward(bit):
    """The twiddle factor of Algorithm 9 in the layer that pairs indices differing in this bit."""
    return lambda p: zeta(reversed7((128 >> bit) + (p >> bit + 1)))


def coefficient_bound(bound, bits):
    """The largest result of these layers, with a bound for each coefficient and the error of its own
    factor."""
    bounds = [bound] * 256
    for bit in bits:
        for p in range(256):
            if not p >> bit & 1:
                error = barrett(forward(bit)(p))[2]
                both = bounds[p] + product_bound(bounds[p | 1 << bit], error)
                bounds[p] = bounds[p | 1 << bit] = both
    return max(bounds)


def two_layers_by_tables(r, xs, multiples):
    """The layers on i6 and i5 for noise, without products. xs has indices into tables of c times the
    coefficient, multiples(c). With i = 17^64, a = 17^32 and b = 17^96, for which a i = b and -b i = a, the
    results are x0 + i x2 +- (a x1 + b x3) and x0 - i x2 +- (b x1 + a x3)."""
    def look(table, x):
        regs, bound = table
        return Vec(r.f.tbl(new.b16, [u.b16 for u in regs], x.reg.b16), x.where, bound)
    one, i, a, b = (multiples(c) for c in (1, zeta(64), zeta(32), zeta(96)))
    for k in 0, 1:
        x0, x1, x2, x3 = xs[k::2]
        u0, u2 = r.sums(look(one, x0), look(i, x2), x2.where)
        y0, y1 = r.sums(u0, r.add(look(a, x1), look(b, x3)), x1.where)
        y2, y3 = r.sums(u2, r.add(look(b, x1), look(a, x3)), x3.where)
        xs[k::2] = y0, y1, y2, y3
    return xs


def top_layers(r, out, source, steps, multiples=None):
    """The layers on i6, i5 and i4. source(h) returns the vector at index 32 h. Returns the bound of the
    results."""
    f, bounds = r.f, []

    def body(table):
        xs = [source(h) for h in range(8)]
        if multiples:
            xs = two_layers_by_tables(r, xs, multiples)
        else:
            xs = r.layer(table, xs, 7, forward(7))
            xs = r.layer(table, xs, 6, forward(6))
        for h, x in enumerate(r.layer(table, xs, 5, forward(5))):
            f.str(x.reg.q, Mem(out, 64 * h))
            bounds.append(x.bound)
    r.loop(4, 8, body, [(out, 16)] + steps, 0)
    r.close()
    f.doc += f' The results are bounded by {max(bounds)} in absolute value.'
    return max(bounds)


def store_factor(r, table, out, even, odd):
    """The factor of 64 indices; gamma is the root of Algorithm 11."""
    gammas = r.times(table, odd, lambda p: zeta(2 * reversed7(p >> 1) + 1))
    for k in 0, 2:
        six = even[k], odd[k], even[k + 1], odd[k + 1], gammas[k], gammas[k + 1]
        r.store(out, 48 * k, [x.reg for x in six])


def low_layers(file, bound, factor):
    """to_order or to_factor. Returns the bound of the results."""
    name, doc = ('to_factor', 'as a factor') if factor else ('to_order', 'in place, in FIPS order')
    r = Routine(file, name, f'The layers of Algorithm 9 on i3 to i0, {doc}. '
                f'From halfwords with |x| <= {bound}')
    if factor:
        out, source = r.f.args(2)
        steps = [(out, 192), (source, 128)]
    else:
        out = source = r.f.args(1)[0]
        steps = [(out, 128)]
    bounds = []

    def body(table):
        xs = r.load_vecs(Mem(source), 8, bound)
        xs = r.layer(table, xs, 4, forward(4))
        xs = r.layer(table, xs, 3, forward(3))
        xs = r.shuffle('trn', 'd2', xs, 3)
        xs = r.layer(table, xs, 2, forward(2))
        xs = r.shuffle('trn', 's4', xs, 2)
        xs = r.layer(table, xs, 1, forward(1))
        if factor:
            xs = sorted(r.shuffle('trn', 'h8', xs, 1), key=lambda x: x.where)
            assert all(x.where == list(in_factor(j & 1, 16 * (j >> 1))) for j, x in enumerate(xs))
            store_factor(r, table, out, xs[::2], xs[1::2])
        else:
            xs = sorted(r.shuffle('zip', 's4', xs, 1), key=lambda x: x.where)
            assert all(x.where == list(run(8 * j)) for j, x in enumerate(xs))
            r.store(out, 0, [x.reg for x in xs])
        bounds.append(xs[0].bound)
    r.loop(4, 64, body, steps, 0.5)
    r.close()
    # Vec takes the largest error of a product over lanes and iterations, which for some vectors exceeds HAT.
    # The bound of the first vector holds for all coefficients, followed one by one.
    assert coefficient_bound(bound, (4, 3, 2, 1)) <= bounds[0]
    r.f.doc += f' to halfwords with |x| <= {bounds[0]}.'
    return bounds[0]


def noise(file, eta):
    """Each halfword becomes two tbl indices, one for the low and one for the high byte of a multiple."""
    scratch = ', with 256 bytes of scratch at x2' if eta == 3 else ''
    r = Routine(file, f'noise{eta}', f'Algorithm 8 for eta = {eta} and three layers of Algorithm 9{scratch}.')
    f = r.f
    out, src, counts = f.args(3)
    if eta == 2:  # the indices are the nibble n and n + 16
        values = [binomial2(n) for n in range(16)]
        spread = r.constant([j // 4 for j in range(16)])  # each byte to two halfwords
        shift = r.constant([-4 * (j // 2 % 2) & 255 for j in range(16)])
        keep = r.constant([15] * 16)
        fill = r.constant([0, 16] * 8)

        def source(h):
            x = f.ldr(new.s, Mem(src, 16 * h))
            x = f.tbl(new.b16, [x.b16], spread.b16)
            x = f.ushl(new.b16, x.b16, shift.b16)
            f.bif(x.b16, fill.b16, keep.b16)
            return Vec(x, run(32 * h), 0)
        steps = [(src, 4)]
    else:  # the indices are u, three more than the coefficient, and u + 8
        values = [-3, -2, -1, 0, 1, 2, 3, 0]
        count_bits(r, counts, src)
        eight = r.constant([8] * 16)

        def source(h):
            x = f.ldr(new.d, Mem(counts, 32 * h))
            y = f.add(new.b8, x.b8, eight.b8)
            return Vec(f.zip1(new.b16, x.b16, y.b16), run(32 * h), 0)
        steps = [(counts, 8)]

    def multiples(c):
        """The registers of the table, low bytes and then high bytes, and the bound of its entries."""
        entries = [centred(c * x) for x in values]
        low, high = [m & 255 for m in entries], [m >> 8 & 255 for m in entries]
        regs = r.constant(low + high, count=len(values) // 8)
        return regs if eta == 2 else [regs], max(map(abs, entries))
    return top_layers(r, out, source, steps, multiples)


def count_bits(r, out, src):
    """Three bytes hold four coefficients. With the second three of each six bits inverted, the number of bits
    that are set is the coefficient plus three. The loop ends its block, so the stores precede the loads
    through out."""
    f = r.f

    def part(x, mask):
        return f.and_(new.b16, x.b16, f.movi(new.b16, mask).b16)

    def both(x, x_mask, y, y_mask):
        return f.orr(new.b16, part(x, x_mask).b16, part(y, y_mask).b16)
    count = f.mov(newg, 4)
    at = f.mov(newg, out)
    f.label('count')
    b = f.row(3)
    f.ld3([x.b16 for x in b], Mem(src, step=48))
    b = [f.eor(new.b16, x.b16, f.movi(new.b16, m).b16) for x, m in zip(b, (0x38, 0x8e, 0xe3))]
    six = [part(b[0], 0x3f), both(b[0], 0xc0, b[1], 0x0f), both(b[1], 0xf0, b[2], 0x03), part(b[2], 0xfc)]
    c = [f.cnt(new.b16, x.b16) for x in six]
    pairs = [[op(new.b16, c[i].b16, c[i + 1].b16) for i in (0, 2)] for op in (f.zip1, f.zip2)]
    r.store(at, 0, [op(new.h8, x.h8, y.h8) for x, y in pairs for op in (f.zip1, f.zip2)])
    f.add(at, at, 64)
    f.subs(count, count, 1)
    f.branch('b.ne', 'count')


def expand(file, d):
    r = Routine(file, f'expand{d}', f'Decompress{d} of ByteDecode{d} and three layers of Algorithm 9.')
    f = r.f
    out, src = f.args(2)
    f.add(src, src, 128)  # ldur reaches from -256 to 255

    def source(h):
        back = 16 - d if h >= 4 else 0  # in the upper half, so that no load reads past the end
        x = f.ldur(new.q, Mem(src, 4 * d * h - back - 128))
        return r.decompress(x, 8 * back, d, run(32 * h))
    return top_layers(r, out, source, [(src, d)])


def prepare(file, hat):
    r = Routine(file, 'prepare', f'The factor of an NTT in FIPS order, with |x| <= {hat}.')
    out, a = r.f.args(2)

    def body(table):
        split = [r.load_split(Mem(a, 32 * k)) for k in range(4)]
        even, odd = ([Vec(x[p], in_factor(p, 16 * k), hat) for k, x in enumerate(split)] for p in (0, 1))
        store_factor(r, table, out, even, odd)
    r.loop(4, 64, body, [(out, 192), (a, 128)], 0)
    r.close()


# Rows

def products(r, a, b, sums=None):
    """Algorithm 12 summed over a row, in 32 bits, for 32 indices: sums[group][i2][p], with lanes (i1, i0).
    sums may come with initial values. The eight accumulators are updated in rotation, since some cores have a
    long accumulator latency."""
    f, sums = r.f, sums or [[[None, None], [None, None]] for _ in range(2)]
    for x, y in zip(a, b):
        terms = []  # for each group: p, and the two operands
        for group, b1_gamma in enumerate(r.load(y + 64, 2)):
            a0, a1 = r.load_split(x + 32 * group)
            b0, b1 = r.load(y + 32 * group, 2)
            terms.append([(0, a0, b0), (1, a0, b1), (0, a1, b1_gamma), (1, a1, b0)])
        for first, group in (0, 0), (0, 1), (2, 0), (2, 1):
            for p, u, v in terms[group][first:first + 2]:
                low, high = sums[group]
                if low[p]:
                    f.smlal(low[p].s4, u.h4, v.h4)
                    f.smlal2(high[p].s4, u.h8, v.h8)
                else:
                    low[p] = f.smull(new.s4, u.h4, v.h4)
                    high[p] = f.smull2(new.s4, u.h8, v.h8)
    return sums


def addresses(r, first, k, stride):
    """Addresses of k arrays starting at first. As many share a base register as the offsets of ldp, -1024 to
    1008, allow; beyond 800 there is room for the offsets within this iteration and the next."""
    below = 1024 // stride
    share = below + 1 + 800 // stride
    out = []
    for i in range(k):
        if i % share == 0:
            first = r.f.add(newg, first, stride * (share if i else below))
        out.append(Mem(first, stride * (i % share - below)))
    return out


def moving(arrays, step):
    return [(base, step) for base in dict.fromkeys(m.base for m in arrays)]


def backward(bit):
    """The inverse NTT is a cyclic transform, followed by a twist, with butterflies x + w y whose sums grow
    slowly; w = 1 in the first layer."""
    return lambda p: zeta(-((p >> 1) % 2 ** (bit - 1)) * (256 >> bit))


def routine_with(file, name, doc, arguments, carried, more):
    """A routine and its arguments. When carried, part of a lone permutation is interleaved with it on the
    idle integer units, as more explains; its state is the next argument."""
    if not carried:
        r = Routine(file, name, doc)
        return r, r.f.args(arguments), None
    r = Routine(file, name + '_with', doc + more)
    *regs, state = r.f.args(arguments + 1)
    return r, regs, Lone(file, r.f, state)


def carrying_loop(r, lone, count, stride, body, steps, early):
    """r.loop; with a lone permutation, two of its rounds per iteration replace the overlap."""
    if lone:
        r.loop(count, stride, body, steps, 0, lambda: lone.weave(lambda: lone.rounds(2)))
    else:
        r.loop(count, stride, body, steps, early)


def row(file, k, hat, carried):
    """Returns the bound of the results."""
    r, (tmp, a, b), lone = routine_with(
        file, f'row{k}', f'A row of {k} products and four layers of the inverse NTT, times 2^-16.', 3,
        carried, ' Interleaved with it, the block at x4 is added to the state at x3 + 208, '
        'and 16 rounds follow.')
    f, bounds = r.f, []
    a, b = addresses(r, a, k, POLY), addresses(r, b, k, FACTOR)
    r.numbers()
    if lone:
        lone.begin(f.args(5)[4])
        f.fence()
    largest = 2 * k * 4095 * hat
    assert largest + 2 ** 15 * Q < 2 ** 31

    def body(table):
        xs = []
        for group, sums in enumerate(products(r, a, b)):
            # Montgomery's reduction: with m = -s / q modulo 2^16 the low halves of s + m q are zero
            ms = []
            for even, odd in sums:
                low = f.uzp1(new.h8, even.h8, odd.h8)
                ms.append(f.mul(new.h8, low.h8, r.minus_inverse))
            for i, (m, (even, odd)) in enumerate(zip(ms, sums)):
                f.smlal(even.s4, m.h4, r.q)
                f.smlal2(odd.s4, m.h8, r.q)
                high = f.trn2(new.h8, even.h8, odd.h8)
                xs.append(Vec(high, run(16 * group + 8 * i), (largest >> 16) + Q // 2 + 2))
        xs = r.cut(lambda: r.shuffle('trn', 's4', xs, 3))
        xs = r.layer(table, xs, 1)
        xs = r.shuffle('trn', 'd2', xs, 1)
        if k == 4:  # the sums of four products leave no room for six more layers
            xs = [x if x.where[0] & 4 else r.reduce(x) for x in xs]
        xs = r.layer(table, xs, 2, backward(2))
        xs = r.shuffle('uzp', 's4', xs, 2)
        for bit in 3, 4:
            xs = r.layer(table, xs, bit, backward(bit))
        xs.sort(key=lambda x: x.where)
        assert all(x.where == list(run(8 * j)) for j, x in enumerate(xs))
        r.store(tmp, 0, [x.reg for x in xs])
        bounds.extend(x.bound for x in xs)
    carrying_loop(r, lone, 8, 32, body, [(tmp, 64)] + moving(a, 64) + moving(b, 96), 1)
    r.close()
    f.doc += f' For 0 <= a < 4096 and factors with |x| <= {hat}, the results satisfy |x| <= {max(bounds)}.'
    return max(bounds)


def middle(file, bound, carried):
    """Returns the bound of the results."""
    r, (tmp,), lone = routine_with(
        file, 'middle', 'The last three layers of the inverse NTT, in place.', 1, carried,
        ' Interleaved with them, the last 8 rounds on the state at x1 + 208.')
    f, bounds = r.f, []
    if lone:
        lone.resume(16)
        f.fence()

    def body(table):
        xs = [Vec(f.ldr(new.q, Mem(tmp, 64 * h)), run(32 * h), bound) for h in range(8)]
        for bit in 5, 6, 7:
            xs = r.layer(table, xs, bit, backward(bit))
        for h, x in enumerate(xs):
            f.str(x.reg.q, Mem(tmp, 64 * h))
            bounds.append(x.bound)
    carrying_loop(r, lone, 4, 8, body, [(tmp, 16)], 0.5)
    if lone:
        lone.end()
    r.close()
    f.doc += f' From halfwords with |x| <= {bound} to halfwords with |x| <= {max(bounds)}.'
    return max(bounds)


# From the inverse NTT to bytes

def compress(r, z, d):
    """For z = 2^d x + (q - 1) / 2 modulo q, not negative, Compress_d(x) is floor(z / q) + ((q - 1) / 2 - z) /
    q modulo 2^d, and 1 / q = 1 - 13 * 2^8 modulo 2^16. As (q - 1) / 2 = 13 * 2^7, it drops out for d <= 7,
    and 1 / q leaves it unchanged for d <= 15. Bits above d are not cleared."""
    f = r.f
    assert d <= 8 or d in (10, 11)
    assert z.bound <= 2 * LIFT  # z is LIFT plus a number within z.bound - LIFT
    assert z.bound * (RECIPROCAL * Q - 2 ** 26) < 2 ** 26  # the quotient is exact
    quotient = f.sqdmulh(new.h8, z.reg.h8, r.over26)  # times 2^11
    if d <= 7:
        u = f.neg(new.h8, z.reg.h8)
    else:
        u = f.sub(new.h8, r.same(Q // 2), z.reg.h8)
    if d == 10:    # 13 * 2^8 = 2^8 modulo 2^10
        u = f.add(new.h8, u.h8, f.shl(new.h8, z.reg.h8, 8).h8)
    elif d == 11:  # 13 * 2^8 = q - 1
        f.mla(u.h8, z.reg.h8, r.q_less_one)
    f.ssra(u.h8, quotient.h8, 11)
    return u


def join_fields(r, x, d, width):
    """Joins adjacent d-bit fields in lanes of width bits until the lanes have 64 bits: even lanes shift to
    their top, odd lanes to their bottom. Returns the result and the bit at which the joined field begins."""
    at = 0
    while width < 64:
        lanes = [width - d - at, -at] * (64 // width)
        shifts = [b for s in lanes for b in (s % 2 ** width).to_bytes(width // 8, 'little')]
        shape = {8: 'b16', 16: 'h8', 32: 's4'}[width]
        x = r.f.ushl(getattr(new, shape), getattr(x, shape), getattr(r.constant(shifts), shape))
        at, d, width = width - d, 2 * d, 2 * width
    return x, at


def encode(r, out, xs, d):
    """ByteEncode of the low d bits of 32 halfwords: 4 d bytes."""
    f = r.f
    if d < 8:
        xs = [f.uzp1(new.b16, x.b16, y.b16) for x, y in zip(xs[::2], xs[1::2])]
    if d == 1:  # each byte becomes its bit of the output, and three pairwise sums collect eight
        bits = []
        for x in xs:
            x = f.cmtst(new.b16, x.b16, r.constant([1] * 16).b16)
            bits.append(f.and_(new.b16, x.b16, r.constant(BITS).b16))
        x = f.addp(new.b16, bits[0].b16, bits[1].b16)
        x = f.addp(new.b16, x.b16, x.b16)
        x = f.addp(new.b16, x.b16, x.b16)
        f.str(x.s, Mem(out))
        return
    if d == 4:
        even = f.uzp1(new.b16, xs[0].b16, xs[1].b16)
        odd = f.uzp2(new.b16, xs[0].b16, xs[1].b16)
        f.sli(even.b16, odd.b16, 4)
        f.str(even.q, Mem(out))
        return
    joined = [join_fields(r, x, d, 8 if d < 8 else 16) for x in xs]
    xs, at = [x for x, _ in joined], joined[0][1]
    regs = f.row(len(xs))
    if d == 11:  # two 44-bit numbers fill a 64-bit lane and leave 24 bits over
        for i in 0, 2:
            lower = f.zip1(new.d2, xs[i].d2, xs[i + 1].d2)
            upper = f.zip2(new.d2, xs[i].d2, xs[i + 1].d2)
            f.shl(regs[i].d2, upper.d2, 44 - at)
            f.sri(regs[i].d2, f.shl(new.d2, lower.d2, 20 - at).d2, 20)
            f.ushr(regs[i + 1].d2, upper.d2, 20 + at)
        order = [j for i in (0, 8, 32, 40) for j in [*range(i, i + 8), *range(16 + i, 19 + i)]]
    else:  # 40 bits in each lane
        for x, y in zip(regs, xs):
            f.ushr(x.d2, y.d2, at)
        order = [8 * i + j for i in range(2 * len(xs)) for j in range(5)]
    # order lists the bytes of regs in the order of the output. The stores overlap, and each takes two
    # registers.
    for skip in {5: (0, 4), 10: (0, 14, 24), 11: (0, 6, 22, 28)}[d]:
        first = min(order[skip:skip + 16]) // 16
        index = [j - 16 * first for j in order[skip:skip + 16]]
        assert len(index) == 16 and max(index) < 32
        index = r.constant(index)
        f.stur(f.tbl(new.b16, [regs[first].b16, regs[first + 1].b16], index.b16).q, Mem(out, skip))


def noise_bytes(r, at, d, plus):
    """Algorithm 8 for eta = 2 on 16 bytes: two registers of bytes, 2^(d mod 8) times the coefficients plus
    plus."""
    f = r.f
    x = f.ldr(new.q, Mem(at))
    table = r.constant([(binomial2(n) << d % 8) + plus & 255 for n in range(16)])
    low = f.and_(new.b16, x.b16, r.constant([15] * 16).b16)
    high = f.ushr(new.b16, x.b16, 4)
    even = f.tbl(new.b16, [table.b16], low.b16)
    odd = f.tbl(new.b16, [table.b16], high.b16)
    return [f.zip1(new.b16, even.b16, odd.b16), f.zip2(new.b16, even.b16, odd.b16)]


def addend_u(r, d, noise):
    """LIFT plus 2^d times the noise. The noise changes only the high bytes."""
    f = r.f
    high = noise_bytes(r, noise, d, LIFT >> 8)
    low = r.constant([LIFT & 255] * 16)
    xs = [op(new.b16, low.b16, h.b16) for h in high for op in (f.zip1, f.zip2)]
    return [Vec(x, run(8 * j), (2 << d) + LIFT) for j, x in enumerate(xs)]


def addend_v(r, d, noise, message):
    """The same with the message, added as bytes: 2^d Decompress_1(1) = 2^d (q + 1) / 2 is 2^(d - 1) modulo
    q."""
    f, xs = r.f, []
    small = noise_bytes(r, noise, d, 0)
    m = f.ldr(new.s, Mem(message))
    for j, e in enumerate(small):
        bit = f.tbl(new.b16, [m.b16], r.constant([2 * j] * 8 + [2 * j + 1] * 8).b16)
        bit = f.cmtst(new.b16, bit.b16, r.constant(BITS).b16)
        bit = f.and_(new.b16, bit.b16, r.constant([1 << d - 1] * 16).b16)
        e = f.add(new.b16, e.b16, bit.b16)
        xs += [f.saddw(new.h8, r.same(LIFT), e.b8), f.saddw2(new.h8, r.same(LIFT), e.b16)]
    return [Vec(x, run(8 * j), (5 << d - 1) + LIFT) for j, x in enumerate(xs)]


def addend_m(r, d, v):
    """LIFT plus twice Decompress_d(v)."""
    f = r.f
    if d == 4:
        halves, starts = [f.ldr(new.q, Mem(v))] * 2, (0, 0)
    else:  # 20 bytes, by two loads that overlap
        halves, starts = [f.ldur(new.q, Mem(v, at)) for at in (0, 4)], (0, 32)
    xs = [r.decompress(halves[j // 2], 8 * d * j - starts[j // 2], d, run(8 * j)) for j in range(4)]
    out = []
    for x in xs:
        twice = f.add(new.h8, x.reg.h8, x.reg.h8)
        out.append(Vec(f.add(new.h8, twice.h8, r.same(LIFT)), x.where, 2 * x.bound + LIFT))
    return out


def finish(file, kind, d, bound):
    """finish_uD, finish_vD and finish_mD. One product undoes the twist and the factors 128 and 2^-16, and
    multiplies by 2^d for the compression (by -2 for finish_m, which compresses v minus the row to one
    bit)."""
    added = {'finish_u': 'noise', 'finish_v': 'noise and the message', 'finish_m': 'v'}[kind]
    r = Routine(file, f'{kind}{d}', f'The twist of the inverse NTT, the addition of {added}, Compress and '
                f'ByteEncode, from halfwords with |x| <= {bound}.')
    out, tmp, *extra = r.f.args(4 if kind == 'finish_v' else 3)
    addend = {'finish_u': addend_u, 'finish_v': addend_v, 'finish_m': addend_m}[kind]
    if kind == 'finish_m':
        scale, bits, extra_steps = -2, 1, [4 * d]
    else:
        scale, bits, extra_steps = 2 ** d, d, [16, 4]

    def twist(p):
        return zeta(-(p >> 1)) * pow(128, -1, Q) * 2 ** 16 * scale % Q

    def body(table):
        xs = r.load_vecs(Mem(tmp), 4, bound)
        zs = r.times(table, xs, twist, addend(r, d, *extra))
        encode(r, out, [compress(r, z, bits) for z in zs], bits)
    r.loop(8, 32, body, [(tmp, 64), (out, 4 * bits), *zip(extra, extra_steps)], 0.6 if d > 8 else 0)
    r.close()


# Keys

def encode12(r, out, offset, even, odd):
    """Eight pairs of 12-bit numbers, as 24 bytes."""
    f = r.f
    a, b = f.row(2)
    f.mov(a.b16, even.b16)
    f.sli(a.h8, odd.h8, 12)
    f.ushr(b.h8, odd.h8, 4)
    order = [x for j in range(8) for x in (2 * j, 2 * j + 1, 16 + 2 * j)]
    for skip in 0, 8:
        x = f.tbl(new.b16, [a.b16, b.b16], r.constant(order[skip:skip + 16]).b16)
        f.stur(x.q, Mem(out, offset + skip))


def key_row(file, k, hat):
    r = Routine(file, f'key_row{k}', f'ByteEncode12 of a column of {k} products and noise, '
                f'for 0 <= a < q, and e and the factors with |x| <= {hat}.')
    f = r.f
    out, a, b, e = f.args(4)
    a, b = addresses(r, a, k, POLY * k), addresses(r, b, k, FACTOR)
    r.numbers()
    largest = 2 * k * Q * hat + hat
    assert largest < 2 ** 31
    bound = Q // 2 + 1 + (largest * abs(RECIPROCAL32 * Q - 2 ** 31) >> 31)

    def widened(xs):
        return [[f.sxtl(new.s4, x.h4) for x in xs], [f.sxtl2(new.s4, x.h8) for x in xs]]

    def body(table):
        start = [widened(r.load_split(Mem(e, 32 * group))) for group in range(2)]
        for group, (low, high) in enumerate(products(r, a, b, start)):
            pair = []
            for p in 0, 1:  # x - t q, with t the nearest integer to x / q, needs the low halfwords only
                t_low = f.sqrdmulh(new.s4, low[p].s4, r.over31)
                t_high = f.sqrdmulh(new.s4, high[p].s4, r.over31)
                x = f.uzp1(new.h8, low[p].h8, high[p].h8)
                t = f.uzp1(new.h8, t_low.h8, t_high.h8)
                f.mls(x.h8, t.h8, r.q)
                pair.append(r.positive(Vec(x, in_factor(p, 16 * group), bound)).reg)
            encode12(r, out, 24 * group, *pair)
    r.loop(8, 32, body, [(out, 48), (e, 64)] + moving(a, 64) + moving(b, 96), 0.6)
    r.close()


def pack12(file, hat):
    r = Routine(file, 'pack12', f'ByteEncode12 of a modulo q, for |a| <= {hat}.')
    f = r.f
    out, a = f.args(2)

    def body(table):
        for group in range(4):
            pair = f.row(2)
            f.ld2([x.h8 for x in pair], Mem(a, step=32))
            xs = [Vec(x, in_factor(p, 16 * group), hat) for p, x in enumerate(pair)]
            encode12(r, out, 24 * group, *[r.positive(r.reduce(x)).reg for x in xs])
    r.loop(4, 64, body, [(out, 96)], 0)
    r.close()


def twelve(r, regs, first):
    """Eight 12-bit numbers starting at byte first of the registers."""
    f = r.f
    index = r.constant([first + 3 * (j // 4) + (0, 1, 1, 2)[j % 4] for j in range(16)])
    x = f.tbl(new.b16, [x.b16 for x in regs], index.b16)
    x = f.ushl(new.h8, x.h8, r.constant(halfwords([0, -4] * 4)).h8)
    f.bic(x.h8, 0xf0, 'lsl #8')
    return x


def unpack12(file):
    r = Routine(file, 'unpack12', 'ByteDecode12; returns nonzero if a number is q or more.')
    f = r.f
    a, src = f.args(2)
    q = r.same(Q)
    most = [f.movi(new.b16, 0) for _ in range(2)]

    def body(table):
        for k in range(2):
            b = f.row(3)
            f.ld1([x.b16 for x in b], Mem(src, step=48))
            xs = [twelve(r, b[:1], 0), twelve(r, b[:2], 12), twelve(r, b[1:], 8), twelve(r, b[2:], 4)]
            r.store(a, 64 * k, xs)
            for x in xs:
                f.umax(most[k].h8, most[k].h8, x.h8)
    r.loop(4, 64, body, [(a, 128)], 0)
    x = f.umax(new.h8, most[0].h8, most[1].h8)
    x = f.cmhs(new.h8, x.h8, q)
    x = f.umaxv(new.h, x.h8)
    f.umov(f.returns().w, x.h[0])
    r.close()


def sample(file):
    """An iteration consumes 84 bytes, seven vectors of candidates. The eight verdicts of a vector select a
    row of kept, a tbl index that moves the accepted halfwords to the front. The verdicts and their counts
    reach the general registers with two fmov."""
    r = Routine(file, 'sample', 'Algorithm 7 on blocks of 168 bytes. '
                'Branches and addresses depend on the bytes.', public=True)
    f = r.f
    a, src, blocks, count = f.args(4)
    rows = [[b for j in range(8) if m >> j & 1 for b in (2 * j, 2 * j + 1)] for m in range(256)]
    rows = [b for row in rows for b in row + [255] * (16 - len(row))]
    kept = f.FASTP_ADR(newg, file.constant('kept', rows, 1))
    q = r.same(Q)
    bits = r.constant(BITS)
    end = f.add(newg, a, 512)
    at = f.add(newg, a, count, 'lsl #1')
    twos = f.mov(newg, 0x0202020202020202)
    f.add(blocks, blocks, blocks)
    f.label('more', 4)
    xs = [twelve(r, [f.ldur(new.q, Mem(src, 12 * j))], 0) for j in range(7)]
    below = [f.cmhi(new.h8, q, x.h8) for x in xs]
    below.append(below[-1])
    m = []
    for x, y in zip(below[::2], below[1::2]):
        both = f.uzp1(new.b16, x.b16, y.b16)
        m.append(f.and_(new.b16, both.b16, bits.b16))
    while len(m) > 1:
        m = [f.addp(new.b16, x.b16, y.b16) for x, y in zip(m[::2], m[1::2])]
    m = f.addp(new.b16, m[0].b16, m[0].b16)  # byte j has the verdicts of vector j
    verdicts = f.fmov(newg, m.d)
    counts = f.fmov(newg, f.cnt(new.b8, m.b8).d)
    sums = f.mul(newg, counts, twos)  # byte j has twice the sum of the counts up to j, at most 128
    # byte offset of the end of the output of vector j
    ends = [f.ubfx(newg, sums, 8 * j, 8) for j in range(7)]
    f.note('the last three vectors go to the spare halfwords if the first four fill the polynomial')
    spare = f.sub(newg, end, ends[3])
    with f.together():
        f.cmp(at, spare)
        later = f.csel(newg, at, spare, 'lo')
    for j, x in enumerate(xs):
        order = f.ldr(new.q, Mem(kept, index=f.ubfx(newg, verdicts, 8 * j, 8), scale=16))
        x = f.tbl(new.b16, [x.b16], order.b16)
        f.str(x.q, Mem(at if j < 4 else later, index=ends[j - 1] if j else None, region=a))
    f.add(at, at, ends[6])
    f.add(src, src, 84)
    f.subs(blocks, blocks, 1)
    f.ccmp(at, end, 2, 'ne')  # with no input left, the carry flag is set and the loop ends
    f.branch('b.lo', 'more', after=2)
    r.hoist_constants(f.blocks[-2], f.blocks[0].code)
    with f.together():
        f.cmp(at, end)
        f.csel(at, at, end, 'lo')
    f.ubfx(f.returns(), f.sub(newg, at, a), 1, 16)
    r.close()


def select(file, k, size, step):
    r = Routine(file, f'select{k}', 'key if the ciphertexts are equal, else other.')
    f = r.f
    out, key, other, c, c2 = f.args(5)
    differ = [f.movi(new.b16, 0) for _ in range(2)]
    count = f.mov(newg, size // step)
    f.label('loop', 4)
    for i in range(0, step, 32):
        for s, x, y in zip(differ, r.load(Mem(c, i), 2), r.load(Mem(c2, i), 2)):
            f.orr(s.b16, s.b16, f.eor(new.b16, x.b16, y.b16).b16)
    f.add(c, c, step)
    f.add(c2, c2, step)
    f.subs(count, count, 1)
    f.branch('b.ne', 'loop')
    x = f.orr(new.b16, differ[0].b16, differ[1].b16)
    x = f.umaxv(new.s, x.s4)
    x = f.dup(new.s4, x.s[0])
    same = f.cmeq(new.s4, x.s4, 0)
    xs = r.load(Mem(other), 2)
    for x, y in zip(xs, r.load(Mem(key), 2)):
        f.bit(x.b16, y.b16, same.b16)
    r.store(out, 0, xs)


def files():
    """Each routine is written for the bound that the routines before it return."""
    machine = A64()
    machine.pool['g'] += [29, 30]
    file = File(machine, 'kem_neon', 'ML-KEM for Neon.')
    top = max([noise(file, eta) for eta in (2, 3)] + [expand(file, d) for d in (10, 11)])
    transformed = [low_layers(file, top, factor) for factor in (False, True)]
    assert max(transformed) <= HAT
    prepare(file, HAT)
    bound = max([middle(file, max([row(file, k, HAT, carried) for k in (2, 3, 4)]), carried)
                 for carried in (False, True)])
    for kind, ds in ('finish_u', (10, 11)), ('finish_v', (4, 5)), ('finish_m', (4, 5)):
        for d in ds:
            finish(file, kind, d, bound)
    for k, size, step in (2, 768, 64), (3, 1088, 64), (4, 1568, 224):
        key_row(file, k, HAT)
        select(file, k, size, step)
    pack12(file, HAT)
    unpack12(file)
    sample(file)
    yield file
