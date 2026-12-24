"""ML-DSA on x86-64: the NTT (FIPS 204, Algorithm 41), and the product of a row of the matrix by a vector with
the inverse NTT (Algorithms 48 and 42). The routines in dsa_x86.py call these through transform and inverse.

Products by constants use Shoup's method: v w - floor(v w' / 2^32) q with w' = w 2^32 / q. Only the sums of
products (first_layer) and the last sums (final_layer) are reduced otherwise. Vec tracks the ranges and
refuses an overflow.

hat    Of two neighbouring registers x and y, one register holds the even entries (those of x in the low words
       of quadwords, those of y in the high words) and the next the odd entries. The last layer leaves them
       so, and it suits a matrix in the order of FIPS 204: vpmuldq reads low words, and vmovshdup brings high
       words down. The 64-bit sums of even and odd entries go straight into the first layer of the inverse.
order  A polynomial outside the NTT domain. In 512-bit registers it is in index order and fits in 16
       registers. In 256-bit registers it goes through memory midway, and eight entries lie in the order
       0 1 4 5 2 3 6 7, which three exchanges within pairs of registers turn into hat and back.

The inverse has to undo the factors 256 and 2^-32. An entry gets this scale with the first twiddle factor that
it meets; entry 0 meets none and gets a product of its own.

Read Roots.times, forward and last_layers, then products, first_layer and row."""
from core import Mem, new, newg
from dsa_lanes_x86 import Code, Vec

Q, R = 8380417, 2 ** 32
ROOTS = [pow(1753, int(f'{k:08b}'[::-1], 2), Q) for k in range(256)]
SCALE = R * pow(256, -1, Q) % Q
ENTRY = 2 ** 19  # bound before the NTT,
OPENED = 21 * Q // 10  # after its first two layers (256-bit registers),
HAT = 41 * Q // 5  # and at its end
MIDWAY = 36 * Q  # bound before the last two layers of the inverse (256-bit registers)
OUT = 8 * Q // 5  # the inverse ends in [0, OUT]
LONGEST = 7  # entries in a row of the matrix
RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11 = 0, 1, 2, 6, 7, 8, 9, 10, 11


def root(i, step):
    """The twiddle factor for entry i in the layer whose butterflies join entries step apart."""
    return ROOTS[128 // step + i // (2 * step)]


def inverse_root(i, step):
    """The same for the inverse. An entry with i % step == 0 has met no factor yet."""
    return pow(root(i, step), -1, Q) * (SCALE if i % step == 0 else 1) % Q


def order(t, n):
    """The entries in register n of a polynomial."""
    if t.lanes == 8:
        return [8 * n + i for i in (0, 1, 4, 5, 2, 3, 6, 7)]
    return list(range(16 * n, 16 * n + 16))


class Roots:
    """A loop of body(c, roots, turn) with a table of the factors of its products, in the order of use. The
    code is that of turn 0; dry runs of all turns collect their tables, which must have the same layout."""

    def __init__(self, c, name, turns, body, pointers={}):
        self.singles = 0  # words before the vectors of factors; the first dry run counts them
        tables, layouts = [], []
        for turn in [0, *range(turns)]:
            self.begin(c.dry())
            self.base = self.c.g()
            body(self.c, self, turn)
            self.singles = -(-len(self.single) // 16) * 16
            tables.append(self.single + [0] * (self.singles - len(self.single)) + self.wide)
            layouts.append(self.layout)
        tables, layouts = tables[1:], layouts[1:]
        assert all(layout == layouts[0] for layout in layouts), name
        self.begin(c)
        if all(table == tables[0] for table in tables):
            self.base = c.leaq(newg, c.file.constant(name, tables[0], 4))
        else:
            self.base = c.leaq(newg, c.file.constant(name, sum(tables, []), 4))
            pointers = {self.base: 4 * len(tables[0]), **pointers}
        c.repeat(turns, pointers, lambda: body(c, self, 0), name)

    def begin(self, c):
        self.c, self.single, self.wide, self.seen, self.layout = c, [], [], {}, []

    def operands(self, w, quotient, varied):
        """The operands for w' in even lanes, w' in odd lanes (both read from low words) and w."""
        c, n = self.c, len(w)
        if len(set(w)) == 1 and not varied:  # one factor: broadcast from memory on AVX-512, else two vectors
            both = quotient[0], w[0]
            if both not in self.seen:
                self.seen[both] = len(self.single)
                self.single += both if c.t.evex else quotient + w
            m = Mem(self.base, 4 * self.seen[both])
            self.layout.append(('single', m.offset))
            if c.t.evex:
                return m.sized(8, True), m.sized(8, True), (m + 4).sized(4, True)
            return m, m, m + 4 * n
        m = Mem(self.base, 4 * (self.singles + len(self.wide)))
        if w[::2] == w[1::2] and not varied:  # one factor a quadword: w' in the low word, w in the high
            self.layout.append(('pairs', m.offset))
            self.wide += [x for pair in zip(quotient[::2], w[::2]) for x in pair]
            return m, m, c.vmovshdup(new, m)
        self.layout.append(('full', m.offset))
        self.wide += quotient + w
        return m, c.vmovshdup(new, m), m + 4 * n

    def times(self, v, w, unsigned=False, varied=False):
        """v w mod q, lane by lane. varied: the lanes have different factors in some turn, so all turns take
        the full layout."""
        c = self.c
        if unsigned:  # w' rounded down: the quotient falls short by less than 1 + v / 2^32
            assert v.low >= 0
            quotient = [x * R // Q for x in w]
            product, low, high = c.vpmuludq, 0, Q + v.high * Q // R
        else:  # w centred, w' rounded: off by |v| / 2^33 either way, and short by less than 1 for the floor
            assert v.size < 2 ** 31
            w = [x - Q if x > Q // 2 else x for x in w]
            quotient = [(2 * x * R + Q) // (2 * Q) for x in w]
            error = v.size * Q // (2 * R)
            product, low, high = c.vpmuldq, -error - 1, Q + error
        for_even, for_odd, factor = self.operands(w, quotient, varied)
        even = product(new, v.reg, for_even)
        odd = product(new, c.vmovshdup(new, v.reg), for_odd)
        h = high_words(c, even, odd)  # floor(v w' / 2^32)
        vw = c.vpmulld(new, v.reg, factor)
        hq = c.vpmulld(new, h, c.const(Q, hold=True))
        return Vec(c.vpsubd(new, vw, hq), v.at, low, high)


def high_words(c, even, odd):
    """The high words of the quadwords of even and odd, alternating."""
    if c.t.evex:
        return c.vmovshdup(odd, even, mask=c.mask(0x5555))
    return c.vpblendd(new, c.vmovshdup(new, even), odd, 0xaa)


def add(c, u, v):
    return Vec(c.vpaddd(new, u.reg, v.reg), u.at, u.low + v.low, u.high + v.high)


def sub(c, u, v):
    return Vec(c.vpsubd(new, u.reg, v.reg), v.at, u.low - v.high, u.high - v.low)


def layer(vs, step, butterfly):
    """Applies butterfly to the registers whose entries lie step apart."""
    vs, first = list(vs), {v.at[0]: n for n, v in enumerate(vs)}
    for n, u in enumerate(vs):
        if not u.at[0] & step:
            m = first[u.at[0] + step]
            assert vs[m].at == [i + step for i in u.at]
            vs[n], vs[m] = butterfly(u, vs[m])
    return vs


def forward(c, roots, vs, step):
    def butterfly(u, v):  # u + w v, u - w v
        r = roots.times(v, [root(i, step) for i in v.at])
        return add(c, u, r), sub(c, u, r)
    return layer(vs, step, butterfly)


def backward(c, roots, vs, step, shift=0):
    """The entries are those in vs plus shift."""
    def butterfly(u, v):  # u + v, (u - v) / w
        total = add(c, u, v)
        scaled = v.at[0] % step == 0 and step >= 64  # in turn 0 one lane takes the scale, in later turns none
        return total, roots.times(sub(c, u, v), [inverse_root(i + shift, step) for i in v.at], varied=scaled)
    return layer(vs, step, butterfly)


# Exchanges within a pair of registers x, y. Each returns the register for side 0 or 1 and its entries.

def part(v, size, k):
    return v.at[size * k:size * k + size]


def words(c, x, y, side):
    """In each 16 bytes the even or the odd words, two of x and two of y."""
    at = [v.at[first + side + k] for first in range(0, len(x.at), 4) for v in (x, y) for k in (0, 2)]
    return c.vshufps(new, x.reg, y.reg, (0x88, 0xdd)[side]), at


def quads(c, x, y, side):
    """In each 16 bytes the low or the high quadword of x and of y."""
    at = [i for lane in range(len(x.at) // 4) for v in (x, y) for i in part(v, 2, 2 * lane + side)]
    return (c.vpunpcklqdq, c.vpunpckhqdq)[side](new, x.reg, y.reg), at


def halves(c, x, y, side):
    """The low or the high half of x and of y."""
    n = len(x.at)
    at = part(x, n // 2, side) + part(y, n // 2, side)
    if not c.t.evex:
        return c.vperm2i128(new, x.reg, y.reg, (0x20, 0x31)[side]), at
    return c.vshufi64x2(new, x.reg, y.reg, (0x44, 0xee)[side] if n == 16 else (0, 3)[side]), at


def quarters(c, x, y, side):
    """The even or the odd quarters, two of x and two of y (512 bits)."""
    at = [i for v in (x, y) for k in (0, 2) for i in part(v, 4, k + side)]
    return c.vshufi64x2(new, x.reg, y.reg, (0x88, 0xdd)[side]), at


def bit_out(bit):
    """512 bits: the 32 entries of a pair are numbered by five bits. The bit with the given value selects the
    register; the top bit takes its place in the number of the lane."""
    def swap(c, x, y, side):
        both = x.at + y.at
        at = [min(both) + (lane & ~bit) + bit * side + (16 if lane & bit else 0) for lane in range(16)]
        into = x.reg if side else c.vmovdqa(new, x.reg)  # vpermt2d overwrites its first table
        return c.vpermt2d(into, c.const([both.index(i) for i in at]), y.reg), at
    return swap


def exchange(c, vs, how):
    out = []
    for x, y in zip(vs[::2], vs[1::2]):
        for side in (0, 1):
            out.append(Vec(*how(c, x, y, side), min(x.low, y.low), max(x.high, y.high)))
    return out


# The NTT

def last_layers(c, roots, vs, step, out):
    """The layers from step to the end; stores the result as hat."""
    n = c.t.lanes
    while step >= n:
        vs = forward(c, roots, vs, step)
        step //= 2
    for how in (quads, halves, words) if n == 8 else (halves, quarters, bit_out(2), words):
        vs = forward(c, roots, exchange(c, vs, how), step)
        step //= 2
    for k, v in enumerate(vs):
        first = vs[0].at[0] + k // 2 * 2 * n + k % 2
        assert v.at == [first + 2 * (lane // 2) + n * (lane % 2) for lane in range(n)] and v.size <= HAT
        c.vmovdqa(Mem(out, 4 * n * k), v.reg)


def strided(t):
    """The registers of a polynomial that are held together for the layers with steps 128 and 64."""
    if t.lanes == 16:
        return range(16)
    return [8 * k + a for a in range(t.group // 4) for k in range(4)]


def entering(c):
    return [Vec(c.named('v', k), order(c.t, n), -ENTRY, ENTRY) for k, n in enumerate(strided(c.t))]


def transform_end(file, t):
    """The part of the NTT that all routines share; for 256 bits also opening, the first two layers."""
    where = f'at rdi, after two layers, |x| <= {OPENED / Q:.1f} q.'
    if t.lanes == 16:
        where = 'in zmm0 to zmm15, |x| <= 2^19.'
    c = Code(file, t, 'transform', f'Stores hat at rdi, |x| <= {HAT / Q:.1f} q; rax and r10 are preserved. '
             f'The polynomial is {where}', local=True)
    out, = c.args(1)
    c.f.result = [c.named('g', RAX), c.named('g', R10)]
    if t.lanes == 16:
        Roots(c, 'forward', 1, lambda c, roots, _: last_layers(c, roots, entering(c), 128, out))
        return

    def rest(c, roots, turn):
        vs = [Vec(c.vmovdqa(new, Mem(out, 32 * n)), order(t, t.group * turn + n), -OPENED, OPENED)
              for n in range(t.group)]
        last_layers(c, roots, vs, 32, out)
    Roots(c, 'forward', 32 // t.group, rest, {out: 32 * t.group})

    c = Code(file, t, 'opening', f'Two layers on the first {t.group} vector registers, |x| <= 2^19, stored '
             f'to rdi, which is advanced. Changes r11 and vector registers below {t.spared}.', sparing=True)
    out, = c.args(1)
    c.f.result = [out]

    def opening(c, roots, _):
        for v in forward(c, roots, forward(c, roots, entering(c), 128), 64):
            assert v.size <= OPENED
            c.vmovdqa(Mem(out, 4 * v.at[0]), v.reg)
    Roots(c, 'opening', 1, opening)
    c.addq(out, 8 * t.group)


def transform(c, source, step, load, last=None, returns=False):
    """The NTT, as hat at rdi. load(n, to) brings register n of the polynomial into to, within ENTRY; source
    advances by step bytes for 8 entries. last() runs after the loads. Ends in a jump, or a call (returns)."""
    t, out = c.t, c.named('g', RDI)
    regs = [c.named('v', k) for k in range(t.group)]

    def body():
        for n, to in zip(strided(t), regs):
            load(n, to)
        if t.lanes == 8:
            c.fence()
            writes = [out, c.named('g', R11), c.named('k', 1)] + [c.named('v', k) for k in range(t.spared)]
            c.callq(f'fastpq_dsa_opening_{t.name}', reads=regs + [out], writes=writes)
    c.repeat(256 // t.lanes // t.group, {source: step * t.group // 4}, body, 'opening')
    if t.lanes == 8:
        c.subq(out, 256)
    if last:
        last()
    c.fence()
    reads = [out] + c.f.result + (regs if t.lanes == 16 else [])
    if returns:
        c.callq(f'fastpq_dsa_transform_{t.name}', reads=reads, writes=changed(c, RAX, R10))
    else:
        c.jmp(f'fastpq_dsa_transform_{t.name}', reads=reads)


def changed(c, *preserved):
    """The caller-saved registers, without the general registers that are preserved."""
    general = [n for n in (RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11) if n not in preserved]
    return [c.named('g', n) for n in general] + \
        [c.named(kind, n) for kind in 'vk' for n in c.t.machine.pool[kind]]


# A row: products and the inverse NTT

def products(c, first, then, terms, pairs):
    """Sums of products in 64 bits: one term at the addresses first, and as many as terms says from then on.
    For each pair of registers x, y: the even and the odd entries of x, then those of y."""
    n, sums = c.t.bytes, {}

    def term(poly, hat):
        for p in range(pairs):
            parity = [c.vmovdqu(new, Mem(hat, n * (2 * p + odd))) for odd in (0, 1)]
            for y in (0, 1):
                for odd in (0, 1):
                    left, right = parity[odd], Mem(poly, n * (2 * p + y))
                    if y:  # a shuffle of the register saves a second load of hat
                        left = c.vmovshdup(new, left)
                    if odd:
                        right = c.vmovshdup(new, right)
                    product = c.vpmuldq(new, left, right)
                    if (p, y, odd) in sums:
                        c.vpaddq(sums[p, y, odd], sums[p, y, odd], product)
                    else:
                        sums[p, y, odd] = product
    term(*first)
    left = c.movq(newg, terms)
    poly, hat = (c.movq(newg, p) for p in then)
    c.label('terms', 4)
    term(poly, hat)
    c.addq(poly, 1024)
    c.addq(hat, 1024)
    c.decq(left)
    c.branch('jne', 'terms')
    return [[(sums[p, y, 0], sums[p, y, 1]) for y in (0, 1)] for p in range(pairs)]


def first_layer(c, roots, first, sums):
    """Sum and difference of even and odd entries in 64 bits, Montgomery reduction, and the twiddle factor."""
    n = c.t.lanes
    most = 2 * (LONGEST * Q * HAT + HAT * HAT)  # the row, and c t1 in verification; two sums are added
    assert most + R // 2 * Q < 2 ** 63

    def reduced(op, odd):
        halves = []
        for even_sum, odd_sum in sums:
            x = op(new, even_sum, odd_sum)
            m = c.vpmuldq(new, x, c.const(pow(Q, -1, R)))  # low word: x / q mod 2^32
            mq = c.vpmuldq(new, m, c.const(Q, hold=True))
            halves.append(c.vpsubq(new, x, mq))  # high word: x / 2^32 mod q
        at = [first + lane + y + k + odd for lane in range(0, n, 4) for y in (0, n) for k in (0, 2)]
        return Vec(c.vshufps(new, *halves, 0xdd), at, -most // R - Q // 2 - 1, most // R + Q // 2 + 1)
    total, difference = reduced(c.vpaddq, 0), reduced(c.vpsubq, 1)
    return [total, roots.times(difference, [inverse_root(i, 1) for i in difference.at])]


def row(file, t):
    c = Code(file, t, 'row', local=True,
             doc='The inverse transform of the product of poly at r8 by hat at r9, plus rcx more from rdi '
             f'and rsi onward, to rdx.\nResults lie in [0, {OUT / Q:.1f} q]. rax, rdx, r10 and r11 are '
             'preserved.')
    poly, hat, out, terms, *first = c.args(6)
    c.f.result = [c.named('g', n) for n in (RAX, RDX, R10, R11)]
    c.f.restored = [out]
    n, pair = t.lanes, []  # pair: the indices and bounds of what opening stores for two registers

    def store(c, vs):
        for v in vs:
            c.vmovdqa(Mem(out, 4 * (v.at[0] - vs[0].at[0])), v.reg)

    def opening(c, roots, turn):
        for p, sums in enumerate(products(c, first, (poly, hat), terms, 2)):
            pair[:] = first_layer(c, roots, 2 * n * (2 * turn + p), sums)
            for k, v in enumerate(pair):
                c.vmovdqa(Mem(out, 4 * n * (2 * p + k)), v.reg)

    def middle(c, roots, turn):
        vs = []
        for k in range(t.group):
            v, start = pair[k % 2], n * (t.group * turn + k - k % 2)
            x = c.vmovdqa(new, Mem(out, 4 * n * k))
            vs.append(Vec(x, [start + i % (2 * n) for i in v.at], v.low, v.high))
        step = 2
        for how in (words, halves, words) if n == 8 else (words, bit_out(4), halves, quarters):
            vs = exchange(c, vs, how)
            if step < n:  # the last exchange restores the order
                vs = backward(c, roots, vs, step)
                step *= 2
        assert [v.at for v in vs] == [order(t, t.group * turn + k) for k in range(len(vs))]
        for step in (n, 2 * n, 4 * n):
            vs = backward(c, roots, vs, step)
        if n == 16:
            vs = final_layer(c, roots, vs)
        assert n == 16 or all(v.size <= MIDWAY for v in vs)
        store(c, vs)

    def closing(c, roots, turn):
        shift = 2 * t.group * turn
        vs = [Vec(c.vmovdqa(new, Mem(out, 32 * k)), order(t, k), -MIDWAY, MIDWAY) for k in strided(t)]
        store(c, final_layer(c, roots, backward(c, roots, vs, 64, shift), shift))

    Roots(c, 'products', 64 // n, opening, dict.fromkeys((poly, hat, out, *first), 16 * n))
    c.subq(out, 1024)
    if n == 16:
        Roots(c, 'backward', 1, middle)
        return
    Roots(c, 'backward', 32 // t.group, middle, {out: 32 * t.group})
    c.subq(out, 1024)
    Roots(c, 'closing', 32 // t.group, closing, {out: 8 * t.group})
    c.subq(out, 256)


def final_layer(c, roots, vs, shift=0):
    """The layer with step 128. A multiple of q makes all results nonnegative."""
    def butterfly(u, v):
        lift = -(-(u.size + v.size) // Q) * Q
        u = Vec(c.vpaddd(new, u.reg, c.const(lift)), u.at, u.low + lift, u.high + lift)
        has_zero = u.at[0] == 0  # in turn 0 this register holds entry 0
        s = add(c, u, v)
        d = roots.times(sub(c, u, v), [inverse_root(i + shift, 128) for i in v.at], True, has_zero)
        if has_zero:
            return roots.times(s, [1 if i + shift else SCALE for i in u.at], True, True), d
        top = c.vpsrld(new, s.reg, 23)
        multiple = c.vpmulld(new, top, c.const(Q, hold=True))
        high = 2 ** 23 + (s.high >> 23) * (2 ** 23 - Q)  # s - top q = s mod 2^23 + top (2^23 - q)
        return Vec(c.vpsubd(new, s.reg, multiple), u.at, 0, high), d
    most = max(v.size for v in vs)  # one bound for all, so that one lift serves
    vs = layer([Vec(v.reg, v.at, -most, most) for v in vs], 128, butterfly)
    assert all(v.high <= OUT for v in vs)
    return vs


def inverse(c, each, pointers):
    """Calls row, whose arguments are in place, and passes the result to each(x, y), two registers at a time.
    pointers is {register: step for 8 entries}; they are restored at the end."""
    t, regs = c.t, c.args(6)
    out = regs[2]
    c.fence()
    c.callq(f'fastpq_dsa_row_{t.name}', reads=regs, writes=changed(c, RAX, RDX, R10, R11))
    c.constants_here()
    pointers = {out: 32, **pointers}

    def body():
        for k in (0, 2):
            each(*(Vec(c.vmovdqa(new, Mem(out, t.bytes * i)), order(t, i), 0, OUT) for i in (k, k + 1)))
    c.repeat(64 // t.lanes, {p: step * t.lanes // 2 for p, step in pointers.items()}, body, 'entries')
    for p, step in pointers.items():
        c.subq(p, 32 * step)
    c.constants_here()  # what follows loads its constants after the loop
