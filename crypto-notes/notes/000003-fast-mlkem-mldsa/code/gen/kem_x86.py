"""Writes ML-KEM for x86-64 as kem_avx2.S, kem_avx512y.S (AVX-512 in 256-bit registers) and kem_avx512.S
(512-bit registers, with VBMI, VBMI2 and VNNI). c/machine.h has the contracts; c/kem_x86.h composes the
routines.

A Vec is a register of 16-bit words that knows which coefficient each word holds (where) and how large it can
be (bound). Constants and shuffles are computed from the first, and every sum is checked against the second.

Bit 0 of a coefficient's index is called p; bits 1 to 7 number the 128 pairs and are called b0 to b6. The NTT
has one layer for each of b6 to b0. A polynomial lies in its registers in one of three orders:

    natural     the order of FIPS 203; register r has the indices from r * words on
    turned      the same indices in each register, permuted (turned); the NTT starts and its inverse ends here
    byte_order  for small numbers: byte register t alternates the words of turned registers 2t and 2t + 1

A factor has two registers for each register of a polynomial (Routine.factor).

Reading order: the routines at the end of the file, from files() upward, then, in Routine, the arithmetic
(times, layer, forward, inverse, factor, rows), and last the conversions between bytes and words.
"""
import copy

from core import File, Function, Mem, View, new, newg, newk, reg_of
from x86 import EVEX, X86, unloaded

Q, R = 3329, 1 << 16
QINV = pow(Q, -1, R)
RECIPROCAL = 20159  # 2^26 / q, rounded
LOW = range(16)     # the registers of instructions that exist only in their AVX2 encoding
POLY, FACTOR = 576, 1024  # bytes of a kem_poly and a kem_factor
SIDE = 4095         # bound of left operands of products, except for NTT outputs multiplied by a stored key
HAT = 14800         # bound of NTT outputs (KEM_HAT_BOUND); forward checks it
# For vpshufb: the even words copied to the odd positions, the odd words to the even positions, and both.
UP = [0, 0, 0, 1, 0, 0, 4, 5, 0, 0, 8, 9, 0, 0, 12, 13]
DOWN = [2, 3, 0, 0, 6, 7, 0, 0, 10, 11, 0, 0, 14, 15, 0, 0]
SWAP = [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]
ODD_BYTES, EVEN_BYTES = 0xcccccccccccccccc, 0x3333333333333333  # masks on the bytes of odd and of even words
SPREAD = (0, 1, 1, 2)  # three bytes spread over two words, each of which then contains one of two fields


def centred(x):
    return (x + Q // 2) % Q - Q // 2


def reversed7(i):
    return int(f'{i:07b}'[::-1], 2)


def reduced(total):
    """The bound on (s - m q) / R for |s| <= total and |m| <= R / 2: the result of a Montgomery reduction."""
    return (total + Q * R // 2) // R


def packed(values, width):
    return b''.join((x % 256 ** width).to_bytes(width, 'little') for x in values)


def turned(r, words):
    """The indices in register r in the turned order. From the top, the bits of the position within the
    register are b2 b1 b3 b0 p (512 bits) or b1 b2 b0 p (256 bits)."""
    bits = [0, 1, 4, 2, 3] if words == 32 else [0, 1, 3, 2]
    return [r * words + sum((i >> k & 1) << b for k, b in enumerate(bits)) for i in range(words)]


def spread_halves(skip):
    """For vpshufb on 256 bits: twelve bytes in each half, from byte skip[half] on, spread over eight
    words."""
    return [3 * (i >> 2 & 3) + SPREAD[i & 3] + skip[i >> 4] for i in range(32)]


def spread_whole(skip):
    """The same for vpermb: 48 bytes from byte skip on, spread over 32 words."""
    return [(3 * (i >> 2) + SPREAD[i & 3] + skip) % 64 for i in range(64)]


class Vec:
    def __init__(self, reg, where, bound):
        self.reg, self.where = reg, where
        self.bound = bound if isinstance(bound, list) else [bound] * len(where)
        assert max(self.bound) < 1 << 15, max(self.bound)


class Table:
    """The constants of a file, in the order of first use."""

    def __init__(self, name):
        self.label, self.data, self.offsets = f'L{name}_table', b'', {}

    def place(self, data, align=None):
        if data not in self.offsets:
            self.data += bytes(-len(self.data) % (align or len(data)))
            self.offsets[data] = len(self.data)
            self.data += data
        return self.offsets[data]


class Output:
    """A byte string being written, held as its address, the offset no store may pass, and the offsets a store
    must not overwrite with excess bytes."""

    def __init__(self, at, end, taken=()):
        self.at, self.end, self.taken = at, end, set(taken)


def check_same_code(first, other, steps, h, constants, outer):
    """Iteration h of a loop must be iteration 0, up to the names of registers that are not in outer, the
    addresses of constants (base registers in constants) and the steps of other addresses."""
    names, back = {}, {}

    def same(a, b):
        if isinstance(a, Mem):
            if a.base in constants:
                return True
            moved = b.offset - a.offset == h * steps.get(a.base, 0)
            return moved and same(a.base, b.base) and same(a.index, b.index) and a.size == b.size
        if a is None or isinstance(a, (int, str)):
            return isinstance(a, str) or a == b  # strings are labels, which carry the name of the function
        if len({x.shape if isinstance(x, View) else None for x in (a, b)}) > 1:
            return False
        a, b = reg_of(a), reg_of(b)
        if a in outer or b in outer:
            return a is b
        return names.setdefault(b, a) is a and back.setdefault(a, b) is b
    for x, y in zip(first, other, strict=True):
        operands = zip(x.args + [x.options.get('mask')], y.args + [y.options.get('mask')], strict=True)
        assert (x.op, x.options.get('zero')) == (y.op, y.options.get('zero')), x.op
        assert all(same(a, b) for a, b in operands), x.op


class Routine:
    """A function with its target's width and its constants. r.vpand(...) emits the instruction under the
    target's mnemonic (vpandd with AVX-512)."""

    def __init__(self, target, name, doc, args, public=False, inner=False):
        self.target = target
        self.f = target.file.function(f'fastpq_kem_{name}_{target.name}', doc, public, local=inner)
        self.bytes, self.words, self.regs = target.bytes, target.bytes // 2, 512 // target.bytes
        self.wide = target.wide             # 512-bit registers
        self.avx2 = target.name == 'avx2'   # 16 registers and no masks
        self.evex = not self.avx2
        self.f.reach = 200
        self.f.eager = None if public else 4
        if inner or public:
            # inner routines preserve rdi, rcx and r8; the sampler uses only caller-saved registers
            self.f.machine = copy.deepcopy(self.f.machine)
            self.f.machine.pool['g'] = [0, 10, 11, 2, 6, 9] + ([] if inner else [1, 7, 8])
        self.args = self.f.args(args)
        self.loaded = {}     # constants in registers, by their bytes (masks: by their value)
        self.base = None     # the register that points into the table
        # within a loop: the constants used so far, whose addresses repeat sets afterwards
        self.pending = None

    def __getattr__(self, op):
        return getattr(self.f, EVEX.get(op, op) if self.evex else op)

    # Constants

    def vector(self, values, width):
        """The bytes of an entire vector; values repeat to fill it."""
        data = packed(values, width)
        return data * max(1, self.bytes // len(data))

    def address(self, data):
        # the base points 64 vectors into the table: short displacements reach both ways
        middle = 64 * self.bytes
        if self.base is None:
            self.base = self.leaq(newg, Mem(self.target.table.label, middle))
        if self.pending is None:
            return Mem(self.base, self.target.table.place(data) - middle, len(data))
        m = Mem(self.base, 0, len(data))
        self.pending.append((m, data))
        return m

    def mem(self, values, width=2):
        """A vector constant in memory."""
        return self.address(self.vector(values, width))

    def reg(self, values, width=2, among=None):
        """A vector constant in a register, kept until forget; a repeating 4-byte pattern is loaded by a
        broadcast."""
        data = self.vector(values, width)
        if data not in self.loaded:
            if data == data[:4] * (self.bytes // 4):
                self.loaded[data] = self.vpbroadcastd(new, self.address(data[:4]), among=among)
            else:
                self.loaded[data] = self.vmovdqa(new, self.address(data), among=among)
        return self.loaded[data]

    def const(self, values, width=2):
        """In memory with 16 vector registers, in a register with 32."""
        return self.mem(values, width) if self.avx2 else self.reg(values, width)

    def built(self, values):
        """reg(values, 1) is made from immediates, with no load. On Zen 3 and 4 a load can briefly return
        another word, even a secret one, and the verdicts of the sampler select addresses (README, Loads on
        Zen 3 and 4). avx512y does not run on these cores."""
        if self.target.name == 'avx512y':
            return self.reg(values, 1, LOW)
        data = self.vector(values, 1)
        self.address(data)  # sets the base; the entry in the table is not read
        self.loaded[data] = unloaded(self, data, newg)
        return self.loaded[data]

    def mask(self, bits):
        if bits not in self.loaded:
            self.loaded[bits] = self.kmovq(newk, self.address(bits.to_bytes(8, 'little')))
        return self.loaded[bits]

    def forget(self):
        """Frees the registers of all constants but q."""
        q = self.vector([Q], 2)
        self.loaded = {data: reg for data, reg in self.loaded.items() if data == q}

    # Loops and calls

    def repeat(self, times, steps, body):
        """A loop: body(0), body(1), ... must be the same code, except for addresses that advance by
        steps[base] and for constants. Constants that differ lie consecutively, one run for each iteration,
        under a moving pointer. Only body(0) is emitted; the others are written to scratch functions for their
        constants and bounds."""
        if times == 1:
            return body(0)
        self.reg([Q])  # q and the base of the table are set before the loop
        real, loaded = self.f, dict(self.loaded)
        count = self.movl(newg.l, times)
        moving = self.leaq(newg, Mem(self.target.table.label, 0))
        before = real.blocks[-1]
        set_moving = before.code[-1]
        outer = {r for b in real.blocks for i in b.sequence() for r in i.named()}.union(self.args)
        real.label('turn', 4)
        code, constants = [], []
        for h in range(times):
            f = real if h == 0 else Function(real.machine, '')
            self.f, self.loaded, self.pending = f, dict(loaded), []
            first = len(f.blocks) - 1
            body(h)
            code.append([i for b in f.blocks[first:] for group in b.code + b.end for i in group.all()])
            constants.append(self.pending)
        self.f, self.loaded, self.pending = real, loaded, None
        runs = [b''] * times
        for uses in zip(*constants, strict=True):
            m, data = uses[0][0], [d for _, d in uses]
            if len(set(data)) == 1:
                m.offset = self.address(data[0]).offset
            else:
                m.base, m.offset = moving, len(runs[0])
                runs = [run + d for run, d in zip(runs, data)]
        for ins in code[0]:
            real.machine.effects(ins)  # bases have changed; a masked result now counts as read, which is safe
        for h in range(1, times):
            check_same_code(code[0], code[h], steps, h, (self.base, moving), outer)
        if runs[0]:
            set_moving.args[1].offset = self.target.table.place(b''.join(runs), self.bytes)
            steps = {**steps, moving: len(runs[0])}
        else:
            before.code.remove(set_moving)
        for base, step in steps.items():
            self.addq(base, step)
        self.decl(count.l)
        self.branch('jne', 'turn')

    def loop_runs(self, times, steps, body):
        """body(registers) for runs of consecutive registers, in a loop; steps are for the full polynomial."""
        size = self.regs // times
        self.repeat(times, {base: step // times for base, step in steps.items()},
                    lambda h: body(list(range(size * h, size * (h + 1)))))

    def loop_halves(self, times, steps, body):
        """The same for a run from each half of the polynomial, as required by the layer for b6."""
        size, half = self.regs // times // 2, self.regs // 2
        self.repeat(times, {base: step // times // 2 for base, step in steps.items()},
                    lambda h: body([r + s for s in (0, half) for r in range(size * h, size * (h + 1))]))

    def call(self, name, reads, result):
        """A call of an inner routine, which returns a polynomial in the first vector registers."""
        clobbered = [self.f.named('v', n) for n in range(32)] + [self.f.named('k', n) for n in range(1, 8)]
        clobbered += [self.f.named('g', n) for n in (0, 2, 6, 9, 10, 11)]
        self.fence()
        self.callq(f'fastpq_kem_{name}_{self.target.name}', reads=reads, writes=clobbered)
        self.fence()
        self.loaded, self.base = {}, None
        return {r: Vec(self.f.named('v', r), x.where, x.bound) for r, x in result.items()}

    def pin(self, vecs):
        """Register r of the polynomial is vector register r."""
        for r, x in vecs.items():
            x.reg.number, x.reg.fixed = r, True
        return [x.reg for x in vecs.values()]

    # Polynomials in memory

    def natural(self, r):
        return list(range(r * self.words, (r + 1) * self.words))

    def turned(self, r):
        return turned(r, self.words)

    def load(self, at, r, order, bound):
        return Vec(self.vmovdqa(new, Mem(at, r * self.bytes)), order, bound)

    def store(self, at, vecs):
        for r, x in vecs.items():
            self.vmovdqa(Mem(at, r * self.bytes), x.reg if isinstance(x, Vec) else x)

    def hand_over(self, at, name, vecs):
        """Stores registers for another routine, noting their order and bounds under name."""
        handed = self.target.handed
        self.store(at, vecs)
        for r, x in vecs.items():
            old = handed.get((name, r), x)
            handed[name, r] = Vec(None, x.where, list(map(max, old.bound, x.bound)))

    def take_over(self, at, name, rs):
        """Loads what hand_over has stored."""
        handed = self.target.handed
        return {r: self.load(at, r, handed[name, r].where, handed[name, r].bound) for r in rs}

    def largest(self, name):
        return max(max(x.bound) for (n, _), x in self.target.handed.items() if n == name)

    def exchange(self, kind, x, y):
        """Swaps the index bit in which x and y differ with a bit of the position within the register. Result
        h takes, at 32-bit word i, the word source(i, h) of x and y laid end to end."""
        n = self.bytes // 4  # 32-bit words in a register
        if kind == 'unpack':
            # takes the upper position bit within 128-bit lanes, puts the new one lowest
            ops = [('vpunpckldq',), ('vpunpckhdq',)]
            source = lambda i, h: i & ~3 | 2 * h | i >> 1 & 1 | (i & 1) * n
        elif kind == 'alternate':  # takes the lower position bit within 128-bit lanes, puts the new one above
            ops = [('vshufps', 0x88), ('vshufps', 0xdd)]
            source = lambda i, h: i & ~3 | 2 * (i & 1) | h | (i >> 1 & 1) * n
        elif kind == 'halves':     # swaps with the top bit
            if self.wide:
                ops = [('vshufi64x2', 0x44), ('vshufi64x2', 0xee)]
            elif self.evex:
                ops = [('vshufi64x2', 0), ('vshufi64x2', 3)]
            else:
                ops = [('vperm2i128', 0x20), ('vperm2i128', 0x31)]
            source = lambda i, h: i % (n // 2) + h * n // 2 + (2 * i // n) * n
        elif kind == 'quarters':   # as alternate, on the four 128-bit lanes
            ops = [('vshufi64x2', 0x88), ('vshufi64x2', 0xdd)]
            source = lambda i, h: i & 3 | 4 * h | (i >> 2 & 1) * 8 | (i >> 3) * n
        else:                      # swaps with the second bit from the top, by an index register
            assert kind == 'inner'
            ops = None
            source = lambda i, h: i & ~4 | 4 * h | (i >> 2 & 1) * n
        where, bound, out = x.where + y.where, x.bound + y.bound, []
        for h in (0, 1):
            index = [source(i, h) for i in range(n)]
            if ops:
                op, *immediate = ops[h]
                reg = getattr(self, op)(new, x.reg, y.reg, *immediate)
            else:
                reg = self.vmovdqa(new, self.mem(index, 4))
                self.vpermi2d(reg, x.reg, y.reg)
            words = [2 * i + p for i in index for p in (0, 1)]
            out.append(Vec(reg, [where[w] for w in words], [bound[w] for w in words]))
        return out

    def exchange_all(self, kind, vecs):
        for r in sorted(vecs)[::2]:
            vecs[r], vecs[r + 1] = self.exchange(kind, vecs[r], vecs[r + 1])

    # Arithmetic

    def add(self, x, y):
        assert x.where == y.where
        return Vec(self.vpaddw(new, x.reg, y.reg), x.where, [a + b for a, b in zip(x.bound, y.bound)])

    def times(self, x, factors, often=False):
        """x times constants, by the signed form of Montgomery's reduction: for c = factor * R and m = x c / q
        modulo R, x c - m q is a multiple of R, and the difference of the high 16 bits is the quotient.
        often keeps the constants in registers."""
        c = [centred(z * R) for z in factors]
        place = self.reg if often else self.mem
        m = self.vpmullw(new, x.reg, place([z * QINV for z in c]))
        high = self.vpmulhw(new, x.reg, place(c))
        mq = self.vpmulhw(new, m, self.reg([Q]))
        return Vec(self.vpsubw(new, high, mq), x.where, [reduced(b * abs(z)) for b, z in zip(x.bound, c)])

    def layer(self, vecs, bit, factor, kind=None):
        """Butterflies (x + ty, x - ty) on indices that differ in bit, with t = factor(index). The exchange
        kind first brings that bit from the position to the number of the register."""
        if kind:
            self.exchange_all(kind, vecs)
        first = {x.where[0]: r for r, x in vecs.items()}
        lower = [r for r in sorted(vecs) if not vecs[r].where[0] >> bit & 1]
        pairs = [(r, first[vecs[r].where[0] | 1 << bit]) for r in lower]
        factors = [[factor(w) for w in vecs[r].where] for r, _ in pairs]
        for (r, s), t in zip(pairs, factors):
            x, y = vecs[r], vecs[s]
            assert y.where == [w | 1 << bit for w in x.where]
            uniform = len(set(t)) == 1
            if max(y.bound) <= 2:  # noise: the product is small without reduction
                assert uniform
                c = centred(t[0])
                y = Vec(self.vpmullw(new, y.reg, self.reg([c])), y.where, [b * abs(c) for b in y.bound])
            elif set(t) != {1}:
                y = self.times(y, t, often=factors.count(t) > 1 and (uniform or not self.avx2))
            bound = [a + b for a, b in zip(x.bound, y.bound)]
            vecs[r] = Vec(self.vpaddw(new, x.reg, y.reg), x.where, bound)
            vecs[s] = Vec(self.vpsubw(new, x.reg, y.reg), y.where, bound)
        self.forget()

    def forward(self, vecs, bits):
        """The layers of Algorithm 9 for these bits of the index (7 is b6), from the turned order. After the
        last layer the order is natural."""
        if self.wide:
            kinds = {4: 'unpack', 3: 'halves', 2: 'inner', 1: 'unpack'}
        else:
            kinds = {3: 'unpack', 2: 'halves', 1: 'unpack'}
        for bit in bits:
            root = lambda w: pow(17, reversed7((128 >> bit) + (w >> bit + 1)), Q)
            self.layer(vecs, bit, root, kinds.get(bit))
        if 1 in bits:
            self.exchange_all('unpack', vecs)
            assert all(x.where == self.natural(r) and max(x.bound) <= HAT for r, x in vecs.items())
        return vecs

    def inverse(self, vecs, bits):
        """The layers of the inverse NTT for these bits. The pairs of the NTT are values at 17^(2 BitRev7(k) +
        1). So the cyclic inverse for the root 17^2 returns 128 * 17^j times pair j, by butterflies whose sums
        grow by one product per layer. A final product (untwist) removes the factor, and no other reduction is
        needed. The output is in the turned order."""
        kinds = {1: 'alternate', 2: 'alternate'}
        if self.wide:
            kinds.update({3: 'quarters', 4: 'quarters', 5: 'alternate'})
        else:
            kinds.update({3: 'halves', 4: 'alternate'})
        for bit in bits:
            root = lambda w: pow(17, -(w % (1 << bit) >> 1) * (256 >> bit), Q)
            self.layer(vecs, bit, root, kinds.get(bit))
        return vecs

    def untwist(self, x, scale):
        """scale / (128 * 17^j) times the words of pair j."""
        return self.times(x, [scale * pow(128 * pow(17, w >> 1, Q), -1, Q) for w in x.where])

    def swap_words(self, x):
        if self.evex:
            return self.vprold(new, x, 16)
        return self.vpshufb(new, x, self.reg(SWAP, 1))

    def blend_words(self, even, odd):
        """The even words of one register and the odd words of the other."""
        if self.evex:
            return self.vpblendmw(new, even, odd, mask=self.mask(0xaaaaaaaa), unset=True)
        return self.vpblendw(new, even, odd, 0xaa)

    def factor(self, b, r, x, y):
        """Registers r (x) and r + 1 (y) of a factor. Each gives two: the pairs (x0, x1 gamma) and (x1, x0),
        so that vpmaddwd computes both outputs of Algorithm 12. The odd words of x and y are multiplied in one
        register."""
        assert max(x.bound + y.bound) <= HAT
        x_swapped = self.swap_words(x.reg)
        self.vmovdqa(Mem(b, (2 * r + 1) * self.bytes), x_swapped)
        self.vmovdqa(Mem(b, (2 * r + 3) * self.bytes), self.swap_words(y.reg))
        where = [w for pair in zip(x.where[1::2], y.where[1::2]) for w in pair]
        odd = Vec(self.blend_words(x_swapped, y.reg), where, HAT)  # (x1, y1)
        odd = self.times(odd, [pow(17, 2 * reversed7(w >> 1) + 1, Q) for w in where]).reg
        self.vmovdqa(Mem(b, (2 * r + 2) * self.bytes), self.blend_words(y.reg, odd))
        if self.evex:
            x_gamma = self.vpshufb(x.reg, odd, self.reg(UP, 1), mask=self.mask(ODD_BYTES))
        else:
            x_gamma = self.blend_words(x.reg, self.vpslld(new, odd, 16))
        self.vmovdqa(Mem(b, 2 * r * self.bytes), x_gamma)

    def rows(self, rs, a, b, k, stride, error=None):
        """The registers rs of the sum of k products a[i] * b[i], and of error, over R. The polynomials of a
        are stride bytes apart. The sums for even and odd words are kept in 32 bits and reduced once."""
        out, size, n = {}, 4 if self.avx2 else 8, self.bytes
        for part in (rs[i:i + size] for i in range(0, len(rs), size)):
            left = self.leaq(newg, Mem(a, part[0] * n))
            right = self.leaq(newg, Mem(b, 2 * part[0] * n))
            count = self.movq(newg, k)
            sums = {}
            if error:  # the sums start with the even and the odd words of error
                ahead = 0
                for r in part:
                    e = self.vmovdqa(new, Mem(error, r * n))
                    sums[r] = [self.vpmaddwd(new, e, self.const([1 - h, h])) for h in (0, 1)]
            else:      # or with the first product, and the loop reads one term ahead of its pointers
                ahead = 1
                assert stride == POLY
                for i, r in enumerate(part):
                    x = self.vmovdqa(new, Mem(left, i * n))
                    sums[r] = [self.vpmaddwd(new, x, Mem(right, (2 * i + h) * n)) for h in (0, 1)]
                self.decq(count)
            label = f'term{part[0] - rs[0]}'
            self.label(label, 4)
            for i, r in enumerate(part):
                x = self.vmovdqa(new, Mem(left, ahead * POLY + i * n))
                for h in (0, 1):
                    y = Mem(right, ahead * FACTOR + (2 * i + h) * n)
                    if self.wide:
                        self.vpdpwssd(sums[r][h], x, y)
                    else:
                        self.vpaddd(sums[r][h], sums[r][h], self.vpmaddwd(new, x, y))
            self.addq(left, stride)
            self.addq(right, FACTOR)
            self.decq(count)
            self.branch('jne', label)
            out.update({r: self.reduce(r, sums[r], error) for r in part})
        return out

    def reduce(self, r, sums, error):
        """Montgomery's reduction of the 32-bit sums for the even and the odd words of register r."""
        even, odd = sums
        if self.evex:  # the low 16 bits of both sums interleaved, and the high 16 bits
            low = self.vmovdqa(new, even)
            self.vpshufb(low, odd, self.reg(UP, 1), mask=self.mask(ODD_BYTES))
            high = self.vpshufb(odd, even, self.reg(DOWN, 1), mask=self.mask(EVEN_BYTES))
        else:
            low = self.vpblendw(new, even, self.vpslld(new, odd, 16), 0xaa)
            high = self.vpblendw(new, self.vpsrld(new, even, 16), odd, 0xaa)
        m = self.vpmullw(new, low, self.const([QINV]))
        mq = self.vpmulhw(new, m, self.reg([Q]))
        # One operand is within SIDE and the other within HAT.
        # A term is a0 b0 + a1 (b1 gamma) for even words and a0 b1 + a1 b0 for odd words.
        with_gamma = lambda b: reduced(b * (Q // 2))
        terms = [max(SIDE * (HAT + with_gamma(HAT)), HAT * (SIDE + with_gamma(SIDE))), 2 * SIDE * HAT]
        totals = [4 * term + (HAT if error else 0) for term in terms]  # k is at most 4
        assert max(totals) < 1 << 31
        bound = [reduced(total) for total in totals] * (self.words // 2)
        return Vec(self.vpsubw(new, high, mq), self.natural(r), bound)

    def canonical(self, x):
        """The residue in 0 to q - 1, for |x| < q: as unsigned numbers, the smaller of x and x + q."""
        assert max(x.bound) < Q
        return self.vpminuw(new, x.reg, self.vpaddw(new, x.reg, self.reg([Q])))

    # Small numbers travel as signed bytes, in byte registers.

    def byte_order(self, t):
        return [w for pair in zip(self.turned(2 * t), self.turned(2 * t + 1)) for w in pair]

    def widen(self, x, r, scale, bound):
        """Register r of scale times the bytes of byte register r // 2, which is x."""
        assert scale < 256  # an unsigned byte
        return Vec(self.vpmaddubsw(new, self.reg([scale << 8 * (r & 1)]), x), self.turned(r), bound)

    def window(self, at, start, size, total):
        """A load of size bytes that begins at start or, near the end of total bytes, earlier; and where it
        begins."""
        start = min(start, total - size)
        return Mem(at, start, size), start

    def two_halves(self, low, high, aligned=False):
        """A 256-bit register from two loads of 16 bytes."""
        x = self.vmovdqa(new.x, low) if aligned else self.vmovdqu(new.x, low)
        return self.vinserti128(new, x, high, 1)

    def fields(self, at, d, t, shift):
        """VBMI: byte register t of the fields of d bits at at, each shifted left; the other bits come from
        neighbouring fields. A quadword takes two runs of four fields, from four bytes each."""
        order = self.byte_order(t)
        m, start = self.window(at, 8 * d * t, 64, 32 * d)
        index, offset = [], []
        for j in range(0, 64, 8):
            first = [order[j] * d // 8, order[j + 1] * d // 8]  # the bytes at which the two runs begin
            index += [min(first[s] + i - start, 63) for s in (0, 1) for i in range(4)]
            offset += [(32 * (i & 1) + order[j + i] * d - 8 * first[i & 1] - shift) % 64 for i in range(8)]
        x = self.vpermb(new, self.reg(index, 1), m)
        return self.vpmultishiftqb(new, self.reg(offset, 1), x)

    def nibbles(self, at, each):
        """Without VBMI: the eight byte registers of the 256 nibbles at at. each(x, upper) makes a byte from
        the lower or upper nibble of each byte of x. The input bytes are permuted so that interleaving the two
        results by words gives byte registers 2u and 2u + 1."""
        out = []
        for u in range(4):
            orders = [self.byte_order(2 * u), self.byte_order(2 * u + 1)]
            want = [orders[i >> 3 & 1][(i & 16) + 4 * (i >> 1 & 3) + (i & 1)] // 2 for i in range(32)]
            index = [want[8 * (0, 2, 1, 3)[i >> 3] + (i & 7)] - 32 * u for i in range(32)]  # before vpermq
            assert all(s >> 4 == i >> 4 for i, s in enumerate(index))  # vpshufb stays within its half
            x = self.vmovdqu(new, Mem(at, 32 * u))
            x = self.vpshufb(new, x, self.const([s & 15 for s in index], 1))
            x = self.vpermq(new, x, 0xd8)
            low, high = each(x, False), each(x, True)
            out += [self.vpunpcklwd(new, low, high), self.vpunpckhwd(new, low, high)]
        return out

    def nibble(self, x, upper):
        if upper:
            x = self.vpsrlw(new, x, 4)
        return self.vpand(new, x, self.const([15], 1))

    def noise2(self, at, scale):
        """Algorithm 8 for eta = 2: byte registers of scale times the coefficients, by a table of the 16
        values in a register."""
        table = [scale * ((i & 3).bit_count() - (i >> 2).bit_count()) for i in range(16)]
        if self.wide:
            return [self.vpermb(new, self.fields(at, 4, t, 0), self.reg(table, 1)) for t in range(4)]
        return self.nibbles(at, lambda x, upper: self.vpshufb(new, self.reg(table, 1), self.nibble(x, upper)))

    def noise3(self, at):
        """The same for eta = 3. Without VBMI three bytes give four fields of six bits, each moved to the top
        of a byte, and a table for each nibble counts the bits."""
        if self.wide:
            table = [(i & 7).bit_count() - (i >> 3).bit_count() for i in range(64)]
            return [self.vpermb(new, self.fields(at, 6, t, 0), self.reg(table, 1)) for t in range(4)]
        lower = [(i >> 2).bit_count() for i in range(16)]             # bits 0 and 1 of the field
        upper = [(i & 1) - (i >> 1).bit_count() for i in range(16)]   # bit 2, and bits 3 to 5
        out = []
        for t in range(8):
            x = self.two_halves(Mem(at, 24 * t, 16), Mem(at, 24 * t + 8, 16))
            x = self.vpshufb(new, x, self.const(spread_halves((0, 4)), 1))  # fields at bits 0, 6 or 4, 10
            even = self.vpmullw(new, x, self.const([1 << 10, 1 << 6]))
            even = self.vpsrlw(new, even, 8)
            odd = self.vpmullw(new, x, self.const([1 << 4, 1]))
            odd = self.vpand(new, odd, self.const([0xff00]))
            x = self.vpor(new, even, odd)
            low = self.vpshufb(new, self.reg(lower, 1), self.nibble(x, False))
            high = self.nibble(x, True)
            high = self.vpshufb(new, self.reg(upper, 1), high)
            x = self.vpaddb(new, low, high)
            x = self.vpermd(new, self.reg([0, 2, 4, 6, 1, 3, 5, 7], 4), x)  # b1 becomes the top bit
            index = [4 * ((w - 32 * t) >> 3) + (w & 3) for w in self.byte_order(t)]
            out.append(self.vpshufb(new, x, self.const(index, 1)))
        return out

    def message(self, at, t, x):
        """Adds 8 times the bits of the message to byte register t."""
        order, size = self.byte_order(t), self.bytes // 8
        broadcast = self.vpbroadcastq if self.wide else self.vpbroadcastd
        bits = broadcast(new, Mem(at, t * size, size))
        bits = self.vpshufb(new, bits, self.const([w // 8 - t * size for w in order], 1))
        one = self.const([1 << w % 8 for w in order], 1)
        if self.evex:
            return self.vpaddb(x, x, self.reg([8], 1), mask=self.vptestmb(newk, bits, one))
        bits = self.vpand(new, bits, one)
        is_set = self.vpcmpeqb(new, bits, one)
        return self.vpaddb(new, x, self.vpand(new, is_set, self.const([8], 1)))

    # Bytes to words: Decompress of ByteDecode. A field of d bits is read as a signed number, which changes
    # the result by q.

    def decompress(self, x, order):
        """x has fields times 2^(15 - d); vpmulhrsw rounds as Decompress does."""
        return Vec(self.vpmulhrsw(new, x, self.reg([Q])), order, Q // 2 + 1)

    def expand(self, at, d, r, ahead=0):
        """Register r, in the turned order, for d = 5, 10 or 11. Each field is moved to the top of its word.
        The same code will also run on input ahead bytes further on, where its loads must stay within the
        input."""
        order, total = self.turned(r), 32 * d - ahead
        top = self.const([-1 << 16 - d])
        if self.wide:  # a quadword takes a run of four fields
            m, start = self.window(at, 4 * d * r, 64, total)
            first = [order[i >> 3 << 2] * d // 8 for i in range(64)]  # the byte at which the run begins
            index = [min(first[i] + (i & 7) - start, 63) for i in range(64)]
            offset = [(order[i >> 1] * d - 8 * first[i] + d - 16 + 8 * (i & 1)) % 64 for i in range(64)]
            offsets = self.reg(offset, 1)
            x = self.vpermb(new, self.reg(index, 1), m)
            x = self.vpmultishiftqb(new, offsets, x)
        elif d == 11:  # a field can span three bytes, so a 32-bit word takes two fields
            (low, s0), (high, s1) = (self.window(at, 22 * r + 11 * h, 16, total) for h in (0, 1))
            x = self.two_halves(low, high)
            index = [min(22 * (8 * r + (i >> 2)) // 8 + (i & 3) - (s0, s1)[i >> 4], 15) for i in range(32)]
            x = self.vpshufb(new, x, self.const(index, 1))
            x = self.vpsllvd(new, x, self.const([10 - 22 * i % 8 for i in range(8)], 4))  # 22 bits at the top
            low = self.vpsrld(new, x, 5)
            if self.evex:
                x = self.vpblendmw(new, low, x, mask=self.mask(0xaaaa), unset=True)
            else:
                x = self.vpblendw(new, low, x, 0xaa)
            x = self.vpermq(new, x, 0xd8)
        else:          # two bytes contain a field
            if d == 5:
                m, start = self.window(at, 10 * r, 16, total)
                x, starts = self.vbroadcasti128(new, m), [start, start]
            else:
                (low, s0), (high, s1) = (self.window(at, 20 * r + 5 * h, 16, total) for h in (0, 1))
                x, starts = self.two_halves(low, high), [s0, s1]
            index = [min(order[i >> 1] * d // 8 + (i & 1) - starts[i >> 4], 15) for i in range(32)]
            x = self.vpshufb(new, x, self.const(index, 1))
            x = self.vpmullw(new, x, self.const([1 << 16 - d - w * d % 8 for w in order]))
        x = self.vpand(new, x, top)
        return self.decompress(self.vpsraw(new, x, 1), order)

    def short_fields(self, at, d):
        """For d = 4 or, with VBMI, 5: byte registers of the fields, each at the top of its byte."""
        if self.wide:
            top = [-1 << 8 - d]
            return [self.vpand(new, self.fields(at, d, t, 8 - d), self.reg(top, 1)) for t in range(4)]

        def raised(x, upper):
            if not upper:
                x = self.vpsllw(new, x, 4)
            return self.vpand(new, x, self.const([0xf0], 1))
        return self.nibbles(at, raised)

    def twelve(self, at, start, low=0, high=384):
        """The 12-bit numbers in 3/4 of a register of bytes from start on. Loads stay between offsets low and
        high."""
        if self.wide:
            m, begins = self.window(at, start, 64, high)
            x = self.vpermb(new, self.reg(spread_whole(start - begins), 1), m)
            return self.twelve_of_spread(x)
        if low + 4 <= start <= high - 28:  # one load puts twelve bytes in each 128-bit half
            x, skip = self.vmovdqu(new, Mem(at, start - 4)), (4, 0)
        else:
            x, skip = self.two_halves(Mem(at, start, 16), Mem(at, start + 8, 16)), (0, 4)
        x = self.vpshufb(new, x, self.reg(spread_halves(skip), 1))
        x = self.vpmullw(new, x, self.reg([16, 1]))
        return self.vpsrlw(new, x, 4)

    def twelve_of_spread(self, x):
        x = self.vpsrlvw(new, x, self.reg([0, 4]))
        return self.vpand(new, x, self.reg([4095]))

    # Words to bytes

    def compress(self, y, d):
        """Compress_d(x) for y = 2^d x modulo q. With t the integer nearest to y / q, the integer nearest to
        2^d x / q is (2^d x - y) / q + t, which is t - y / q modulo 2^d. For d up to 8, q = 1 modulo 2^d."""
        most = max(y.bound)
        assert all(((v * RECIPROCAL >> 16) * 32 + (1 << 14)) >> 15 == (2 * v + Q) // (2 * Q)
                   for v in range(-most, most + 1))
        t = self.vpmulhw(new, y.reg, self.const([RECIPROCAL]))
        t = self.vpmulhrsw(new, t, self.const([32]))
        over_q = y.reg if d <= 8 else self.vpmullw(new, y.reg, self.const([QINV]))
        return self.vpand(new, self.vpsubw(new, t, over_q), self.const([(1 << d) - 1]))

    def narrow(self, x, y, x_holds, y_holds):
        """vpackuswb, and what it does to the lists that say what the words hold."""
        holds = [w for i in range(0, len(x_holds), 8) for w in x_holds[i:i + 8] + y_holds[i:i + 8]]
        return self.vpackuswb(new, x, y), holds

    def gathered(self, x, index):
        """The bytes index of x, within 128-bit halves without VBMI; None gives a zero byte."""
        if not self.wide:
            return self.vpshufb(new, x, self.const([0x80 if i is None else i & 15 for i in index], 1))
        if None not in index:
            return self.vpermb(new, self.reg(index, 1), x)
        present = sum(1 << k for k, i in enumerate(index) if i is not None)
        return self.vpermb(new, self.reg([i or 0 for i in index], 1), x, zero=True, mask=self.mask(present))

    def put(self, out, x, places, shared=()):
        """Stores the bytes of x; places gives the offset in out of each byte, or None. shared lists bytes
        that are ORed into the other byte with the same place. The register, or each half without VBMI,
        becomes one run of bytes. A store may be longer than its run if a later store overwrites the
        excess."""
        parts = [range(64)] if self.wide else [range(16), range(16, 32)]
        if not self.wide and None not in places and len({p >> 4 for p in places[:16]}) > 1:
            x = self.vpermq(new, x, 0xd8)
            places = places[:8] + places[16:24] + places[8:16] + places[24:]
        index, extra, runs = [], [], []
        for part in parts:
            source = {places[i]: i for i in part if places[i] is not None and i not in shared}
            joined = {places[i]: i for i in part if i in shared}
            start, size = min(source), len(source)
            assert sorted(source) == list(range(start, start + size)) and joined.keys() <= source.keys()
            index += [source.get(start + i, 0) for i in range(len(part))]
            extra += [joined.get(start + i) for i in range(len(part))]
            runs.append((start, size))
        y = self.gathered(x, index)
        if shared:
            y = self.vpor(new, y, self.gathered(x, extra))
        if runs == [(runs[0][0], 16), (runs[0][0] + 16, 16)]:
            out.taken |= set(range(runs[0][0], runs[0][0] + 32))
            self.vmovdqu(Mem(out.at, runs[0][0]), y)
            return
        for h, (start, size) in enumerate(runs):
            end = start + len(parts[h])
            fits = end <= out.end and not out.taken & set(range(start, end))
            out.taken |= set(range(start, start + size))
            if fits and h:
                self.vextracti128(Mem(out.at, start, 16), y, 1)
            elif fits:
                self.vmovdqu(Mem(out.at, start), y if self.wide else y.x)
            elif self.wide:  # two stores that overlap and end with the run
                self.vmovdqu(Mem(out.at, start), y.y)
                last = self.vpermb(new, self.reg([(i + size - 32) % 64 for i in range(64)], 1), y)
                self.vmovdqu(Mem(out.at, start + size - 32), last.y)
            else:
                half = self.vextracti128(new.x, y, 1) if h else y
                self.vmovq(Mem(out.at, start, 8), half.x)
                self.vmovq(Mem(out.at, start + size - 8, 8), self.vpsrldq(new.x, half.x, size - 8).x)

    def encode_long(self, out, x, order, d):
        """ByteEncode for d = 10, 11 or 12 of one register."""
        x = self.vpmaddwd(new, x, self.const([1, 1 << d]))  # two fields in each 32-bit word
        if d == 12:
            places = [order[i >> 2 << 1] * 3 // 2 + (i & 3) if i & 3 < 3 else None for i in range(self.bytes)]
            return self.put(out, x, places)
        first = order[::4]
        if not self.wide:
            x = self.vpermq(new, x, 0xd8)
            first = [first[i] for i in (0, 2, 1, 3)]
        # 44 bits: every other run begins at bit 4
        half_byte = [w >> 2 & 1 for w in first] if d == 11 else None
        self.encode_runs(out, x, [w * d // 8 for w in first], 2 * d, half_byte)

    def encode_runs(self, out, x, places, bits, half_byte=None):
        """32-bit words holding 20 or 22 bits. Each pair is joined at the bottom of its quadword, four bits up
        where half_byte says so, and stored at the byte offset places[pair]."""
        x = self.vpsllvd(new, x, self.const([32 - bits, 0], 4))
        if half_byte is None:
            x = self.vpsrlq(new, x, 32 - bits)
        else:
            x = self.vpsrlvq(new, x, self.const([32 - bits - 4 * up for up in half_byte], 8))
        size = (bits + 2) // 4
        shared = [8 * i for i, up in enumerate(half_byte or []) if up]
        each = [places[i >> 3] + (i & 7) if i & 7 < size else None for i in range(self.bytes)]
        self.put(out, x, each, shared)

    def encode_short(self, out, regs, d):
        """ByteEncode for d = 4 or 5: regs has a register and its order for each number."""
        pairs = []
        for r in sorted(regs)[::2]:
            (x, x_order), (y, y_order) = regs[r], regs[r + 1]
            x, order = self.narrow(x, y, x_order, y_order)
            # two fields a word
            pairs.append((self.vpmaddubsw(new, x, self.const([1, 1 << d], 1)), order[::2]))
        if d == 4:
            for (x, x_order), (y, y_order) in zip(pairs[::2], pairs[1::2]):
                x, order = self.narrow(x, y, x_order, y_order)
                self.put(out, x, [w // 2 for w in order])
            return
        for x, order in pairs:
            x = self.vpmaddwd(new, x, self.const([1, 1 << 10]))  # four fields in 32 bits
            order = order[::2]
            x = self.vpermd(new, self.reg([order.index(w) for w in sorted(order)], 4), x)
            self.encode_runs(out, x, [w * 5 // 8 for w in sorted(order)[::2]], 20)


# The routines. In 512 bits a polynomial stays in registers from input bytes to output bytes, and the layers
# of the NTT that several routines share are inner routines. In 256 bits it is stored between routines, which
# c/kem_x86.h calls in order; 16 registers allow eight at a time.

def store_factor(f, b, vecs):
    for r in sorted(vecs)[::2]:
        f.factor(b, r, vecs[r], vecs[r + 1])


def source(n):
    return f'noise with eta = {n}, from {64 * n} bytes' if n < 4 else f'Decompress_{n} of {32 * n} bytes'


def transforms_wide(t):
    """noise_nttE, noise_prepareE, expand_nttD and expand_prepareD: the input, the first layer, a call of
    forward and the output. forward is written for the largest bounds of its callers."""
    inputs = {r: Vec(None, turned(r, 32), Q // 2 + 1) for r in range(8)}
    callers = []
    for name, n in (('noise', 2), ('noise', 3), ('expand', 10), ('expand', 11)):
        for last, what, finish in (('ntt', f'NTT, with |x| <= {HAT},', Routine.store),
                                   ('prepare', 'factor', store_factor)):
            f = Routine(t, f'{name}_{last}{n}', f'(out, in): the {what} of {source(n)}.', 2)
            at = f.args[1]
            if name == 'noise':
                small = f.noise2(at, 1) if n == 2 else f.noise3(at)
                vecs = {r: f.widen(small[r >> 1], r, 1, n) for r in range(8)}
            else:
                vecs = {r: f.expand(at, n, r) for r in range(8)}
            vecs = f.forward(vecs, [7])
            for r, x in vecs.items():
                inputs[r].bound = list(map(max, inputs[r].bound, x.bound))
            callers.append((f, f.pin(vecs), finish))
    g = Routine(t, 'forward', 'The last six NTT layers on zmm0 to zmm7, from the turned order to that of '
                f'FIPS 203, with |x| <= {HAT}.\nPreserves rdi, rcx and r8.', 0, inner=True)
    vecs = {r: Vec(g.f.named('v', r), x.where, x.bound) for r, x in inputs.items()}
    result = g.forward(vecs, range(6, 0, -1))
    g.f.result = g.pin(result)
    for f, regs, finish in callers:
        finish(f, f.args[0], f.call('forward', regs, result))


def transforms(t):
    """The steps bytesE, widenE, unpackD and forward of c/kem_x86.h."""
    for eta, scale, name in ((2, 1, 'bytes2'), (3, 1, 'bytes3'), (2, 16, 'bytes16')):
        times = '16 times ' if scale == 16 else ''
        f = Routine(t, name, f'(out, in): {times}{source(eta)}, '
                    'as 256 signed bytes in the order of byte registers.', 2)
        out, at = f.args
        f.store(out, dict(enumerate(f.noise2(at, scale) if eta == 2 else f.noise3(at))))
    for name, n in (('widen', 2), ('widen', 3), ('unpack', 10), ('unpack', 11)):
        what = f'what bytes{n} wrote' if name == 'widen' else source(n)
        f = Routine(t, f'{name}{n}', f'(tmp, in): the first NTT layer of {what}, in the turned order.', 2)
        tmp, at = f.args

        def first_layer(rs):
            if name == 'widen':
                vecs = {r: f.widen(Mem(at, r // 2 * 32), r, 1, n) for r in rs}
            else:
                vecs = {r: f.expand(at, n, r, 2 * n * (15 - rs[-1])) for r in rs}
            f.hand_over(tmp, 'forward', f.forward(vecs, [7]))
        f.loop_halves(t.iterations, {tmp: 512, at: 256 if name == 'widen' else 32 * n}, first_layer)
    f = Routine(t, 'forward', '', 2)
    f.f.doc = (f'(out, tmp): the other six NTT layers, from |x| <= {f.largest("forward")} '
               f'to the order of FIPS 203, with |x| <= {HAT}.')
    out, tmp = f.args
    f.loop_runs(2 if f.avx2 else 1, {tmp: 512, out: 512},
                lambda rs: f.store(out, f.forward(f.take_over(tmp, 'forward', rs), range(6, 0, -1))))


def prepare(t):
    f = Routine(t, 'prepare', f'(b, a): the factor of a, for |a| <= {HAT}.', 2)
    b, a = f.args
    f.loop_runs(t.iterations, {b: 1024, a: 512},
                lambda rs: store_factor(f, b, {r: f.load(a, r, f.natural(r), HAT) for r in rs}))


def pack12(t):
    """A multiple of q makes the words nonnegative, and Barrett's quotient is then exact."""
    f = Routine(t, 'pack12', f'(out, a): ByteEncode12 of a modulo q, for |a| <= {HAT}.', 2)
    out, a = f.args
    lift = (HAT + Q - 1) // Q * Q
    assert all(x * RECIPROCAL >> 26 == x // Q for x in range(lift + HAT + 1)) and lift + HAT < 1 << 15

    def body(rs):
        output = Output(out, 3 * f.bytes // 4 * (rs[-1] + 1))
        for r in rs:
            x = f.vpaddw(new, f.reg([lift]), Mem(a, r * f.bytes))
            quotient = f.vpmulhw(new, x, f.reg([RECIPROCAL]))
            quotient = f.vpsraw(new, quotient, 10)
            x = f.vpsubw(new, x, f.vpmullw(new, quotient, f.reg([Q])))
            f.encode_long(output, x, f.natural(r), 12)
    f.loop_runs(t.iterations, {out: 384, a: 512}, body)


def unpack12(t):
    f = Routine(t, 'unpack12', '(a, in): the 12-bit numbers; returns nonzero if one is q or more.', 2)
    a, at = f.args
    most, size = f.v(), 3 * f.bytes // 4
    f.vpxor(most, most, most)

    def body(rs):
        for r in rs:
            x = f.twelve(at, size * r, size * rs[0], size * (rs[-1] + 1))
            f.vmovdqa(Mem(a, r * f.bytes), x)
            f.vpmaxuw(most, most, x)
    f.loop_runs(1 if f.wide else 2, {a: 512, at: 384}, body)
    value = f.returns()
    if f.evex:
        f.kmovd(value.l, f.vpcmpuw(newk, most, f.mem([Q - 1]), 6))  # 6: above
    else:
        f.vpmovmskb(value.l, f.vpcmpgtw(new, most, f.mem([Q - 1])))


def key_row(t):
    f = Routine(t, 'key_row', '(out, a, b, e, k): ByteEncode12 of a column of the matrix, whose entries '
                'are k polynomials apart, times k factors, plus e.', 5)
    out, a, b, e, k = f.args
    stride = f.imulq(newg, k, POLY)

    def body(rs):
        output = Output(out, 3 * f.bytes // 4 * (rs[-1] + 1))
        for x in f.rows(rs, a, b, k, stride, e).values():
            y = f.times(x, [R] * f.words, often=True)  # undoes the division by R
            f.encode_long(output, f.canonical(y), x.where, 12)
    f.loop_runs(4 if f.avx2 else f.regs // 8, {out: 384, a: 512, b: 1024, e: 512}, body)


UNTWISTED = ('After the seventh layer, pair j carries the factor 128 17^j / 2^16, '
             'which compress and recover remove.')


def row_inverse(t):
    """A row times k factors, and all layers of the inverse NTT, or six layers with 16 registers."""
    if t.wide:
        f = Routine(t, 'row_inverse', 'A row (rsi) times r9 factors (rdx) and its inverse NTT, '
                    f'into zmm0 to zmm7. Preserves rdi, rcx and r8.\n{UNTWISTED}', 6, inner=True)
        _, a, b, _, _, k = f.args
        t.row = f.inverse(f.rows(range(8), a, b, k, POLY), range(1, 8))
        f.f.result = f.pin(t.row)
        return
    layers, count = (range(1, 7), 'six') if t.name == 'avx2' else (range(1, 8), 'all')
    f = Routine(t, 'row_inverse', f'(tmp, a, b, k): a row times k factors and {count} layers '
                f'of its inverse NTT.\n{UNTWISTED}', 4)
    tmp, a, b, k = f.args
    f.loop_runs(2 if f.avx2 else 1, {tmp: 512, a: 512, b: 1024},
                lambda rs: f.hand_over(tmp, 'inverse', f.inverse(f.rows(rs, a, b, k, POLY), layers)))
    f.f.doc += f' Words are bounded by {f.largest("inverse")} in absolute value.'


def after_inverse(f, tmp, steps, finish):
    """finish(registers) on the output of row_inverse, after the seventh layer."""
    steps = {tmp: 512, **steps}
    if f.wide:
        finish(f.call('row_inverse', [f.args[i] for i in (1, 2, 5)], f.target.row))
    elif f.avx2:
        f.loop_halves(2, steps, lambda rs: finish(f.inverse(f.take_over(tmp, 'inverse', rs), [7])))
    else:
        f.loop_runs(f.target.iterations, steps, lambda rs: finish(f.take_over(tmp, 'inverse', rs)))


def encrypt(t, d):
    """encrypt_u (d = 10, 11) or encrypt_v. compress expects 2^d times the entry. 16 times the noise and 8
    times the message are bytes, which are widened by 2^(d - 4): Decompress_1(1) = (q + 1) / 2, and 2^d (q +
    1) / 2 = 2^(d - 1) modulo q."""
    with_message = d <= 5
    doc = f': ByteEncode of Compress_{d} of the inverse NTT of a row plus noise'
    doc += ' and the message.' if with_message else ' (m is not read).'
    if t.wide:
        f = Routine(t, f'compress{d}', '(out, a, b, noise, m, k)' + doc, 6)
        out, _, _, at, m, _ = f.args
        noise = None
    else:
        f = Routine(t, f'compress{d}', '(out, tmp, m)' + doc +
                    '\ntmp has what row_inverse wrote, and tmp + 1 what bytes16 wrote.', 3)
        out, at, m = f.args
        noise = f.leaq(newg, Mem(at, POLY))
    bound = (2 << d) + (1 << d - 1 if with_message else 0)

    def finish(vecs):
        if f.wide:
            small = dict(enumerate(f.noise2(at, 16)))
        else:
            small = {r >> 1: Mem(noise, r // 2 * 32) for r in vecs}
        if with_message:
            small = {s: f.message(m, s, x if f.wide else f.vmovdqa(new, x)) for s, x in small.items()}
        output = Output(out, 32 * d)
        if not f.wide:  # the bytes after a run of registers belong to another iteration of the loop
            ends = [2 * d * (r + 1) for r in vecs if r + 1 not in vecs]
            output.taken = {i for end in ends for i in range(end, end + 16)}
        fields = {}
        for r, x in vecs.items():
            x = f.untwist(x, R << d)
            y = f.add(x, f.widen(small[r >> 1], r, 1 << d - 4, bound))
            fields[r] = f.compress(y, d), y.where
            if not with_message:
                f.encode_long(output, *fields[r], d)
        if with_message:
            f.encode_short(output, fields, d)
    steps = {out: 32 * d, noise: 256}
    if with_message:
        steps[m] = 32
    after_inverse(f, at, steps, finish)


def decrypt(t, d):
    """decrypt, for d_v = d. Compress_1(x) is 1 if 833 <= |x| <= 2496, for |x| < q + 833."""
    doc = f': ByteEncode of Compress_1 of Decompress_{d}(v) minus the inverse NTT of a row.'
    if t.wide:
        f = Routine(t, f'recover{d}', '(m, a, b, v, unused, k)' + doc, 6)
        m, at, tmp = f.args[0], f.args[3], None
    else:
        scratch = ', and tmp + 1 is scratch' if d == 4 else ''
        f = Routine(t, f'recover{d}', f'(m, v, tmp){doc}\ntmp has what row_inverse wrote{scratch}.', 3)
        m, at, tmp = f.args
    if d == 4 and not f.wide:  # the fields are stored as bytes after the polynomial, and read from there
        stored = f.leaq(newg, Mem(tmp, POLY))
        f.store(stored, dict(enumerate(f.short_fields(at, 4))))
        f.forget()
        at = stored

    def finish(vecs):
        small = f.short_fields(at, d) if f.wide else {r >> 1: Mem(at, r // 2 * 32) for r in vecs}
        signs = {}
        for r in vecs:
            if d == 5 and not f.wide:
                v = f.expand(at, d, r, 10 * (15 - max(vecs)))
            else:
                v = f.decompress(f.widen(small[r >> 1], r, 128, 1 << 14).reg, f.turned(r))
            x = f.add(f.untwist(vecs[r], -R), v)
            assert max(x.bound) < Q + 833
            y = f.vpabsw(new, x.reg)
            if f.wide:  # |x| - 833 < 1664 as unsigned numbers, in the natural order
                index = f.reg([x.where.index(w) for w in f.natural(r)])
                y = f.vpermw(new, index, f.vpsubw(new, y, f.reg([833])))
                f.kmovd(Mem(m, 4 * r, 4), f.vpcmpuw(newk, y, f.reg([1664]), 1))  # 1: below
                continue
            low = f.vpsubw(new, y, f.const([833]))
            high = f.vpsubw(new, y, f.const([2497]))
            signs[r] = f.vpxor(new, low, high)  # the sign bit is the result
            if r & 1:  # two registers give 32 bits of the message
                w0, w1 = f.turned(0), f.turned(1)
                order = w0[:8] + w1[:8] + w0[8:] + w1[8:]
                index = f.reg([order.index(4 * i) // 4 for i in range(8)], 4)
                y = f.vpermd(new, index, f.vpacksswb(new, signs[r - 1], signs[r]), among=LOW)
                f.movl(Mem(m, 2 * r - 2, 4), f.vpmovmskb(newg.l, y).l)
    after_inverse(f, tmp, {m: 32, at: 256 if d == 4 else 160}, finish)


def select(t):
    """The differences of the ciphertexts are ORed together; the comparison with zero selects by a blend."""
    f = Routine(t, 'select', '(out, key, other, c, c2, size): key if the ciphertexts are equal, else other. '
                'size is above 64.', 6)
    out, key, other, c, c2, size = f.args
    parts = range(0, 64, f.bytes)
    differ = [f.vpxor(new, f.vmovdqu(new, Mem(c, i)), Mem(c2, i)) for i in parts]
    f.label('more', 4)  # from the end down; the last iteration may overlap the first 64 bytes
    for i, x in zip(parts, differ):
        y = f.vmovdqu(new, Mem(c, i - 64, index=size))
        if f.evex:
            f.vpternlogd(x, y, Mem(c2, i - 64, index=size), 0xf6)  # a | (b ^ c)
        else:
            f.vpor(x, x, f.vpxor(new, y, Mem(c2, i - 64, index=size)))
    f.subq(size, 64)
    f.cmpq(size, 64)
    f.branch('ja', 'more')
    if f.wide:
        x = f.vpor(new.y, differ[0].y, f.vextracti64x4(new.y, differ[0], 1).y)
    else:
        x = f.vpor(new, *differ)
    x = f.vpor(new.y, x.y, f.vpermq(new.y, x.y, 0x4e).y)  # every quadword becomes the OR of all
    x = f.vpor(new.y, x.y, f.vpshufd(new.y, x.y, 0x4e).y, among=LOW)
    avx2 = f.f  # the rest is in the AVX2 encoding on all targets
    zero = avx2.v(among=LOW)
    avx2.vpxor(zero.x, zero.x, zero.x)
    same = avx2.vpcmpeqq(new.y, x.y, zero.y, among=LOW)
    y = avx2.vmovdqu(new.y, Mem(other, 0, 32), among=LOW)
    y = avx2.vpblendvb(new.y, y.y, Mem(key, 0, 32), same.y, among=LOW)
    avx2.vmovdqu(Mem(out, 0, 32), y.y)


def sample(t):
    """Each step extracts a register of candidates, moves those below q together and stores the whole register
    at offset count. count is then cut to 256, so that the stores stay within the 32 spare words."""
    f = Routine(t, 'sample', '(a, in, blocks, count): Algorithm 7 on blocks of 168 bytes; '
                'returns the new count.', 4, public=True)
    a, at, blocks, start = f.args
    count = f.returns()
    full = f.movl(newg.l, 256)
    f.movq(count, start)

    def limit():
        with f.together():
            f.cmpq(count, full)
            f.cmovae(count, full)
    if f.wide:
        sample_wide(f, a, at, blocks, count, limit)
    else:
        sample_narrow(f, a, at, blocks, count, limit)


def sample_wide(f, a, at, blocks, count, limit):
    """32 candidates per step: seven steps use two blocks, three and a half use one."""
    def step(x, **half):
        below = f.vpcmpuw(newk, x, f.reg([Q]), 1, **half)  # 1: below
        f.vmovdqu(Mem(a, 0, 64, count, 2), f.vpcompressw(new, x, mask=below, zero=True))
        bits = f.kmovd(newg.l, below)
        f.addq(count, f.popcntl(newg.l, bits.l))
        limit()
    index = f.built(spread_whole(0))
    for constant in ([Q], [0, 4], [4095]):  # loaded before the branches
        f.reg(constant)
    f.subq(blocks, 2)
    f.branch('jb', 'one')
    f.label('two', 4)
    for i in range(7):
        step(f.twelve(at, 48 * i, 0, 400))
    f.addq(at, 336)
    f.subq(blocks, 2)
    f.branch('jae', 'two')
    f.label('one')
    f.testq(blocks, 1)
    f.branch('je', 'done')
    for i in range(3):
        step(f.twelve(at, 48 * i, 0, 400))
    x = f.vpermb(new, index, f.vmovdqu(new.y, Mem(at, 144, 32)))
    step(f.twelve_of_spread(x), mask=f.mask(0xffff))
    f.label('done')


def sample_narrow(f, a, at, blocks, count, limit):
    """16 candidates per step. In each half, the eight verdicts select a row of gather, a vpshufb index that
    moves the accepted words to the front."""
    def step(offset):
        x = f.twelve(at, offset, 0, 200)
        below = f.vpcmpgtw(new, q, x, among=LOW)
        below = f.vpshufb(new, below, verdicts, among=LOW)
        bits = f.vpmovmskb(newg.l, below)  # each half: 2 times its eight verdicts, as a row has 2 * 8 bytes
        low = f.movzwl(newg.l, bits.w)
        high = f.shrl(bits.l, 16)
        order = f.two_halves(Mem(gather, 0, 16, low, 8), Mem(gather, 0, 16, high, 8), aligned=True)
        x = f.vpshufb(new, x, order)
        f.vmovdqu(Mem(a, 0, 16, count, 2), x.x)
        f.addq(count, f.popcntl(low.l, low.l))
        f.vextracti128(Mem(a, 0, 16, count, 2), x, 1)
        f.addq(count, f.popcntl(high.l, high.l))
    rows = [[b for i in range(8) if m >> i & 1 for b in (2 * i, 2 * i + 1)] for m in range(256)]
    rows = [b for row in rows for b in row + [0x80] * (16 - len(row))]
    gather = f.leaq(newg, f.target.file.constant('gather', rows, 1))
    q = f.reg([Q], among=LOW)
    verdicts = f.built([0x80, 0, 2, 4, 6, 8, 10, 12, 14] + [0x80] * 7)
    for skip in ((4, 0), (0, 4)):  # the constants of twelve, set before the loop
        f.built(spread_halves(skip))
    f.reg([16, 1])
    f.label('block', 4)
    for i in range(7):
        step(24 * i)
        if i & 1 or i == 6:  # two steps stay within the spare words
            limit()
    f.addq(at, 168)
    f.decq(blocks)
    f.branch('jne', 'block')


class Target:
    def __init__(self, name, width, registers):
        self.name, self.bytes = name, {'y': 32, 'z': 64}[width]
        self.wide = width == 'z'
        self.iterations = {'avx2': 4, 'avx512y': 2, 'avx512': 1}[name]  # of most loops over a polynomial
        self.file = File(X86(width, registers), f'kem_{name}', f'ML-KEM for {name}.')
        self.table = Table(f'kem_{name}')
        self.handed = {}  # orders and bounds of polynomials that pass between routines in memory
        self.row = None   # the same for the result of the inner routine row_inverse


def files():
    for t in (Target('avx2', 'y', 16), Target('avx512y', 'y', 32), Target('avx512', 'z', 32)):
        sample(t)
        if t.wide:
            transforms_wide(t)
        else:
            transforms(t)
        prepare(t)
        pack12(t)
        unpack12(t)
        key_row(t)
        row_inverse(t)
        for d in (10, 11, 4, 5):
            encrypt(t, d)
        for d in (4, 5):
            decrypt(t, d)
        select(t)
        t.file.constant('table', t.table.data, 1)
        yield t.file
