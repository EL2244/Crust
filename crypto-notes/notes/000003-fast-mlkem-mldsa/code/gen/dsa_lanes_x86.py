"""ML-DSA on x86-64: the vocabulary of dsa_ring_x86.py and dsa_x86.py. This file writes no routine.

Target names an instruction set. Vec is a register tagged with the index of the coefficient in each element,
used to compute shuffles and constants, and in the NTTs with the range of the values, so overflows are
refused. Code is a function under construction, made of constants, loops, range tests and finally byte
permutations, out of which the loads and stores of bit fields are built.

A label names the contents of a byte, as an offset in a string or as a pair (coefficient, byte of the
element)."""
import copy
from core import Function, Mem, Reg, new, newg, newk
from x86 import EVEX, X86, unloaded

LESS, AT_MOST, GREATER = 1, 2, 6  # predicates of vpcmpd and its kin
ZERO = 128  # an index for which vpshufb writes zero


class Target:
    def __init__(self, name, width, evex, vbmi):
        self.name, self.evex, self.vbmi = name, evex, vbmi
        self.machine = X86(width, 32 if evex else 16)
        self.bytes = self.machine.bytes
        self.lanes = self.bytes // 4  # words of 32 bits
        self.group = 16 if evex else 8  # registers of a polynomial held at once; more save loads and stores
        self.spared = 24 if evex else 14  # a sparing function leaves the vector registers from this one on


class Vec:
    """A register, the index of the coefficient in each element (at), and bounds on the values if tracked."""

    def __init__(self, reg, at, low=None, high=None):
        self.reg, self.at, self.low, self.high = reg, list(at), low, high
        assert low is None or -2 ** 31 <= low <= high < (2 ** 31 if low < 0 else 2 ** 32)

    @property
    def size(self):
        return max(-self.low, self.high)


def labels(at, width):
    """The labels of the bytes of elements of width bytes with the indices at."""
    return [(i, b) for i in at for b in range(width)]


def neighbours(at):
    """The indices form pairs 2k, 2k + 1; returns the k."""
    assert all(i % 2 == 0 and j == i + 1 for i, j in zip(at[::2], at[1::2]))
    return [i // 2 for i in at[::2]]


class Code:
    """A core.py Function for one target. On AVX-512 targets, AVX2 mnemonics denote their EVEX forms."""

    def __init__(self, file, t, name, doc='', public=False, sparing=False, local=False):
        self.file, self.t = file, t
        self.f = file.function(f'fastpq_dsa_{name}_{t.name}', doc, public, local=local or sparing)
        if sparing:  # the caller keeps its constants in the other registers
            self.f.machine = copy.copy(t.machine)
            self.f.machine.pool = {'g': [11], 'v': list(range(t.spared)), 'k': [1]}
        self.immediates = False  # whether const builds vectors with from_immediates
        self.constants_here()

    def dry(self):
        """A copy whose instructions are thrown away."""
        other = copy.copy(self)
        other.f, other.held = Function(self.t.machine, 'dry'), {}
        other.home = other.f.blocks[0]
        return other

    def __getattr__(self, op):
        if op.startswith('__'):
            raise AttributeError(op)
        return getattr(self.f, EVEX.get(op, op) if self.t.evex else op)

    # Constants

    def constants_here(self):
        """Opens the block (home) that loads the constants held in registers, at the start or after a call."""
        self.f.fence()
        self.home, self.held = self.f.blocks[-1], {}
        self.f.fence()

    def hold(self, key, make):
        """The register that make() computes in the block home, once per key."""
        if key not in self.held:
            self.f.blocks.append(self.home)
            self.held[key] = make()
            self.f.blocks.pop()
        return self.held[key]

    def in_memory(self, values, width):
        """The address of values, of width bytes each. Equal constants of a file share a label."""
        data = tuple(v % 256 ** width for v in values)
        names = vars(self.file).setdefault('names', {})
        return self.file.constant(names.setdefault((data, width), f'c{len(names)}'), data, width)

    def const(self, values, width=4, hold=False):
        """A vector that repeats values (in a register on AVX-512 or with hold, else in memory)."""
        values = list(values) if hasattr(values, '__iter__') else [values]
        values *= self.t.bytes // width // len(values)
        assert len(values) * width == self.t.bytes
        if self.immediates:
            return self.from_immediates(values, width)
        m = self.in_memory(values, width)
        if hold or self.t.evex:
            return self.hold(m.base, lambda: self.vmovdqa(new, m))
        return m

    def from_immediates(self, values, width):
        """A vector built without a load, for samplers, whose decisions steer addresses: on Zen 3 and 4 a load
        can briefly return another word, a secret one too (README, Loads on Zen 3 and 4)."""
        data = b''.join((v % 256 ** width).to_bytes(width, 'little') for v in values)
        return self.hold(data, lambda: unloaded(self, data, self.held.setdefault('spare', self.g())))

    def mask(self, bits):
        m = self.in_memory([bits], 8).sized(8)
        return self.hold(('k', bits), lambda: self.kmovq(newk, m))

    def pointer(self, place):
        """An address from memory, through a vector register (README, Loads on Zen 3 and 4)."""
        return self.vmovq(newg, self.vmovq(new.x, place.sized(8)).x)

    def broadcast(self, r, place):
        """The low word of a general register in every lane; in a register on AVX-512, else stored at
        place."""
        if self.t.evex:
            return self.vpbroadcastd(new, r.l)
        self.vmovdqa(place, self.vpbroadcastd(new, self.vmovd(new.x, r.l).x))
        return place

    # Loops

    def repeat(self, n, pointers, body, name):
        """n >= 1 iterations of body; n is a number, or a register that is consumed. pointers: {register: step
        after an iteration}. The number 1 writes no loop and leaves the pointers."""
        assert isinstance(n, Reg) or n >= 1
        if n == 1:
            return body()
        left = n if isinstance(n, Reg) else self.movl(newg.l, n)
        self.label(name, 4)
        body()
        for p, step in pointers.items():
            self.addq(p, step)
        self.decl(left.l)
        self.branch('jne', name)

    # Range tests without branches: tests() starts a record, below adds to it, verdict returns it

    def tests(self):
        """With AVX2, a vector of failures. With AVX-512, two masks of passes, used alternately to shorten the
        chain."""
        if self.t.evex:
            return [self.kxnorw(k, k, k, unset=True) for k in (self.k(), self.k())]
        v = self.v()
        return self.vpxor(v, v, v)

    def below(self, tests, x, bound, unsigned=False):
        """Adds the test x < bound. bound: a number, a list that repeats, or a vector of bound - 1."""
        inclusive = isinstance(bound, (Mem, Reg))
        if not inclusive and not isinstance(bound, list):
            bound = [bound]
        if self.t.evex:
            tests.reverse()
            compare = self.vpcmpud if unsigned else self.vpcmpd
            if inclusive:
                compare(tests[0], x, bound, AT_MOST, mask=tests[0])
            else:
                compare(tests[0], x, self.const(bound), LESS, mask=tests[0])
            return
        if unsigned:  # AVX2 compares signed words only
            x = self.vpxor(new, x, self.const(2 ** 31))
            bound = [b - 2 ** 31 for b in bound]
        most = bound if inclusive else self.const([b - 1 for b in bound])
        self.vpor(tests, tests, self.vpcmpgtd(new, x, most))

    def verdict(self, tests):
        """Returns 1 if a test failed, else 0."""
        r = self.returns()
        if self.t.evex:
            self.kandw(tests[0], tests[0], tests[1])
            invert = self.knotb if self.t.lanes == 8 else self.knotw
            invert(tests[0], tests[0])
            self.kmovw(r.l, tests[0])
        else:
            self.vpmovmskb(r.l, tests)
        self.nonzero(r, self.negl, r.l)

    def nonzero(self, r, negate, view):
        """r = 1 if view, a part of r, is nonzero, else 0: the negation sets the carry."""
        with self.together():
            negate(view)
            self.sbbl(r.l, r.l)
        self.andl(r.l, 1)

    # Permutations of bytes

    def permute(self, source, have, want):
        """The bytes with the labels want (None: zero) from a register or memory operand whose bytes have the
        labels have, by the cheapest instruction that does it."""
        n = self.t.bytes
        want = list(want) + [None] * (n - len(want))
        pick = [None if w is None else have.index(w) for w in want]
        lane = [have[i & ~15:(i & ~15) + 16] for i in range(n)]  # the labels within reach of vpshufb

        def moves_units(size):
            """Whether aligned units of size bytes move intact."""
            return all(s is not None and s % size == i % size and s // size == pick[i - i % size] // size
                       for i, s in enumerate(pick))

        def loaded():
            return self.vmovdqu(new, source) if isinstance(source, Mem) else source

        if pick == list(range(n)):
            return loaded()
        if all(w is None or w in near for w, near in zip(want, lane)):
            x = loaded()
            control = [ZERO if w is None else near.index(w) for w, near in zip(want, lane)]
            return self.vpshufb(new, x, self.const(control, 1))
        if n == 32 and moves_units(8):
            return self.vpermq(new, source, sum(pick[8 * i] // 8 << 2 * i for i in range(4)))
        if moves_units(4):
            return self.vpermd(new, self.const([s // 4 for s in pick[::4]], hold=True), source)
        if self.t.vbmi:
            return self.permute_vbmi(source, pick)
        # Words move to the 16 bytes where they are wanted, then vpshufb finishes.
        words = [sorted({s // 4 for s in pick[i:i + 16] if s is not None}) for i in range(0, n, 16)]
        assert max(map(len, words)) <= 4
        order = [w for some in words for w in (some + [0] * 4)[:4]]
        moved = self.vpermd(new, self.const(order, hold=True), source)
        return self.permute(moved, [have[4 * w + b] for w in order for b in range(4)], want)

    def permute_vbmi(self, source, pick):
        """vpermb; a mask clears the bytes without a source, leaving their indices free. With immediates they
        continue the run before them, which gives the regular pattern that x86.unloaded can build."""
        free = [pick[i - 1] + 1 if s is None and self.immediates else 0 for i, s in enumerate(pick)]
        control = self.const([f if s is None else s for s, f in zip(pick, free)], 1, hold=True)
        if None not in pick:
            return self.vpermb(new, control, source)
        used = sum(1 << i for i, s in enumerate(pick) if s is not None)
        return self.vpermb(new, control, source, mask=self.mask(used), zero=True)

    def sort(self, v, width, part=64):
        """Sorts the elements of width bytes by their indices, within each part of part bytes."""
        n = part // width
        at = [i for first in range(0, len(v.at), n) for i in sorted(v.at[first:first + n])]
        return Vec(self.permute(v.reg, labels(v.at, width), labels(at, width)), at)

    # Bit fields from memory

    def gather(self, base, want, start, end):
        """The bytes at base + want[i] (None: zero), reading only offsets in [start, end). In a loop, end is
        what the last iteration may read."""
        n = self.t.bytes

        def offsets(part, size):
            """The first and the last offset at which a load of size bytes covers part."""
            used = [w for w in part if w is not None]
            first, last = max(start, max(used) + 1 - size), min(end - size, min(used))
            assert first <= last
            return first, last

        if n == 64 and end - start < n:
            at = offsets(want, 16)[1]
            x = self.vbroadcasti128(new, (base + at).sized(16))
            return self.permute(x, list(range(at, at + 16)) * 4, want)
        if n == 64:
            at = offsets(want, n)[1]
            return self.permute(base + at, list(range(at, at + n)), want)
        (a, b), (c, d) = offsets(want[:16], 16), offsets(want[16:], 16)
        if max(a, c - 16) <= min(b, d - 16):  # one load of 32 bytes
            low = max(a, c - 16)
            high = low + 16
            x = self.vmovdqu(new, base + low)
        elif max(a, c) <= min(b, d):  # the same 16 bytes for both halves
            low = high = max(a, c)
            x = self.vbroadcasti128(new, (base + low).sized(16))
        else:
            low, high = b, d
            x = self.vmovdqu(new.x, base + low)
            self.vinserti128(x, x, (base + high).sized(16), 1)
        return self.permute(x, list(range(low, low + 16)) + list(range(high, high + 16)), want)

    def fields(self, base, bits, at, start, end, width=4, to=new):
        """The fields of bits bits with the indices at, in elements of width bytes (4 or 2). The bytes of a
        field go to the top of its element; shifts left and right drop the bits above and below it."""
        first = [bits * i // 8 for i in at]
        last = [(bits * (i + 1) - 1) // 8 for i in at]
        assert all(b - a < width for a, b in zip(first, last))
        want = [k if k >= a else None for a, b in zip(first, last) for k in range(b + 1 - width, b + 1)]
        x = self.gather(base, want, start, end)
        above = [8 * (b + 1) - bits * (i + 1) for i, b in zip(at, last)]
        if width == 4:
            x = self.vpsllvd(new, x, self.const(above))
            return Vec(self.vpsrld(to, x, 32 - bits), at, 0, 2 ** bits - 1)
        x = self.vpmullw(new, x, self.const([2 ** s for s in above], 2))  # AVX2 has no vpsllvw
        return Vec(self.vpsrlw(to, x, 16 - bits), at)

    # Bit fields to memory: narrow and join bring fields together, close_gaps and store_bytes write them

    def narrow(self, op, a, b):
        """A vpack instruction packs, within each 16 bytes, the elements of a and then those of b."""
        n = len(a.at) * 16 // self.t.bytes
        at = [i for first in range(0, len(a.at), n) for v in (a, b) for i in v.at[first:first + n]]
        return Vec(getattr(self, op)(new, a.reg, b.reg), at)

    def join(self, op, v, factor):
        """vpmaddubsw or vpmaddwd computes an element plus factor times its neighbour, the next field."""
        width = {'vpmaddubsw': 1, 'vpmaddwd': 2}[op]
        assert factor < 256 ** width // 2  # the factor is signed
        return Vec(getattr(self, op)(new, v.reg, self.const([1, factor], width)), neighbours(v.at))

    def join_words(self, v, bits):
        """Joins the fields in two neighbouring words: the lower one moves to the top of its word."""
        x = self.vpsllvd(new, v.reg, self.const([32 - bits, 0]))
        return self.close_gaps(x, neighbours(v.at), 2 * bits, 32 - bits)

    def close_gaps(self, x, at, bits, shift):
        """The quadwords of x hold the fields with the indices at, shifted left by shift; bits is a multiple
        of 4. Returns a register and the labels of its bytes, their offsets in the packed string."""
        n = bits // 8
        if bits % 8 == 0:
            if shift % 8:
                x = self.vpsrlq(new, x, shift % 8)
            skip = shift // 8
            return x, [n * i + b - skip if 0 <= b - skip < n else None for i in at for b in range(8)]
        # An odd field begins at bit 4 of the byte in which the even one ends; the even one takes this byte.
        assert bits % 8 == 4 and neighbours(at)
        x = self.vpsrlvq(new, x, self.const([shift, shift - 4], 8))
        shared = self.vpshufb(new, x, self.const([8 if b == n else ZERO for b in range(16)], 1))
        x = self.vpor(new, x, shared)
        return x, [bits * i // 8 + b if i % 2 <= b <= n else None for i in at for b in range(8)]

    def store_bytes(self, base, x, have, end):
        """Stores each byte of x at base + its label; the labels are consecutive. Bytes after them, up to end,
        may be overwritten, so calls go in the order of addresses."""
        n = self.t.bytes
        used = sorted(label for label in have if label is not None)
        assert used == list(range(used[0], used[0] + len(used))) and used[-1] < end
        parts = 1 if self.t.vbmi or len(used) == n else n // 16  # without vpermb, one part for each 16 bytes
        each = len(used) // parts
        assert each * parts == len(used)
        want = []
        for p in range(parts):
            want += used[each * p:each * p + each] + [None] * (n // parts - each)
        x = self.permute(x, have, want)
        if parts == 1 and used[0] + n <= end:
            self.vmovdqu(base + used[0], x)
            return
        step = 16 if parts == 1 else each
        for lane, first in enumerate(range(0, len(used), step)):
            self.store_lane(base, x, lane, used[first], min(step, len(used) - first), end)

    def store_lane(self, base, x, lane, to, count, end):
        """Stores the first count of the 16 bytes in a lane of x, or all of them if they end before end."""
        if to + 16 <= end:
            if lane:
                self.vextracti128((base + to).sized(16), x, lane)
            else:
                self.vmovdqu(base + to, x.x)
            return
        if lane:
            x = self.vextracti128(new.x, x, lane)
        done = 0
        for size, extract in ((8, self.vpextrq), (4, self.vpextrd), (2, self.vpextrw), (1, self.vpextrb)):
            if count - done >= size:
                extract((base + (to + done)).sized(size), x.x, done // size)
                done += size
        assert done == count
