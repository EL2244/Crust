"""The Keccak pool for AArch64 is in asm/aarch64/keccak_{neon,sha3,v2,apple}.S, with run, chain and one of
c/machine.h as c/keccak_neon.h calls them. Two slots, the pair, lie side by side in vector registers, and the
others sit in general registers.

    neon   no SHA-3 instructions. Two rounds in general registers take about as long as one on vectors: slot 0
           and then slot 3 run beside the pair, slots 1 and 2.
    sha3   SHA-3 instructions on one vector unit of four, so they are mixed with others; slot 0 beside slots 1
           and 2. The orders were found on Neoverse V1.
    v2     the same with orders found on V2; either core is 7 to 8% slower with the other's.
    apple  SHA-3 instructions on all units: slots 0 and 1 are the pair, which also serves a lone state,
           beside slot 2.

In memory the slots in general registers come first, 26 words each, and then the pair, interleaved word by
word. Rounds in general registers use all but x18, including x29 and x30, which are saved. Hence the
arguments are kept on the stack, as is one lane, which is cleared at exit. rounds_a64.py writes the rounds;
this file has the code around them.
"""
import os
from a64 import A64
from core import HERE, LISTED, File, Mem
from keccak import RC
from rounds_a64 import GENERAL, NEXT, PARK, Loop, plain

STRIDE = 896
ONE = 'Adds x2 blocks of {} bytes at x1 to the 25 words at x0, permuting after each.'
# Offsets on the stack, after PARK and NEXT; LOCALS is the size of all. Neighbours are loaded and stored in
# pairs.
STATE, OUT, IN0, IN1, COUNT, STEP, OWN, HALF, THEN, OTHER, LOCALS = range(16, 104, 8)


class Machine(A64):
    """Functions with room for local words below the saved registers."""

    def frame(self, written, live):
        enter, leave = super().frame(written, live)
        size = int(enter[0].split('#')[1])
        return enter + [f'  sub sp, sp, #{LOCALS}', f'  .cfi_def_cfa 31, {size + LOCALS}'], \
            [f'  add sp, sp, #{LOCALS}', f'  .cfi_def_cfa 31, {size}'] + leave


class Inner(A64):
    """A function that works in the frame of its caller."""
    saved = set()

    def frame(self, written, live):
        return [], ['  ret']


def loop_of(tag, pair, per):
    """The rounds in the order of orders/keccak_TAG_PAIRPER.names (names / registers), or else in the plain
    order."""
    path = f'{HERE}/orders/keccak_{tag}_{pair}{per}.names'
    if LISTED or not os.path.exists(path):
        return Loop(plain(pair, per, sha3=tag != 'neon', deferred=tag != 'apple'), pair, per)
    names, _, registers = open(path).read().partition('/')
    return Loop(names.split(), pair, per, registers.strip())


class Routine:
    """The parts of a function around a loop of rounds. Outside the loop a has the lanes in general registers
    and v those in vector registers; x and t are the other registers. As lanes absorb input they move to
    a_first and v_first, where the loop expects them, leaving x[0] to x[2] and t[0] to t[2] as the only free
    registers."""

    def __init__(self, file, name, doc, pair, per):
        tag = file.machine.tag
        self.file, self.pair, self.per = file, pair, per
        self.f = file.function(f'fastpq_keccak_{name}_{tag}', doc)
        self.loop = loop = loop_of(tag, pair, per)
        self.a, self.v = (self.regs(kind, loop.result.values()) for kind in 'gv')
        self.a_first, self.v_first = (self.regs(kind, loop.lanes.values()) for kind in 'gv')
        self.x = [r for r in self.regs('g', loop.spare, GENERAL) if r not in self.a][:5]
        self.t = [r for r in self.regs('v', loop.spare, range(32)) if r not in self.v]
        self.sp = self.f.named('g', 31)

    def regs(self, kind, values, more=()):
        """The registers of the values of this kind, then those numbered in more, each once."""
        numbers = [v.reg for v in values if v.kind == kind] + list(more)
        return [self.f.named(kind, n) for n in dict.fromkeys(numbers)]

    def local(self, at):
        return Mem(self.sp, at)

    def begin(self, pointer):
        """Sets NEXT to a table in which each loop iteration has a row giving the pair's constant twice, the
        constants of the rounds in general registers, whether the pair has rounds left (for run4), and
        whether the loop continues. A loop entered at second skips a row and stops one iteration early for
        the exit code."""
        iterations = 24 // max(self.per, 1)  # until the state in general registers is permuted
        size, entered = self.loop.size // 8, int(bool(self.loop.after))
        table = [0] * size * entered
        for i in range(24 if self.pair else iterations):
            k = i % iterations
            row = [RC[i]] * 2 * self.pair + RC[k * self.per:(k + 1) * self.per]
            row += [int(i < 23)] * (size - len(row) - 1)
            table += row + [int(k + 1 + entered < iterations)]
        self.f.FASTP_ADR(pointer, self.file.constant(f'rounds{self.pair}{self.per}', table, 8))
        self.f.str(pointer, self.local(NEXT))

    def write(self, code):
        """Emits code of rounds_a64.py into the current block, in its order and with its registers."""
        f = self.f
        f.blocks[-1].ordered = True
        for op, out, operands, number in code:
            values = [out] + operands if out else operands
            r = [self.sp if v == 'sp' else f.named(v.kind, v.reg) for v in values]
            if op in ('ldr', 'str'):
                f.emit(op, r[0].q if r[0].kind == 'v' else r[0], Mem(r[1], number))
                continue
            if r[0].kind == 'v':
                r = [q.d2 if number or op in ('add', 'rax1') else q.b16 for q in r]
            elif number and op not in ('add', 'ror'):
                number = f'ror #{number}'
            if number:
                r.append(number)
            f.emit(op, *r)

    def rounds(self):
        f, loop = self.f, self.loop
        if loop.after:
            f.fence()
            self.write(loop.before)
            f.branch('b', 'second', after=0)
        f.label('first', 6)
        self.write(loop.first)
        if loop.second:
            f.label('second')
            self.write(loop.second)
        f.branch('cbnz', f.named('g', loop.more.reg), 'first', after=0)
        self.write(loop.after)
        f.fence()

    def move(self, op, regs, base, at, size=8):
        """Loads (ld) or stores (st) registers at consecutive addresses from base + at on."""
        for i in range(0, len(regs) - 1, 2):
            self.f.emit(op + 'p', regs[i], regs[i + 1], Mem(base, at + size * i))
        if len(regs) % 2:
            self.f.emit(op + 'r', regs[-1], Mem(base, at + size * (len(regs) - 1)))

    def move_pair(self, op, base, at):
        self.move(op, [r.q for r in self.v], base, at, 16)

    def rotate(self, back=False):
        """Gives the lanes in general registers their turns (rounds_a64.py), or takes them back."""
        for r, turn in zip(self.a, self.loop.turn):
            if turn:
                self.f.ror(r, r, 64 - turn if back else turn)

    def absorb(self, base, start, end):
        """XORs words start to end - 1 at base, which is x[2], into the state in general registers. With no
        base the lanes only move to a_first."""
        f = self.f
        for i in range(start, end, 2):
            words = self.x[:min(2, end - i)]
            if base:
                self.move('ld', words, base, 8 * i)
            for k, word in enumerate(words, i):
                turn = self.loop.turn[k]
                if base and turn:
                    f.eor(self.a_first[k], self.a[k], word, f'ror #{turn}')
                elif base:
                    f.eor(self.a_first[k], self.a[k], word)
                elif self.a_first[k] is not self.a[k]:
                    f.mov(self.a_first[k], self.a[k])

    def squeeze(self, base, spare):
        """Stores the first 21 lanes, through two spare registers; the lanes keep their turns."""
        for i in range(0, 21, 2):
            words = []
            for k, r in zip(range(i, min(i + 2, 21)), spare):
                turn = self.loop.turn[k]
                words.append(self.f.ror(r, self.a[k], 64 - turn) if turn else self.a[k])
            self.move('st', words, base, 8 * i)

    def absorb_pair(self, first, second, words):
        """first is XORed into the lower 64-bit halves and second, if any, into the upper."""
        f = self.f
        p, q, r = self.t[:3]
        for i in range(0, words, 2):
            if second and i + 1 < words:
                f.ldr(p.q, Mem(first, 8 * i))
                f.ldr(q.q, Mem(second, 8 * i))
                f.zip1(r.d2, p.d2, q.d2)
                f.zip2(q.d2, p.d2, q.d2)
                inputs = [r, q]
            else:
                inputs = [p, q][:words - i]
                self.move('ld', [u.d for u in inputs], first, 8 * i)  # clears the upper halves
                if second:
                    f.ldr(q.d, Mem(second, 8 * i))
                    f.zip1(p.d2, p.d2, q.d2)
            for k, u in enumerate(inputs, i):
                f.eor(self.v_first[k].b16, self.v[k].b16, u.b16)

    def squeeze_pair(self, low, high):
        """21 words of the lower halves to low and of the upper halves to high."""
        f, v = self.f, self.v
        self.move('st', [r.d for r in v[:21]], low, 0)
        for i in range(0, 21, 4):
            upper = []
            for j in range(i, min(i + 4, 21), 2):  # the upper halves of lanes j and j + 1
                upper.append(f.zip2(self.t[j // 2 % 6].d2, v[j].d2, v[j + 1].d2))
            self.move('st', [r.q if i < 20 else r.d for r in upper], high, 8 * i, 16)

    def enter(self, places):
        """Stores the arguments at the given stack offsets, two at a time; returns the first argument."""
        args = self.f.args(2 * len(places))
        for i, at in enumerate(places):
            self.f.stp(args[2 * i], args[2 * i + 1], self.local(at))
        return args[0]

    def load(self, base):
        """Loads a state into general registers and rotates its lanes; base may be one of those registers."""
        if base in self.a:
            base = self.f.mov(self.x[0], base)
        self.move('ld', self.a, base, 0)
        self.rotate()

    def end(self):
        self.f.str('xzr', Mem(self.sp, PARK, 8))


def one(file):
    """one136 and one168 in general registers. The address of the input is kept at OUT and the size of a block
    at STEP."""
    r = Routine(file, 'absorb', 'one136 and one168 continue here, with the size of a block in x3.', 0, 1)
    f, x = r.f, r.x
    state, source, count, size = x[0], x[2], x[3], x[4]
    r.load(r.enter([STATE, COUNT]))
    f.ldr(source, r.local(OUT))
    f.ldr(size, r.local(STEP))
    f.label('block')
    f.branch('tbz', size, 5, 'short', after=0)  # bit 5 is set in 168 and clear in 136
    r.absorb(source, 17, 21)
    f.label('short')
    f.add(size, source, size)
    f.str(size, r.local(OUT))
    r.begin(x[0])
    r.absorb(source, 0, 17)
    r.rounds()
    f.ldp(count, size, r.local(COUNT))
    f.ldp(state, source, r.local(STATE))
    f.sub(count, count, 1)
    f.str(count, r.local(COUNT))
    f.branch('cbnz', count, 'block', after=0)
    r.rotate(back=True)
    r.move('st', r.a, state, 0)
    r.end()
    tag = file.machine.tag
    for size in (136, 168):
        g = file.function(f'fastpq_keccak_one{size}_{tag}', ONE.format(size))
        g.machine = Inner(tag=tag)
        g.movz(g.named('g', 3), size)
        g.fence()
        g.b(f.name, reads=g.args(3) + [g.named('g', 3)])


def three(file, at, slot):
    """run3: the pair, at offset at in the pool, beside slot 0 or 2 in general registers."""
    r = Routine(file, 'run3', f'run3 of c/machine.h. Slot {slot} is the first 25 words at x0, '
                f'the other two are interleaved word by word in 50 words from x0 + {at} on.', 1, 1)
    f, x = r.f, r.x
    s = r.enter([STATE, IN0, COUNT])
    r.move_pair('ld', s, at)
    r.load(s)
    f.label('block')
    in0, in1 = x[2], x[3]
    f.ldp(in0, in1, r.local(IN0))
    r.begin(x[4])
    f.add(x[0], in0, 136)
    f.add(x[1], in1, 136)
    f.stp(x[0], x[1], r.local(IN0))
    if slot == 0:  # the pair comes first, as Loop.outside assumes: in1 is not free once lanes of a move
        r.absorb_pair(in1, None, 17)
        r.absorb(in0, 0, 17)
    else:
        r.absorb_pair(in0, in1, 17)
        r.absorb(None, 0, 17)
    r.rounds()
    state, out, count = x[0], x[1:4], x[4]  # out[j]: the output of slot j
    f.ldp(state, out[0], r.local(STATE))
    f.ldp(count, x[2], r.local(COUNT))  # x[2]: the step, then the next output address
    f.add(x[2], out[0], x[2])
    f.sub(count, count, 1)
    f.str(x[2], r.local(OUT))
    f.str(count, r.local(COUNT))
    f.add(out[1], out[0], STRIDE)
    f.add(out[2], out[0], 2 * STRIDE)
    low, high = (out[j] for j in range(3) if j != slot)
    r.squeeze_pair(low, high)
    f.branch('cbz', count, 'last', after=0)
    r.squeeze(out[slot], [low, high])
    f.branch('b', 'block', after=0)
    f.label('last')
    r.rotate(back=True)
    r.move('st', r.a[:21], out[slot], 0)
    r.move_pair('st', state, at)
    r.move('st', r.a, state, 0)
    r.end()


def four(file):
    """run4. Slot 0 runs all its blocks beside the pair, then slot 3; each of their blocks takes half a block
    of the pair. OWN is the output address of the slot in general registers, and HALF counts down its blocks.
    THEN and OTHER hold the same for slot 3; OTHER is zero once it has started. STATE points to the slot in
    general registers."""
    r = Routine(file, 'run4', 'run4 of c/machine.h. Slots 0 and 3 are 25 words at x0 and x0 + 208, '
                'slots 1 and 2 are interleaved word by word in 50 words from x0 + 416 on.', 1, 2)
    assert not r.loop.after  # half may jump to first, and next reads the flag of the row before NEXT
    f, x = r.f, r.x
    s = r.enter([STATE, IN0, COUNT])
    _, out, _, _, count, _ = f.args(6)
    f.stp(out, count, r.local(OWN))
    f.add(out, out, 3 * STRIDE)
    f.stp(out, count, r.local(THEN))
    r.move_pair('ld', s, 416)
    r.load(s)

    f.label('block')  # a block of the pair begins
    f.ldr(x[3], r.local(IN1))
    r.begin(x[4])
    r.absorb_pair(x[3], None, 17)
    f.add(x[3], x[3], 136)
    f.str(x[3], r.local(IN1))

    f.label('half')  # a block of slot 0 or 3 begins; slot 3 has no input
    f.ldr(x[2], r.local(OTHER))
    f.branch('cbz', x[2], 'first', after=0)
    f.ldr(x[2], r.local(IN0))
    r.absorb(x[2], 0, 17)
    f.add(x[2], x[2], 136)
    f.str(x[2], r.local(IN0))
    r.rounds()
    own, left = x[1], x[4]
    f.ldp(own, left, r.local(OWN))
    f.ldr(x[0], r.local(STEP))
    f.sub(left, left, 1)
    f.add(x[0], own, x[0])
    f.stp(x[0], left, r.local(OWN))
    f.branch('cbz', left, 'done', after=0)
    r.squeeze(own, x[2:4])

    f.label('next')
    f.ldr(x[4], r.local(NEXT))
    f.ldur(x[4], Mem(x[4], -16))  # whether the pair has rounds left
    f.branch('cbnz', x[4], 'half', after=0)
    f.note('The pair has finished a block.')
    f.ldr(x[1], r.local(OUT))
    f.ldr(x[0], r.local(STEP))
    f.add(x[2], x[1], STRIDE)
    f.add(x[3], x[1], 2 * STRIDE)
    f.add(x[1], x[1], x[0])
    f.str(x[1], r.local(OUT))
    r.squeeze_pair(x[2], x[3])
    f.ldr(x[4], r.local(HALF))  # zero only when slot 3 is done, which is at the pair's last block
    f.branch('cbnz', x[4], 'block', after=0)
    f.ldr(x[0], r.local(STATE))
    r.move_pair('st', x[0], 208)  # STATE points to slot 3
    f.branch('b', 'end', after=0)

    f.label('done')
    f.note('The slot in general registers has finished its blocks. '
           'After slot 0, which has input, comes slot 3.')
    r.rotate(back=True)
    r.move('st', r.a[:21], own, 0)
    f.ldr(x[0], r.local(STATE))
    f.ldp(own, left, r.local(THEN))
    r.move('st', r.a, x[0], 0)
    f.branch('cbz', left, 'next', after=0)
    f.add(x[0], x[0], 208)
    f.str(x[0], r.local(STATE))
    f.str('xzr', Mem(r.sp, OTHER, 8))
    f.stp(own, left, r.local(OWN))
    r.load(x[0])
    f.branch('b', 'next', after=0)
    f.label('end')
    r.end()


def permute(file):
    """The rounds on vectors, which the functions below share."""
    r = Routine(file, 'rounds', 'Permutes the pair in vector registers, in the frame of its caller. '
                'For the functions below, not for C. Changes x8 to x11.', 1, 0)
    r.f.machine = Inner(True, file.machine.tag)
    r.f.result, r.f.own_convention = r.v, True
    r.begin(r.f.named('g', 11))
    r.rounds()
    return r.f.name


def vectors(file, rounds, name, doc, kind, words=17):
    """Rounds on vectors only: one (a lone state in the lower halves), or chain1 or run2 on the pool's
    pair."""
    r = Routine(file, name, doc, 1, 0)
    f = r.f
    out = second = None
    if kind == 'run':
        s, out, first, second, count, step = f.args(6)
    elif kind == 'chain':
        s, out, first, count = f.args(4)
    else:
        s, first, count = f.args(3)
    if kind == 'one':
        lanes, at, size = [q.d for q in r.v], 0, 8
    else:
        lanes, at, size = [q.q for q in r.v], 208, 16
    r.move('ld', lanes, s, at, size)
    f.label('block')
    r.absorb_pair(first, second, words)
    f.add(first, first, 8 * words)
    if second:
        f.add(second, second, 8 * words)
    f.fence()
    f.bl(rounds, reads=r.v_first, writes=r.v + r.t + [f.named('g', n) for n in (8, 9, 10, 11, 30)])
    f.fence()
    f.sub(count, count, 1)
    if kind == 'run':
        r.squeeze_pair(out, f.add(f.named('g', 11), out, STRIDE))
        f.add(out, out, step)
    f.branch('cbnz', count, 'block', after=0)
    if kind == 'chain':
        r.move('st', [q.d for q in r.v[:8]], out, 0)
    r.move('st', lanes, s, at, size)


def files():
    for tag, width in (('neon', 4), ('sha3', 3), ('v2', 3)):
        file = File(Machine(tag != 'neon', tag), f'keccak_{tag}', 'The Keccak pool.')
        one(file)
        three(file, 208 * (width - 2), 0)
        if width == 4:
            four(file)
        yield file
    file = File(Machine(True, 'apple'), 'keccak_apple', 'The Keccak pool.')
    rounds = permute(file)
    for words in (17, 21):
        vectors(file, rounds, f'one{8 * words}', ONE.format(8 * words), 'one', words)
    vectors(file, rounds, 'chain1', 'chain1 of c/machine.h, on the pair from x0 + 208 on. '
            'Slot 1 is permuted too.', 'chain')
    vectors(file, rounds, 'run2', 'run2 of c/machine.h, on the pair from x0 + 208 on.', 'run')
    three(file, 208, 2)
    yield file
