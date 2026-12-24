"""Keccak-f[1600] (FIPS 202, Algorithm 7) on x86-64: asm/x86_64/keccak_{avx2,avx512y,avx512,zen}.S.

c/machine.h specifies the routines seed, run, chain and one, and c/keccak_x86.h calls them. Word i of slot j
of a pool of W slots is word i * W + j, so lane i of all slots is one vector. Each routine is a loop over
blocks that calls an inner permutation with the state in fixed registers. There are four forms of the
permutation, in this order below:

    permute512     AVX-512, four or eight states, one register for each lane
    permute256     AVX2, four states, rows 0 to 3 in memory
    permute64      one state in general registers, lanes in memory (avx2)
    permute_lines  AVX-512, one state in five registers (avx512)

writeup/keccak.md, Rounds on x86-64, gives the reasons for each form and its counts.
"""
import os
from core import File, Mem, new, newg, newk
from keccak import LANES, RC, RHO, SOURCE, pi
from x86 import X86

STRIDE = 896
# Leaves a technique out, to measure it: lines (permute_lines), amd (round_amd) or less (Vector.less).
WITHOUT = os.environ.get('WITHOUT')
XOR3, CHI = 0x96, 0xd2  # tables for vpternlogq: a ^ b ^ c, and a ^ (~b & c)
PARITY = [1, 2, 6, 8, 9]  # rcx, rdx, rsi, r8, r9: the column parities of permute64


def rol(v, n):
    return (v << n | v >> 64 - n) % 2 ** 64


def has_evex(f):
    return len(f.machine.pool['v']) > 16


def vector_regs(f, n):
    return [f.named('v', i) for i in range(n)]


def mask(f, file, bits):
    """Loads the opmask from memory, which avoids using the shuffle execution port."""
    return f.kmovb(newk, (file.constant('masks', range(256), 1) + bits).sized(1))


def place(step, x, y):
    """Position of lane (x, y) before a round with this number. Row y of a round's result takes the positions
    of the five lanes it is computed from, in an order such that after two rounds every lane is back at its
    own position."""
    return SOURCE[pi(x, y)[1], y] if step % 2 else (x, y)


def shuffle(file, n, size):
    """The vpshufb control that rotates each quadword left by n bits, a multiple of 8."""
    return file.constant(f'bytes{n // 8}', [i // 8 * 8 % 16 + (i - n // 8) % 8 for i in range(size)], 1)


def repeat(f, file, name, values, each, body):
    """A loop over a table of 64-bit words that takes each words an iteration; body gets the address of the
    iteration's words. Since the index counts up to zero, it is also the loop counter."""
    size = 8 * len(values)
    end = f.leaq(f.named('g', 0), file.constant(name, values, 8) + size)
    index = f.movq(f.named('g', 10), -size)
    f.label('round', 5)
    body(Mem(end, index=index))
    f.addq(index, 8 * each)
    f.branch('jne', 'round')


def write_pairs(f, low, high, out, slots):
    """Two consecutive lanes per slot, 16 bytes at out + slot * STRIDE. slots is 1, 4 or 8."""
    store, extract = (f.vmovdqu64, f.vextracti64x2) if has_evex(f) else (f.vmovdqu, f.vextracti128)
    if slots == 1:
        pair = f.vpunpcklqdq(new.x, low.x, high.x)
        store(out, pair.x)
        return
    for odd, unpack in enumerate((f.vpunpcklqdq, f.vpunpckhqdq)):
        pairs = unpack(new, low, high)  # 128-bit part k has the two words of slot 2k + odd
        store(out + odd * STRIDE, pairs.x)
        for part in range(1, slots // 2):
            extract((out + (2 * part + odd) * STRIDE).sized(16), pairs, part)


def write_fours(f, file, lanes, out):
    """Four consecutive lanes of each of eight slots."""
    for odd, unpack in enumerate((f.vpunpcklqdq, f.vpunpckhqdq)):
        low = unpack(new, lanes[0], lanes[1])
        high = unpack(new, lanes[2], lanes[3])
        for half in range(2):
            order = [4 * half + i for i in (0, 1, 8, 9, 2, 3, 10, 11)]
            fours = f.vmovdqa64(new, file.constant(f'join{half}', order, 8))
            f.vpermi2q(fours, low, high)  # four words of slot 4 half + odd, then four of the slot two above
            f.vmovdqu64(out + (4 * half + odd) * STRIDE, fours.y)
            f.vextracti64x4((out + (4 * half + 2 + odd) * STRIDE).sized(32), fours, 1)


def contract(kind, n, words):
    """The comment above a routine of kind run, chain or one."""
    if kind == 'one':
        return f'(s, in, count): count times adds {8 * words} bytes to the 25 words at s and permutes them.'
    if kind == 'chain':
        return '(s, out, in, count): count times adds 136 bytes to slot 0 and permutes it; ' \
               'then writes 64 bytes to out.'
    inputs, permuted = ('0', 'it') if n == 1 else ('0 and to slot 1', f'slots 0 to {n - 1}')
    return f'(s, out, in0, in1, count, step): count times adds 136 bytes to slot {inputs}, ' \
           f'permutes {permuted},\nwrites 168 bytes of slot j to out + {STRIDE} j and advances out by step.'


def signature(f, kind):
    """Returns s, out, the list of inputs, count and step of runN, chain1 and oneR (None where absent)."""
    if kind == 'run':
        s, out, in0, in1, count, step = f.args(6)
        return s, out, [in0, in1], count, step
    if kind == 'chain':
        s, out, source, count = f.args(4)
        return s, out, [source], count, None
    s, source, count = f.args(3)
    return s, None, [source], count, None


# AVX-512, states in parallel: one register per lane, seven registers free.

def rotate(f, file, to, r, n):
    """Rotation by n; multiples of 8 use vpshufb, which can run on a port that rotations do not use."""
    if n % 8:
        return f.vprolq(to, r, n)
    return f.vpshufb(to, r, shuffle(file, n, 64))


def rho_pi_chi(f, file, home, step, y):
    """Row y of the result, in the registers a of its five source lanes. b has the same registers in the order
    of the row, which leaves one lane in its register and sends four along a cycle. The first of these is
    rotated into a temporary register, which frees its old register for the next; the temporary is also one of
    the two copies that chi needs to work in place."""
    source = [SOURCE[x, y] for x in range(5)]
    a = [home[place(step, *lane)] for lane in source]
    b = [home[place(step + 1, x, y)] for x in range(5)]
    stays = next(x for x in range(5) if a[x] is b[x])
    if RHO[source[stays]]:
        rotate(f, file, b[stays], b[stays], RHO[source[stays]])
    first = (stays + 1) % 5
    aside = rotate(f, file, new, a[first], RHO[source[first]])
    x = first
    for _ in range(3):
        x = b.index(a[x])  # the lane that goes to the register just freed
        rotate(f, file, b[x], a[x], RHO[source[x]])
    assert a[x] is b[first]
    f.vmovdqa64(b[first], aside)
    row = b[first:] + b[:first]
    row += [aside, f.vmovdqa64(new, row[1])]
    for x in range(5):
        f.vpternlogq(row[x], row[x + 1], row[x + 2], CHI)


def round_intel(f, file, home, step, constants):
    """90 operations besides copies (60 of three operands, 29 rotations and iota)."""
    a = {lane: home[place(step, *lane)] for lane in LANES}
    parity = {}
    for x in (0, 2, 4, 1, 3):
        parity[x] = f.vmovdqa64(new, a[x, 0])
        f.vpternlogq(parity[x], a[x, 1], a[x, 2], XOR3)
    for x in (0, 2, 4, 1, 3):
        f.vpternlogq(parity[x], a[x, 3], a[x, 4], XOR3)
    for x in (1, 3, 0, 2, 4):
        right = f.vprolq(new, parity[(x + 1) % 5], 1)
        for y in sorted(range(5), key=lambda y: pi(x, y)[1]):  # in the order in which the rows need them
            f.vpternlogq(a[x, y], parity[(x - 1) % 5], right, XOR3)
    for y in range(5):
        rho_pi_chi(f, file, home, step, y)
        if y == 0:
            f.vpxorq(home[0, 0], home[0, 0], constants.sized(8, True))


def round_amd(f, file, home, step, constants):
    """Zen 4 and 5 issue three-operand instructions on recent results at half rate: 99 operations besides
    copies, 33 of them of three operands. Lane (0, 0) arrives without the previous round's constant c, which
    is added as a third operand where the lane counts: to D[1] = C[0] ^ rol(C[2], 1), rotated to D[4] = C[3] ^
    rol(C[0], 1), and to the lane."""
    a = {lane: home[place(step, *lane)] for lane in LANES}
    constant, rotated = constants.sized(8, True), (constants + 8).sized(8, True)
    parity, d = {}, {}
    for x in (1, 4, 2, 0, 3):
        parity[x] = f.vpxorq(new, a[x, 0], a[x, 1])
        f.vpxorq(parity[x], parity[x], a[x, 2])
    for x in (1, 4, 2, 0, 3):
        f.vpternlogq(parity[x], a[x, 3], a[x, 4], XOR3)
    for x in (0, 3, 1, 4, 2):
        d[x] = f.vprolq(new, parity[(x + 1) % 5], 1)
        if x in (1, 4):
            f.vpternlogq(d[x], parity[x - 1], constant if x == 1 else rotated, XOR3)
        else:
            f.vpxorq(d[x], d[x], parity[(x - 1) % 5])
    for y in range(5):
        for lane in (SOURCE[x, y] for x in range(5)):
            if lane == (0, 0):
                f.vpternlogq(a[lane], d[0], constant, XOR3)
            else:
                f.vpxorq(a[lane], a[lane], d[lane[0]])
        rho_pi_chi(f, file, home, step, y)


def permute512(file, name, n, amd):
    """Two rounds per iteration (see place), in the order written unless orders/ has one."""
    f = file.function(name, f'Permutes the {n} states in vector registers 0 to 24.', inner=True)
    f.machine = X86('y' if n == 4 else 'z', 32)
    f.reach = 0
    f.result = vector_regs(f, 25)
    home = dict(zip(LANES, f.result))
    if amd:
        one_round, table = round_amd, 'late'
        words = [w for c in [0] + RC[:23] for w in (c, rol(c, 1))]
    else:
        one_round, table, words = round_intel, 'rc', RC
    each = len(words) // 24

    def two_rounds(at):
        for step in range(2):
            one_round(f, file, home, step, at + 8 * each * step)
    repeat(f, file, table, words, 2 * each, two_rounds)
    if amd:
        f.vpxorq(home[0, 0], home[0, 0], file.constant('last', RC[23:], 8).sized(8, True))
    return f


def wide(file, name, kind, n, slots, permute, words=17):
    """runN, chain1 or oneR on n states of a pool with this many slots. A single state is the lowest element
    of each register of the four-state permutation; its input is also added to the second element, which is
    not stored."""
    several = n > 1
    doc = contract(kind, n, words)
    if several:
        doc += '\nBits 8 and 9 of count skip in0 and in1.'
    f = file.function(name, doc)
    f.machine = X86({1: 'x', 4: 'y', 8: 'z'}[n], 32)
    s, out, sources, count, step = signature(f, kind)
    if several:
        move, size = f.vmovdqa64, None
        slot_masks = [f.kmovw(newk, f.movl(newg.l, 1 << j).l) for j in range(2)]
    else:
        move, size, slot_masks = f.vmovq, 8, [None]
    lanes = [move(f.named('v', i), Mem(s, 8 * slots * i, size)) for i in range(25)]

    def write(words, slots):
        fours = words // 4 * 4 if slots == 8 else 0
        for i in range(0, fours, 4):
            write_fours(f, file, lanes[i:i + 4], Mem(out, 8 * i))
        for i in range(fours, words, 2):
            i = min(i, words - 2)  # an odd word goes with the one before it
            write_pairs(f, lanes[i], lanes[i + 1], Mem(out, 8 * i), slots)

    f.label('block')
    for j, (source, k) in enumerate(zip(sources, slot_masks)):
        if several:
            f.testl(count.l, 0x100 << j)
            f.branch('jne', f'no{j}')
        for i in range(words):
            f.vpxorq(lanes[i], lanes[i], Mem(source, 8 * i, 8, spread=True), mask=k)
        f.addq(source, 8 * words)
        if several:
            f.label(f'no{j}')
    f.call(permute, lanes)
    if kind == 'run':
        write(21, n)
        f.addq(out, step)
    if several:
        f.decb(count.b)
    else:
        f.decq(count)
    f.branch('jne', 'block')
    if kind == 'chain':
        write(8, 1)
    for i, r in enumerate(lanes):
        move(Mem(s, 8 * slots * i, size), r)


def seed(file, name, slots, words):
    """seedA_R and clear for all rates R load every lane of the pool, replace it in the chosen slots and
    store it."""
    f = file.function(name, f'(s, bits, seed, tail): restarts slots from {words} words of seed and tail[j]. '
                      'Byte 0 of bits selects slots; bytes 1, 2'
                      '\nand 3 select those whose blocks end after 72, 136 and 168 bytes.')
    s, bits, source, tail = f.args(4)
    top = file.constant('top', [1 << 63], 8).sized(8)
    if has_evex(f):
        move, xor = f.vmovdqa64, f.vpxorq
        chosen = f.kmovb(newk, bits.l)
        ends = []
        for _ in range(3):
            ending = f.kmovb(newk, f.shrl(bits.l, 8).l)
            ends.append(f.vpbroadcastq(new, top, mask=ending, zero=True))
    else:  # the bit of slot j in each byte is shifted to the top of element j
        move, xor = f.vmovdqa, f.vpxor
        bits = f.vpbroadcastq(new, f.vmovq(new.x, bits).x)
        chosen, *ends = [f.vpsllvq(new, bits, file.constant(f'up{b}', [63 - b - j for j in range(4)], 8))
                         for b in (0, 8, 16, 24)]
        ends = [f.vpand(e, e, f.vpbroadcastq(new, top)) for e in ends]
    ends = dict(zip((8, 16, 20), ends))  # last word of a block: the padding bit, in the slots of that rate
    zero = f.v()
    f.vpxor(zero.x, zero.x, zero.x)
    for i in range(25):
        if i < words:
            value = f.vpbroadcastq(new, Mem(source, 8 * i, 8))
        elif i == words:
            value = move(new, Mem(tail))
        else:
            value = zero
        if i in ends:
            value = ends[i] if value is zero else xor(ends[i], ends[i], value)
        lane = move(new, Mem(s, 8 * slots * i))
        if has_evex(f):
            f.vmovdqa64(lane, value, mask=chosen)
        else:
            f.vblendvpd(lane, lane, value, chosen)
        move(Mem(s, 8 * slots * i), lane)


# Four states with AVX2, and a single state in general registers. The lanes are kept in memory; the column
# parities, and for AVX2 also row 4, stay in registers. round_in_memory is written once, over the operations
# of Vector or Scalar.

class Vector:
    """Operations on four states. Rotating all lanes by the same amount commutes with a round, and a rotation
    by whole bytes is one shuffle in place of three operations. The offsets of rho are lowered by 28 in even
    and by 36 in odd rounds, 64 in all: of the offsets 20, 28, 36 and 44 one becomes zero and three become
    shuffles, while 0, 8 and 56 become ordinary rotations."""
    less = (28, 36) if WITHOUT != 'less' else (0, 0)
    size = 32

    def __init__(self, f, file):
        self.f, self.file = f, file

    def xor(self, to, a, b):
        return self.f.vpxor(to, a, b)

    def andn(self, to, a, b):
        return self.f.vpandn(to, a, b)

    def store(self, m, r):
        self.f.vmovdqa(m, r)

    def rotate(self, r, n):
        f = self.f
        if n == 0:
            return r
        if n % 8 == 0:
            return f.vpshufb(r, r, shuffle(self.file, n, 32))
        high = f.vpsrlq(new, r, 64 - n)
        if n > 1:
            f.vpsllq(r, r, n)
        else:
            f.vpaddq(r, r, r)
        return f.vpor(r, r, high)

    def theta(self, left, right):
        """left ^ rol(right, 1)"""
        f = self.f
        top = f.vpsrlq(new, right, 63)
        d = f.vpxor(new, top, left)
        doubled = f.vpaddq(new, right, right)
        return f.vpxor(d, d, doubled)


class Scalar:
    """The same operations on one state."""
    less, size = (0, 0), 8

    def __init__(self, f):
        self.f = f

    def xor(self, to, a, b):
        if to is not a:
            to = self.f.movq(newg if to is new else to, a)
        return self.f.xorq(to, b)

    def andn(self, to, a, b):
        return self.f.andnq(newg if to is new else to, a, b)

    def store(self, m, r):
        self.f.movq(m, r)

    def rotate(self, r, n):
        return self.f.rorxq(r, r, 64 - n) if n else r

    def theta(self, left, right):
        d = self.f.rorxq(newg, right, 63)
        return self.f.xorq(d, left)


def round_in_memory(m, s, step, parity, kept, constant):
    """One round on the lanes at s. parity holds the five column parities and kept the lanes of row 4 that
    stay in registers, both on entry and on exit: the parities for the next round are summed as rows 3 and 4
    are computed."""
    def at(step, x, y):
        return s + m.size * LANES.index(place(step, x, y))

    d = {x: m.theta(parity[x - 1], parity[(x + 1) % 5]) for x in (0, 3, 1, 4, 2)}
    for y in range(5):
        b = []
        for x in range(5):
            lane = SOURCE[x, y]
            column = d[lane[0]]
            if lane in kept:
                t = m.xor(new, kept[lane], column)
            else:  # each row uses each D once, so the last row may overwrite it
                t = m.xor(column if y == 4 else new, column, at(step, *lane))
            b.append(m.rotate(t, (RHO[lane] - m.less[step]) % 64))
        for x in range(5):
            to = kept.get((x, y), parity[x] if y == 3 else new)
            t = m.andn(to, b[(x + 1) % 5], b[(x + 2) % 5])
            m.xor(t, t, b[x])
            if (x, y) == (0, 0):
                m.xor(t, t, constant)
            if (x, y) not in kept:
                m.store(at(step + 1, x, y), t)
            if y == 3:
                for above in range(3):
                    m.xor(t, t, at(step + 1, x, above))
            if y == 4:
                m.xor(parity[x], parity[x], t)


def permute256(file, name):
    f = file.function(name, 'Permutes the four states at rdi - 128; '
                      'ymm0 to 4 hold the column parities and ymm5 to 9 row 4.', inner=True)
    s = Mem(f.args(1)[0], -128)
    f.result = vector_regs(f, 10)
    parity, kept, m = f.result[:5], dict(zip(LANES[20:], f.result[5:])), Vector(f, file)
    # After an even round the lanes are rotated right by less[0], that is left by less[1], and so is its
    # constant.
    constants = [rol(c, 0 if i % 2 else m.less[1]) for i, c in enumerate(RC) for _ in range(4)]

    def two_rounds(at):
        for step in range(2):
            round_in_memory(m, s, step, parity, kept, at + 32 * step)
    repeat(f, file, 'rc4', constants, 8, two_rounds)
    return f


def four256(file, name, permute):
    """run4. The base is moved up by 128 bytes, so that more offsets need only a byte."""
    f = file.function(name, contract('run', 4, 17) + '\nBit 8 of count skips both inputs.')
    s, out, sources, count, step = signature(f, 'run')
    regs = vector_regs(f, 10)
    parity = regs[:5]
    base = f.subq(s, -128)
    s = Mem(base, -128)
    lane = [s + 32 * i for i in range(20)] + regs[5:]
    for i in range(5):
        f.vmovdqa(lane[20 + i], s + 32 * (20 + i))
        f.vpxor(parity[i], lane[20 + i], lane[i])
    for i in range(5, 20):
        f.vpxor(parity[i % 5], parity[i % 5], lane[i])
    f.label('block')
    f.testl(count.l, 0x100)
    f.branch('jne', 'none')
    for i in range(17):
        t = f.vmovq(new.x, Mem(sources[0], 8 * i, 8))
        f.vmovhps(t.x, t.x, Mem(sources[1], 8 * i, 8))  # the words for slots 0 and 1; zero for slots 2 and 3
        f.vpxor(parity[i % 5], parity[i % 5], t)
        f.vpxor(t, t, lane[i])
        f.vmovdqa(lane[i], t)
    for source in sources:
        f.addq(source, 136)
    f.label('none')
    f.call(permute, regs + [base])
    for i in list(range(0, 20, 2)) + [19]:
        write_pairs(f, f.vmovdqa(new, lane[i]), lane[i + 1], Mem(out, 8 * i), 4)
    f.addq(out, step)
    f.decb(count.b)
    f.branch('jne', 'block')
    for i in range(20, 25):
        f.vmovdqa(s + 32 * i, lane[i])


def permute64(file, name):
    f = file.function(name, 'Permutes the state at rdi - 96; '
                      'rcx, rdx, rsi, r8 and r9 hold the column parities.', inner=True)
    s = Mem(f.args(1)[0], -96)
    f.result = [f.named('g', n) for n in PARITY]
    table = f.leaq(f.named('g', 0), file.constant('rc', RC, 8))
    f.label('round', 5)
    for step in range(2):
        round_in_memory(Scalar(f), s, step, f.result, {}, Mem(table, 8 * step))
    # No register is left for a counter: the loop ends at the low byte of the last constant.
    assert all(c % 256 != RC[23] % 256 for c in RC[1:23:2])
    f.addq(table, 16)
    f.cmpb(Mem(table, -8, 1), RC[23] % 256)
    f.branch('jne', 'round')
    return f


def one64(file, name, kind, permute, words=17):
    """run1, chain1 or oneR in general registers. Since the round uses all of them, the arguments wait in
    vector registers. A slot of the pool (words 32 bytes apart) is first copied to 25 consecutive words."""
    in_pool = kind != 'one'
    doc = contract(kind, 1, words)
    if in_pool:
        doc += '\nSlot 0 is processed in a copy at words 100 to 124 of s, which remains there.'
    f = file.function(name, doc)
    s, out, (source, *_), count, step = signature(f, kind)
    aside = {r: f.vmovq(new.x, r) for r in (out, source, count, step) if r}
    base = f.addq(s, 896) if in_pool else f.subq(s, -96)  # 96 above the words: offsets fit a byte
    s = Mem(base, -96)
    slot = [Mem(base, 32 * i - 896, 8) for i in range(25)]
    parity = [f.named('g', n) for n in PARITY]

    def fetch(r):
        return f.vmovq(newg, aside[r].x)

    def gather(i):
        """Words i through i + 3, loaded in pieces no larger than the stores that wrote them, so that these
        are forwarded."""
        word = [(s + 8 * (i + k)).sized(8) for k in range(4)]
        low = f.vmovq(new.x, word[0])
        high = f.vmovq(new.x, word[2])
        f.vmovhps(low.x, low.x, word[1])
        f.vmovhps(high.x, high.x, word[3])
        return f.vinserti128(low, low, high.x, 1)

    def write(n):
        p = fetch(out)
        for i in range(0, n, 4):
            i = min(i, n - 4)
            f.vmovdqu(Mem(p, 8 * i), gather(i))
        return p

    if in_pool:
        for i in list(range(0, 24, 2)) + [23]:
            t = f.vmovq(new.x, slot[i])
            f.vmovhps(t.x, t.x, slot[i + 1])
            f.vmovdqu(s + 8 * i, t.x)
    for i in range(25):
        if i < 5:
            f.xorl(parity[i].l, parity[i].l)
        f.xorq(parity[i % 5], s + 8 * i)
    f.label('block')
    p = fetch(source)
    for i in range(words):
        # p as an index: a load from a base and a constant is a plain load (README, Loads on Ice Lake)
        t = f.movq(newg, Mem(None, 8 * i, index=p, region='in'))
        f.xorq(parity[i % 5], t)
        f.xorq(s + 8 * i, t)
    f.addq(p, 8 * words)
    f.vmovq(aside[source].x, p)
    f.call(permute, parity + [base])
    if kind == 'run':
        p = write(21)
        f.addq(p, fetch(step))
        f.vmovq(aside[out].x, p)
    left = fetch(count)
    with f.together():  # vmovq leaves the flags of decq
        f.decq(left)
        f.vmovq(aside[count].x, left)
    f.branch('jne', 'block')
    if kind == 'chain':
        write(8)
    if in_pool:
        for i in range(25):
            t = f.vmovq(new.x, (s + 8 * i).sized(8))
            f.vmovq(slot[i], t.x)


# One state with AVX-512: five registers of five lanes.
#
# theta needs the lanes of a column at the same position in all registers, chi those of a row. Both can hold
# if each register has a line of the plane of (x, y) modulo 5 that is neither a row nor a column, and the
# lines are parallel: rotating the elements of each register by some positions switches between the two
# alignments, and pi maps parallel lines to parallel lines. Lines x = r + ay become lines with 1 / (2a + 3)
# for a, which runs through 2, 3, 4, 1 and then yields rows. So every third round regroups from a = 1 to a =
# 2, in three steps that each combine two registers; two of them replace rotations of elements.
#
# A layout is a list of five lines, one for each register; a line lists the lanes (x, y) at positions 0 to 4.

def aligned(layout, i):
    """The lines reordered so that coordinate i (0 for x, 1 for y) at each position is that of the first
    line."""
    order = [lane[i] for lane in layout[0]]
    return [sorted(line, key=lambda lane: order.index(lane[i])) for line in layout]


def regrouped(layout, step):
    """One step of three from a = 1 to a = 2: position p of register r comes from register r + STEPS[step][p].
    The three add up to 3p, which takes y = x - r to y = 3x - r where position p has x = p."""
    return [[layout[(r + STEPS[step][p]) % 5][p] for p in range(5)] for r in range(5)]


STEPS = (0, 1, 1, 0, 0), (0, 2, 0, 0, 2), (0, 0, 0, 4, 0)
assert all(sum(step[p] for step in STEPS) == 3 * p % 5 for p in range(5))


class Lines:
    """The state in zmm0 to zmm4. Between permutations and every third round the layout is resting: lane (x,
    y) is at position x, and the first step of regrouping is done."""

    def __init__(self, f, file):
        self.f, self.file = f, file
        self.resting = regrouped([[(x, (x - r) % 5) for x in range(5)] for r in range(5)], 0)
        self.regs = vector_regs(f, 5)
        self.rotations, self.masks = {}, {}  # constants that permute keeps in registers

    def constant(self, values):
        return self.file.constant('c' + '_'.join(map(str, values)), list(values) + [0] * (8 - len(values)), 8)

    def mask(self, positions):
        bits = sum(1 << p for p in positions)
        return self.masks.get(bits) or mask(self.f, self.file, bits)

    def pick(self, regs, layout, want, to=new):
        """A register with the lanes want, taken from one or two of regs: by a rotation of elements, a blend,
        or a permutation of two registers."""
        f = self.f
        sources = [r for r in range(5) if set(layout[r]) & set(want)]
        assert len(sources) <= 2
        at = {lane: 8 * i + p for i, r in enumerate(sources) for p, lane in enumerate(layout[r])}
        order = tuple(at[lane] for lane in want)  # as vpermi2q counts: from 8 on in the second register
        if order == (0, 1, 2, 3, 4):
            assert to is new
            return regs[sources[0]]
        if order in self.rotations:
            return f.vpermq(to, self.rotations[order], regs[sources[0]])
        if all(o % 8 == p for p, o in enumerate(order)):
            second = [p for p, o in enumerate(order) if o >= 8]
            if len(second) > 2:
                sources, second = sources[::-1], [p for p in range(5) if p not in second]
            return f.vpblendmq(to, regs[sources[0]], regs[sources[1]], mask=self.mask(second))
        t = f.vmovdqa64(to, self.constant(order))
        f.vpermi2q(t, regs[sources[0]], regs[sources[1]])
        return t

    def round(self, regs, layout, constant, step):
        """Round step of three, from registers aligned by columns to the same alignment."""
        f = self.f
        parity = f.vmovdqa64(new, regs[1])
        f.vpternlogq(parity, regs[2], regs[3], XOR3)
        f.vpternlogq(parity, regs[4], regs[0], XOR3)
        columns = [x for x, _ in layout[0]]
        orders = (tuple(columns.index((x + d) % 5) for x in columns) for d in (1, -1))
        right, left = (f.vpermq(new, self.rotations[o], parity) for o in orders)  # C[x + 1], C[x - 1] at x
        f.vprolq(right, right, 1)
        if step == 0:  # the second step of regrouping, while theta waits for the parities
            want = regrouped(layout, 1)
            regs, layout = [self.pick(regs, layout, line) for line in want], want
        for r, line in zip(regs, layout):
            f.vpternlogq(r, left, right, XOR3)
            f.vprolvq(r, r, self.constant([RHO[lane] for lane in line]))
        # pi renames the lanes. They are aligned by rows, in round 0 together with the third step of
        # regrouping, and the registers are numbered so that each has the right neighbours of the lanes of the
        # one before.
        want = regrouped(layout, 2) if step == 0 else layout
        layout, want = ([[pi(*lane) for lane in line] for line in lines] for lines in (layout, want))
        want = sorted(aligned(want, 1), key=lambda line: [x for x, y in line if y == 0])
        regs, layout = [self.pick(regs, layout, line) for line in want], want
        assert all(layout[(r + 1) % 5] == [((x + 1) % 5, y) for x, y in layout[r]] for r in range(5))
        b = regs + [f.vmovdqa64(new, r) for r in regs[:2]]
        for r in range(5):
            f.vpternlogq(b[r], b[r + 1], b[r + 2], CHI)
        if step < 2:
            want = aligned(layout, 0)
            regs = [self.pick(regs, layout, line) for line in want]
        else:
            want = self.resting
            assert not set(regs) & set(self.regs)
            regs = [self.pick(regs, layout, line, to) for line, to in zip(want, self.regs)]
        assert want[0][0] == (0, 0)
        f.vpxorq(regs[0], regs[0], constant, mask=self.mask([0]))
        return regs, want

    def permute(self):
        orders = [tuple((p + k) % 5 for p in range(5)) for k in range(1, 5)]
        self.rotations = {order: self.f.vmovdqa64(new, self.constant(order)) for order in orders}
        # For iota and the blends of STEPS. That of step 0, which always permutes, is dropped as idle.
        self.masks = {bits: mask(self.f, self.file, bits) for bits in (0x01, 0x06, 0x08, 0x12)}

        def three_rounds(at):
            regs, layout = self.regs, self.resting
            for step in range(3):
                regs, layout = self.round(regs, layout, (at + 8 * step).sized(8, True), step)
        repeat(self.f, self.file, 'rc', RC, 3, three_rounds)

    def collect(self, sources, want, to=new):
        """A register with the lanes want, from any number of (register, lanes), two at a time; zero where no
        source has the lane."""
        f, result = self.f, None
        sources = [(r, lanes) for r, lanes in sources if set(lanes) & set(want)]
        missing = set(want) - {lane for _, lanes in sources for lane in lanes}
        for n in range(0, len(sources), 2):
            two = sources[n:n + 2]
            regs = [r for r, _ in two]
            at = {lane: 8 * i + p for i, (_, lanes) in enumerate(two) for p, lane in enumerate(lanes)}
            first = result is None
            k = None
            if missing or not first:
                k = self.mask(p for p, lane in enumerate(want) if lane in at)
            t = f.vmovdqa64(to if first else new, self.constant([at.get(lane, 0) for lane in want]))
            if len(regs) == 1:
                result = f.vpermq(t if first else result, t, regs[0], mask=k, zero=first and bool(k))
            elif first:
                result = f.vpermi2q(t, *regs, mask=k, zero=bool(k))
            else:
                f.vpermi2q(t, *regs)
                f.vmovdqa64(result, t, mask=k)
        return result

    def words(self, base, n):
        """n words at base as sources for collect. The last load overlaps the one before, whose lanes it
        leaves out."""
        sources = []
        for first in range(0, n, 8):
            i = min(first, n - 8)
            lanes = [LANES[j] if j >= first else None for j in range(i, i + 8)]
            sources.append((self.f.vmovdqu64(new, Mem(base, 8 * i)), lanes))
        return sources

    def load(self, base):
        sources = self.words(base, 25)
        for r, line in zip(self.regs, self.resting):
            self.collect(sources, line, r)

    def absorb(self, base, n):
        sources = self.words(base, n)
        for r, line in zip(self.regs, self.resting):
            self.f.vpxorq(r, r, self.collect(sources, line))

    def write(self, base, n):
        sources = list(zip(self.regs, self.resting))
        for i in range(0, n, 8):
            i = min(i, n - 8)
            self.f.vmovdqu64(Mem(base, 8 * i), self.collect(sources, LANES[i:i + 8]))

    def in_pool(self):
        """Lane by lane, its register, its position there and its offset in slot 0 of a pool of eight."""
        return [(r, p, 64 * LANES.index(lane))
                for r, line in zip(self.regs, self.resting) for p, lane in enumerate(line)]

    def load_slot(self, s):
        for r, p, at in self.in_pool():
            if p == 0:
                self.f.vpbroadcastq(r, Mem(s, at, 8))
            else:
                self.f.vpbroadcastq(r, Mem(s, at, 8), mask=self.mask([p]))

    def store_slot(self, s):
        for r, p, at in self.in_pool():
            self.f.vmovdqu64(Mem(s, at - 8 * p), r, mask=self.mask([p]))


def permute_lines(file, name):
    f = file.function(name, 'Permutes the state in zmm0 to zmm4, five lanes per register '
                      '(class Lines of gen/keccak_x86.py).', inner=True)
    f.reach = 0
    state = Lines(f, file)
    f.result = state.regs
    state.permute()
    return f


def one512(file, name, kind, permute, words=17):
    """run1, chain1 or oneR on lines."""
    f = file.function(name, contract(kind, 1, words))
    s, out, (source, *_), count, step = signature(f, kind)
    state = Lines(f, file)
    if kind == 'one':
        state.load(s)
    else:
        state.load_slot(s)
    f.label('block')
    state.absorb(source, words)
    f.addq(source, 8 * words)
    f.call(permute, state.regs)
    if kind == 'run':
        state.write(out, 21)
        f.addq(out, step)
    f.decq(count)
    f.branch('jne', 'block')
    if kind == 'chain':
        state.write(out, 8)
    if kind == 'one':
        state.write(s, 25)
    else:
        state.store_slot(s)


ONE_STATE = ('run1', 'run', 17), ('chain1', 'chain', 17), ('one136', 'one', 17), ('one168', 'one', 21)


def avx2():
    file = File(X86('y', 16), 'keccak_avx2', 'Keccak with AVX2 and BMI.')
    for words in (4, 8):
        seed(file, f'fastpq_keccak_seed{words}_avx2', 4, words)
    four256(file, 'fastpq_keccak_run4_avx2', permute256(file, 'keccak_permute4_avx2'))
    permute = permute64(file, 'keccak_permute1_avx2')
    for routine, kind, words in ONE_STATE:
        one64(file, f'fastpq_keccak_{routine}_avx2', kind, permute, words)
    return file


def avx512(tag, slots, doc):
    """zen uses the seeding routines of avx512. One state goes through the four-state permutation, except on
    avx512."""
    file = File(X86('y' if slots == 4 else 'z', 32), f'keccak_{tag}', doc)
    if tag != 'zen':
        for words in (4, 8):
            seed(file, f'fastpq_keccak_seed{words}_{tag}', slots, words)
    for n in range(slots, 0, -4):
        permute = permute512(file, f'keccak_permute{n}_{tag}', n, tag == 'zen' and WITHOUT != 'amd')
        wide(file, f'fastpq_keccak_run{n}_{tag}', 'run', n, slots, permute)
    lines = tag == 'avx512' and WITHOUT != 'lines'
    if lines:
        permute = permute_lines(file, f'keccak_permute1_{tag}')
    for routine, kind, words in ONE_STATE:
        name = f'fastpq_keccak_{routine}_{tag}'
        if lines:
            one512(file, name, kind, permute, words)
        else:
            wide(file, name, kind, 1, 1 if kind == 'one' else slots, permute, words)
    return file


def files():
    return [avx2(), avx512('avx512y', 4, 'Keccak with AVX-512 in 256-bit registers.'),
            avx512('avx512', 8, "Keccak with AVX-512 for Intel's cores."),
            avx512('zen', 8, "Keccak with AVX-512 for AMD's cores.")]
