"""The routines of c/machine_dsa.h for ML-DSA on x86-64, for AVX2 and for AVX-512 in 256 and in 512 bits.
files() at the end lists what each target gets. Read dsa_lanes_x86.py and dsa_ring_x86.py first.

hat     see dsa_ring_x86.py
low     gamma2 less the low part, in dsa_ring_x86.order; r0 leaves gamma2 - beta - 1 less the new low part
window  made from s, -s, s, so that the sums are -c s. Byte i has entry i in its lower nibble and entry
        i + 128 in its upper nibble, both plus eta, which halves the loads
tail    of t0: t0, -t0, t0 in 16 bits, so that the sums are -c t0; for its c, 64 addresses. Of t1: its hat;
        for its c, the NTT of -2^13 c in the form poly, and an address

Code shared by several parameter sets is written once. An entry point passes the parameter in rax and jumps.
Inner functions receive their arguments in the registers that their comments name."""
import os
from core import File, Mem, new, newg, newk
from dsa_lanes_x86 import GREATER, LESS, ZERO, Code, Target, Vec, labels
from dsa_ring_x86 import (ENTRY, LONGEST, OUT, Q, R8, R9, R10, R11, RAX, RCX, RDI, RDX, RSI, changed,
                          high_words, inverse, order, row, transform, transform_end)

# FIPS 204, Table 1: gamma1 = 2^log, gamma is gamma2, and beta = tau eta
SETS = {44: dict(l=4, tau=39, eta=2, log=17, gamma=(Q - 1) // 88),
        65: dict(l=5, tau=49, eta=4, log=19, gamma=(Q - 1) // 32),
        87: dict(l=7, tau=60, eta=2, log=19, gamma=(Q - 1) // 32)}
VEX = dict(among=range(16))  # registers for instructions that have no EVEX form
OR_AND, CHOOSE_BY_B, CHOOSE_BY_C = 0xa8, 0xb8, 0xe4  # vpternlog a, b, c: (a | b) & c; b ? c : a; c ? a : b


def move(c, *pairs):
    """Moves values into the general registers with these numbers, in this order."""
    for k, (to, value) in enumerate(pairs):
        assert all(value is not c.named('g', earlier) for earlier, _ in pairs[:k])  # not yet overwritten
        c.fence()
        if isinstance(value, int):
            c.movl(c.named('g', to).l, value)
        else:
            c.movq(c.named('g', to), value)
    return [c.named('g', to) for to, _ in pairs]


def entry(file, t, name, common, value=None):
    """An entry point that jumps to a function shared by several parameter sets."""
    c = Code(file, t, name, f'Continues in {common}' + ('.' if value is None else f', with {value} in rax.'))
    reads = c.args(6)
    if value is not None:
        reads.append(c.movl(c.named('g', RAX).l, value))
    c.fence()
    c.jmp(f'fastpq_dsa_{common}_{t.name}', reads=reads)


def low_three(at):
    """Labels for words whose three low bytes lie at 3 i."""
    return [3 * i + b if b < 3 else None for i in at for b in range(4)]


# Samplers. They reveal which candidates they reject (machine_dsa.h).

def gathering(file):
    """Per byte of eight flags, the indices of the flags that are 1, padded with zeros."""
    rows = [[i for i in range(8) if m >> i & 1] for m in range(256)]
    return file.constant('gather', [i for r in rows for i in (r + [0] * 8)[:8]], 1)


def clamp(c, count, to):
    """to = min(count, 256)."""
    if to is count:
        most = c.movl(newg.l, 256)
        with c.together():
            c.cmpq(count, most)
            c.cmovaq(count, most)
    else:
        c.movl(to.l, 256)
        with c.together():
            c.cmpq(count, to)
            c.cmovbq(to, count)


def sample(file, t):
    """Algorithm 30. About one candidate in 2^10 is rejected, so a group is first tried as a whole."""
    c = Code(file, t, 'sample', '(a, in, blocks, count): RejNTTPoly. Four registers at a time while all '
             'candidates are accepted, else eight candidates at a time.', public=True)
    a, source, blocks, count = c.args(4)
    c.immediates = t.vbmi or not t.evex  # the targets that run on Zen 3 and 4
    n, group = t.lanes, 4 * t.lanes

    def const256(values, width):
        """A constant for 256 bits. One of words shares its register with the wider one of the group."""
        if c.immediates:
            return c.from_immediates(values * (n // 8 if width == 4 else 1), width).y
        return c.in_memory(values, width).sized(32)

    end = c.imulq(newg, blocks, 168)
    c.addq(end, source)
    table = None if t.evex else c.leaq(newg, gathering(file))
    steps, after = c.g(), c.g()
    c.label('group', 4)
    c.movl(steps.l, group // 8)  # a group that fails is redone in as many steps of eight
    c.cmpq(count, 256 - group)
    c.branch('ja', 'eight')
    c.leaq(after, Mem(source, 3 * group))
    c.cmpq(after, end)
    c.branch('ja', 'eight')
    tests = c.tests()
    for k in range(4):
        x = c.gather(Mem(source), low_three(range(n * k, n * k + n)), 0, 3 * group + 64)
        x = c.vpand(new, x, c.const(2 ** 23 - 1))
        c.below(tests, x, Q)
        c.vmovdqu(Mem(a, 4 * n * k, index=count, scale=4), x)
    if t.evex:
        c.kandw(tests[0], *tests)
        all_set = c.kortestb if n == 8 else c.kortestw  # the carry says that all bits are set
        all_set(tests[0], tests[0])
        c.branch('jnc', 'eight')
    else:
        c.vptest(tests, tests)
        c.branch('jne', 'eight')
    c.movq(source, after)
    c.addq(count, group)
    c.branch('jmp', 'group', after=0)

    c.label('eight')
    c.cmpq(count, 256)
    c.branch('jae', 'done')
    c.cmpq(source, end)
    c.branch('jae', 'done')
    x = c.vmovdqu(new.x, Mem(source))
    c.vinserti128(x.y, x.y, Mem(source, 12, 16), 1)
    c.vpshufb(x.y, x.y, const256([ZERO if b is None else b % 12 for b in low_three(range(8))], 1))
    c.vpand(x.y, x.y, const256([2 ** 23 - 1] * 8, 4))
    if t.evex:
        k = c.vpcmpd(newk, x.y, const256([Q] * 8, 4), LESS)
        c.vpcompressd(x.y, x.y, mask=k, zero=True)
        passed = c.kmovw(newg.l, k)
    else:
        passed = c.vmovmskps(newg.l, c.vpcmpgtd(new, c.const(Q), x))
        x = c.vpermd(new, c.vpmovzxbd(new, Mem(table, 0, 8, passed, 8)), x)
    c.vmovdqu(Mem(a, 0, 32, count, 4), x.y)
    c.addq(count, c.popcntq(newg, passed))
    c.addq(source, 24)
    c.decl(steps.l)
    c.branch('jne', 'eight')
    c.branch('jmp', 'group', after=0)
    c.label('done')
    clamp(c, count, c.returns())


def nibbles(c, source, shape, immediates=False):
    """Each nibble of source in its own byte, low nibble first; shape is x, y or z."""
    x = getattr(c.vpmovzxbw(getattr(new, shape), source), shape)
    if immediates:
        low = getattr(c.from_immediates([15] * c.t.bytes, 1), shape)
    else:
        low = c.in_memory([15] * 64, 1).sized({'x': 16, 'y': 32, 'z': 64}[shape])
    up = getattr(c.vpsllw(getattr(new, shape), x, 4), shape)  # the high nibble moves to the second byte
    if c.t.evex:
        return c.vpternlogd(x, up, low, OR_AND)
    c.vpor(x, x, up)
    return c.vpand(x, x, low)


def eta_sampler(file, t, eta):
    """Algorithm 31, with CoeffFromHalfByte as a table for vpshufb."""
    c = Code(file, t, f'eta{eta}', '(s, in, count): RejBoundedPoly on 136 bytes. Stores start at index '
             'count; returns the new count, clamped to 256.')
    s, source, count = c.args(3)
    values = [2 - b % 5 if eta == 2 else 4 - b for b in range(16)]
    bound = 15 if eta == 2 else 9
    if t.vbmi:
        for first in range(0, 136, 32):
            x = nibbles(c, Mem(source, first, 32), 'z', True)
            limit = c.from_immediates([bound] * 64, 1)
            if first == 128:  # 8 bytes are left
                k = c.vpcmpb(newk, x, limit, LESS, mask=c.mask(0xffff))
            else:
                k = c.vpcmpb(newk, x, limit, LESS)
            x = c.vpshufb(new, c.const(values, 1), x)
            c.vmovdqu(Mem(s, 0, 64, count), c.vpcompressb(new, x, mask=k, zero=True))
            c.addq(count, c.popcntq(newg, c.kmovq(newg, k)))
            clamp(c, count, count)  # so that the next store ends within 64 bytes after s
        c.movq(c.returns(), count)
        return
    table = c.leaq(newg, gathering(file))
    end = c.leaq(newg, Mem(source, 136))
    look = c.vmovdqa(new.x, c.in_memory(values, 1).sized(16))
    limit = c.from_immediates([bound] * 32, 1)
    c.label('next', 4)
    x = nibbles(c, Mem(source, 0, 8), 'x', True)
    passed = c.vpmovmskb(newg.l, c.vpcmpgtb(new.x, limit.x, x.x, **VEX).x)
    x = c.vpshufb(new.x, look.x, x.x)

    def append(x, flags):
        """Appends those of the low eight bytes of x whose flag is set."""
        picks = c.vmovq(new.x, Mem(table, 0, 8, flags, 8))
        c.vmovq(Mem(s, 0, 8, count), c.vpshufb(new.x, x.x, picks.x).x)
        c.addq(count, c.popcntq(newg, flags))
    append(x, c.movzbl(newg.l, passed.b))
    x = c.vpsrldq(new.x, x.x, 8)
    append(x, c.shrl(passed.l, 8))
    c.addq(source, 8)
    c.cmpq(count, 256)
    c.branch('jae', 'done')
    c.cmpq(source, end)
    c.branch('jb', 'next')
    c.label('done')
    clamp(c, count, c.returns())


def challenge(file, t):
    """Algorithm 29, on the positions of the terms in place of the array of coefficients."""
    c = Code(file, t, 'challenge', '(offsets, in, length, tau): SampleInBall.\nByte n of two registers is '
             'the position of term n, which is drawn at step i = 256 - tau + n. A term at the position that '
             'is\ndrawn moves to position i. A rejected byte counts as i, where no term is yet, and is '
             'overwritten. Terms not yet drawn hold 255.', public=True)
    offsets, source, length, tau = c.args(4)
    end = c.leaq(newg, Mem(source, 0, index=length))
    step = c.movl(newg.l, 256)
    at = c.leaq(newg, Mem(source, 8))  # the first 8 bytes are the signs
    c.subq(step, tau)

    def const256(values, width):
        return c.in_memory(values, width).sized(32)

    def step_in_bytes():
        return c.vpbroadcastb(new.y, step.l if t.evex else c.vmovd(new.x, step.l).x, **VEX)
    steps = [c.vpaddb(new.y, step_in_bytes().y, const256(range(n, n + 32), 1), **VEX) for n in (0, 32)]
    positions = [c.vmovdqa(new.y, const256([255] * 32, 1), **VEX) for _ in steps]
    result = c.returns()
    c.xorl(result.l, result.l)
    c.label('next', 4)
    c.cmpq(at, end)
    c.branch('jae', 'done')
    i = step_in_bytes()
    j = c.vpminub(new.y, i.y, c.vpbroadcastb(new.y, Mem(at, 0, 1), **VEX).y, **VEX)
    for position, its_step in zip(positions, steps):
        moved = c.vpcmpeqb(new.y, position.y, j.y, **VEX)
        drawn = c.vpcmpeqb(new.y, its_step.y, i.y, **VEX)
        for value, where in ((j, drawn), (i, moved)):
            if t.evex:
                c.vpternlogd(position.y, where.y, value.y, CHOOSE_BY_B)
            else:
                c.vpblendvb(position, position, value, where)
    byte = c.movzbl(newg.l, Mem(at, 0, 1))
    c.incq(at)
    with c.together():  # step += 1 if byte <= step
        c.cmpq(step, byte)
        c.sbbq(step, -1)
    c.cmpq(step, 256)
    c.branch('jne', 'next')
    for n in range(0, 64, 16):  # offset = 256 - position, plus 256 if the sign bit is set
        half = positions[n // 32]
        if n % 32:
            half = c.vextracti128(new.x, half.y, 1)
        x = c.vpmovzxbw(new.y, half.x, **VEX)
        bit = const256([1 << b for b in range(16)], 2)
        signs = c.vpbroadcastw(new.y, Mem(source, n // 8, 2), **VEX)
        signs = c.vpand(new.y, signs.y, bit, **VEX)
        negative = c.vpcmpeqw(new.y, signs.y, bit, **VEX)
        x = c.vpaddw(new.y, x.y, c.vpsllw(new.y, negative.y, 8).y)  # position - 256 if negative
        base = c.vmovdqa(new.y, const256([256] * 16, 2))
        c.vmovdqu(Mem(offsets, 2 * n), c.vpsubw(new.y, base.y, x.y).y)
    c.movl(result.l, 1)
    c.label('done')


# Small polynomials

def pack_eta(file, t, eta):
    c = Code(file, t, f'pack_eta{eta}', f'(out, s): BitPack(s, {eta}, {eta}).')
    out, s = c.args(2)
    n = t.bytes
    for first in range(0, 256, 2 * n):
        vs = [Vec(c.vpsubb(new, c.const(eta, 1, True), Mem(s, i)), range(i, i + n))
              for i in (first, first + n)]
        if eta == 4:  # two fields of 4 bits to a byte
            v = c.narrow('vpackuswb', *(c.join('vpmaddubsw', v, 16) for v in vs))
            c.store_bytes(Mem(out), v.reg, v.at, 128)
        else:  # fields of 3 bits join to 6, 12 and 24
            v = c.narrow('vpackusdw', *(c.join('vpmaddwd', c.join('vpmaddubsw', v, 8), 64) for v in vs))
            v = c.join('vpmaddwd', v, 4096)
            c.store_bytes(Mem(out), v.reg, low_three(v.at), 96)


def windows(file, t, eta):
    c = Code(file, t, f'windows{eta}', f'(out, packed): the window, 640 bytes, from BitPack(s, {eta}, '
             f'{eta}); returns 1 if a field is above {2 * eta}.')
    out, packed = c.args(2)
    n, size = t.bytes, 96 if eta == 2 else 128
    largest = c.v()
    c.vpxor(largest, largest, largest)

    def unpacked(first):
        """n fields from entry first on, one byte each."""
        if eta == 4:
            return nibbles(c, Mem(packed, first // 2, n // 2), t.machine.width)
        end = 48 + 3 * n // 8  # the end of the string, seen from the last iteration
        if first == 0:  # in 512 bits both loads then start at offset 0
            end = min(end, 64)
        vs = [c.fields(Mem(packed), 3, range(i, i + n // 2), 0, end, 2) for i in (first, first + n // 2)]
        return c.sort(c.narrow('vpackuswb', *vs), 1).reg

    def body():
        # eta + s and eta - s, which is the field, for the entries from i and from i + 128
        plus, minus = [], []
        for first in (0, 128):
            minus.append(unpacked(first))
            c.vpmaxub(largest, largest, minus[-1])
            plus.append(c.vpsubb(new, c.const(2 * eta, 1, True), minus[-1]))
        ring = plus + minus
        for part in range(4):
            both = c.vpor(new, ring[part], c.vpsllw(new, ring[(part + 1) % 4], 4))
            c.vmovdqa(Mem(out, 128 * part), both)
            if part == 0:  # the second s begins as the first
                c.vmovdqa(Mem(out, 512), both)
    c.repeat(128 // n, {out: n, packed: size * n // 256}, body, 'entries')
    r = c.returns()
    if t.evex:
        c.kmovq(r, c.vpcmpub(newk, largest, c.const(2 * eta, 1), GREATER))
    else:
        c.vpmovmskb(r.l, c.vpcmpgtb(new, largest, c.const(2 * eta, 1)))
    c.nonzero(r, c.negq, r)


def reorder_bytes(c, scratch, s):
    """Copies 256 bytes to scratch in dsa_ring_x86.order, for widen."""
    n = c.t.bytes
    for i in range(0, 256, n):
        want = [j for k in range(4) for j in order(c.t, i // c.t.lanes + k)]
        c.vmovdqa(Mem(scratch, i), c.permute(Mem(s, i), list(range(i, i + n)), want))


def widen(c, source, n, to=new):
    """Register n of a polynomial of signed bytes."""
    return c.vpmovsxbd(to, Mem(source, c.t.lanes * n, c.t.lanes))


def ntt_small(file, t):
    c = Code(file, t, 'ntt_small', '(out, s, scratch): the hat of 256 signed bytes.')
    _, s, scratch = c.args(3)
    if t.lanes == 8:
        reorder_bytes(c, scratch, s)
        s = scratch
    transform(c, s, 8, lambda n, to: widen(c, s, n, to))


def verify_c(file, t):
    c = Code(file, t, 'verify_c', '(out, unused, tails, scratch, terms): the transform of -2^13 c as poly, '
             'followed by the address tails.', public=True, local=True)
    out, _, tails, scratch, terms = c.args(5)
    c.movq(Mem(out, 1024), tails)
    out, n = c.movq(c.named('g', R10), out), t.bytes
    if t.lanes == 8:
        reorder_bytes(c, scratch, terms)
        terms = scratch
    transform(c, terms, 8, lambda k, to: c.vpmulld(to, widen(c, terms, k), c.const(-2 ** 13)), returns=True)
    c.constants_here()

    def body():  # from hat to poly
        even, odd = c.vmovdqa(new, Mem(out)), c.vmovdqa(new, Mem(out, n))
        if t.evex:
            x = c.vmovsldup(c.vmovdqa(new, even), odd, mask=c.mask(0xaaaa))
        else:
            x = c.vpblendd(new, even, c.vmovsldup(new, odd), 0xaa)
        c.vmovdqa(Mem(out), x)
        c.vmovdqa(Mem(out, n), high_words(c, even, odd))
    c.repeat(512 // n, {out: 2 * n}, body, 'pairs')


def aim(file, t, name, width):
    """aim for windows (entries of 1 byte), hint_c for tails of t0 (2 bytes)."""
    twice = 'twice ' if width == 2 else ''
    c = Code(file, t, name, f'(out, offsets, first): 64 addresses, first plus {twice}the offset.',
             public=True, local=True)
    out, offsets, first = c.args(3)
    n = t.bytes // 8
    base = c.vpbroadcastq(new, first if t.evex else c.vmovq(new.x, first).x)

    def body():
        for i in range(0, 16, n):
            x = c.vpmovzxwq(new, Mem(offsets, 2 * i, 2 * n))
            if width == 2:
                x = c.vpaddq(new, x, x)
            c.vmovdqa(Mem(out, 8 * i), c.vpaddq(new, x, base))
    c.repeat(4, {out: 128, offsets: 32}, body, 'terms')
    c.lfence()  # the addresses come from loaded offsets (README, Loads on Zen 3 and 4)


# NTTs of packed polynomials

def unpack_ntt(file, t, name, bits, tested=False):
    """mask_ntt, z_ntt (tested) and prepare_t1 (10 bits). BitUnpack gives 2^(bits - 1) less the field."""
    signed = bits > 10
    assert 2 ** (bits - 1 if signed else bits) <= ENTRY
    less = f'2^{bits - 1} less ' if signed else ''
    doc = f'(out, packed, scratch): the hat of {less}fields of {bits} bits.'
    if tested:
        doc += ' Returns 1 if an entry is larger than rax.'
    c = Code(file, t, name, doc, public=tested or not signed, local=tested)
    _, packed, scratch = c.args(3)
    if tested:
        tests = c.tests()
        bound = c.broadcast(c.named('g', RAX), Mem(scratch))

    def load(n, to):
        start, end = 0, 32 * bits
        if t.lanes == 8:  # packed advances: loads stay within the bytes of 16 entries
            start = bits * (n - n % 2)
            end = start + 2 * bits
        x = c.fields(Mem(packed), bits, order(t, n), start, end, to=new if signed else to).reg
        if signed:
            c.vpsubd(to, c.const(2 ** (bits - 1), hold=True), x)
        if tested:
            c.below(tests, c.vpabsd(new, to), bound)
    transform(c, packed, bits, load, last=(lambda: c.verdict(tests)) if tested else None)


# Rows. row preserves rax, r10 and r11, so these carry what is needed after it.

class Halves:
    """256 results of 16 bits, stored to memory in one loop and reloaded in the next."""

    def __init__(self, c, base, offset):
        self.c, self.place = c, Mem(base, offset)

    def store(self, v):
        first = min(v.at)
        self.c.vmovdqa(self.place + 2 * first, v.reg)
        self.at = [i - first for i in v.at]

    def load(self, k):
        x = self.c.vmovdqa(new, self.place + self.c.t.bytes * k)
        return Vec(x, [len(self.at) * k + i for i in self.at])


def row_arguments(c, poly, hat, out):
    """Sets up the arguments of row for a row whose length is in rax."""
    poly, hat, _ = move(c, (R8, poly), (R9, hat), (RDX, out))
    c.fence()
    c.leaq(c.named('g', RDI), Mem(poly, 1024))
    c.leaq(c.named('g', RSI), Mem(hat, 1024))
    c.leaq(c.named('g', RCX), Mem(c.named('g', RAX), -1))


def key_row(file, t):
    """A row of t = A s1 + s2 and Power2Round (Algorithms 6 and 35). Scratch: s2 at 0, the row at 256, halves
    at 1280 and 1792, two addresses at 2304; later the packed t1 at 0 and t0 at 512."""
    c = Code(file, t, 'key_row', '(t1, t0, a, s, s2, scratch), with the length of the row in rax. The '
             'fields are packed in scratch,\nwhere stores may overlap, and then copied out.', local=True)
    t1, t0, a, s, s2, scratch = c.args(6)
    reorder_bytes(c, scratch, s2)
    c.movq(Mem(scratch, 2304), t1)
    c.movq(Mem(scratch, 2312), t0)
    result = Mem(scratch, 256)
    scratch, halves = move(c, (R10, scratch), (R11, scratch))  # two pointers, for two strides
    row_arguments(c, a, s, c.leaq(c.named('g', RSI), result))
    high, low, n = Halves(c, halves, 1280), Halves(c, halves, 1792), t.bytes
    assert OUT + 4 < 2 * Q

    def each(*vs):
        t1s, t0s = [], []
        for v in vs:
            x = c.vpaddd(new, v.reg, widen(c, scratch, v.at[0] // t.lanes))  # in [-4, OUT + 4]
            x = c.vpminud(new, x, c.vpaddd(new, x, c.const(Q)))  # plus q if negative
            x = c.vpminud(new, x, c.vpsubd(new, x, c.const(Q)))  # in [0, q)
            rounded = c.vpaddd(new, x, c.const(2 ** 12 - 1))
            t1s.append(Vec(c.vpsrld(new, rounded, 13), v.at))
            field = c.vpsubd(new, c.const(2 ** 12, hold=True), x)  # 2^12 - t0 = 2^12 - x mod 2^13
            t0s.append(Vec(c.vpand(new, field, c.const(2 ** 13 - 1)), v.at))
        high.store(c.narrow('vpackusdw', *t1s))
        low.store(c.narrow('vpackusdw', *t0s))
    inverse(c, each, {scratch: 8, halves: 16})
    outs = [c.movq(newg, scratch), c.leaq(newg, Mem(scratch, 512))]

    def pack():
        for source, bits, out in zip((high, low), (10, 13), outs):
            v = c.join('vpmaddwd', c.sort(source.load(0), 2), 2 ** bits)
            c.store_bytes(Mem(out), *c.join_words(v, 2 * bits), bits * n // 16 + 64)
    c.repeat(512 // n, {halves: n, outs[0]: 10 * n // 16, outs[1]: 13 * n // 16}, pack, 'pack')
    for cell, offset, size in ((2304, 0, 320), (2312, 512, 416)):
        out = c.pointer(Mem(scratch, cell))
        for i in range(0, size, n):
            i = min(i, size - n)
            c.vmovdqu(Mem(out, i), c.vmovdqu(new, Mem(scratch, offset + i)))


def mirrored(c, v, gamma):
    """n = q - 1 - gamma - v mod q. With Decompose(v) = (r1, r0) and m = (q - 1) / 2 gamma this is
    2 gamma (m - 1 - r1) + gamma - r0, where 0 <= gamma - r0 < 2 gamma; only n = q - 1 stands for r1 = 0,
    r0 = -gamma. So a plain division gives both parts, with the special case of Algorithm 36."""
    assert v.low >= 0 and v.high <= 2 * Q - 1 - gamma
    n = c.vpsubd(new, c.const(Q - 1 - gamma, hold=True), v.reg)
    return c.vpminud(new, n, c.vpaddd(new, n, c.const(Q)))


def divisor(d):
    """d = 2^k odd. For y <= q / 2^k, the floor of y / odd is that of y factor / 2^(16 + shift)."""
    k = (d & -d).bit_length() - 1
    odd = d >> k
    shift = odd.bit_length() - 1
    factor = -(-2 ** (16 + shift) // odd)
    assert factor < 2 ** 16 and Q >> k < 2 ** 16
    assert all(y * factor >> 16 + shift == y // odd for y in range((Q >> k) + 1))
    return k, odd, factor, shift


def pack_w1(c, out, high, gamma, finish, pointers={}):
    """w1Encode (Algorithm 28): narrows the halves to bytes, applies finish(v, first entry) and packs.
    The sorts bring fields that are joined next to each other; store_bytes does the rest."""
    n, bits = c.t.bytes, w1_bits(gamma)

    def body():
        vs = [finish(c.narrow('vpackuswb', high.load(k), high.load(k + 1)), n * k // 2) for k in (0, 2)]
        if bits == 4:
            v = c.narrow('vpackuswb', *(c.join('vpmaddubsw', c.sort(v, 1, 16), 16) for v in vs))
            c.store_bytes(Mem(out), v.reg, v.at, n)
            return
        for v in vs:  # fields of 6 bits join to 12 and 24
            v = c.join('vpmaddubsw', c.sort(v, 1, 16 if n == 64 else 32), 64)
            v = c.join('vpmaddwd', v, 4096)
            c.store_bytes(Mem(out), v.reg, low_three(v.at), n * bits // 4 + 64)
    c.repeat(128 // n, {out: n * bits // 4, high.place.base: 4 * n, **pointers}, body, 'pack')


def w1_bits(gamma):
    return ((Q - 1) // (2 * gamma) - 1).bit_length()


def commit_row(file, t, name, gamma):
    """A row of w = A y, Decompose and w1Encode (Algorithm 7). Scratch: row, halves at 1024, w1 at 2048."""
    c = Code(file, t, name, f'(w1, low, a, y, scratch), with the length of the row in rax; gamma2 = {gamma}.',
             local=True)
    w1, low, a, y, scratch = c.args(5)
    low, halves = move(c, (R10, low), (R11, scratch))
    c.movq(Mem(scratch, 2048), w1)
    row_arguments(c, a, y, halves)
    high = Halves(c, halves, 1024)
    k, odd, factor, shift = divisor(2 * gamma)
    top = (Q - 1) // (2 * gamma) - 1
    assert top << shift < 2 ** 15 and odd << k - shift < 2 ** 15  # vpmaddwd is signed

    def each(*vs):
        n = [mirrored(c, v, gamma) for v in vs]
        lower, upper = c.vpsrld(new, n[0], k), c.vpslld(new, n[1], 16 - k)  # n >> k in either half of a word
        if t.evex:
            g = c.vpternlogd(lower, upper, c.const(0xffff), CHOOSE_BY_C)
        else:
            g = c.vpblendw(new, lower, upper, 0xaa)
        g = c.vpmulhuw(new, g, c.const(factor, 2))
        g = c.vpand(new, g, c.const(-2 ** shift, 2))  # the quotients by 2 gamma, times 2^shift
        g = c.vpminuw(new, g, c.const(top << shift, 2))  # n = q - 1
        for half, v in enumerate(vs):
            multiple = c.vpmaddwd(new, g, c.const(odd << k - shift << 16 * half))  # quotient times 2 gamma
            c.vmovdqa(Mem(low, 4 * v.at[0]), c.vpsubd(new, n[half], multiple))
        high.store(Vec(c.vpsrlw(new, g, shift), [i for pair in zip(*(v.at for v in vs)) for i in pair]))
    inverse(c, each, {low: 32, halves: 16})

    def finish(v, _):
        return Vec(c.vpsubb(new, c.const(top, 1, True), v.reg), v.at)
    pack_w1(c, c.pointer(Mem(halves, 2048)), high, gamma, finish)


def verify_row(file, t, name, gamma):
    """A row of A z - c t1 2^13, UseHint and w1Encode (Algorithms 8 and 40). The product of c and t1 is the
    first term of row. Scratch: the row, halves at 1024, the hints at 2048."""
    c = Code(file, t, name, f'(w1, a, z, further, c, scratch), with the length of the row in rax; '
             f'gamma2 = {gamma}.\n2 m - 1 less the quotient by gamma2 is twice the high part, plus 1 if the '
             'low part is positive.', public=True, local=True)
    w1, a, z, further, tail, scratch = c.args(6)
    assert tail is c.named('g', R8)  # where row expects it
    c.addq(further, Mem(tail, 1024))
    c.vmovdqa(Mem(scratch, 2048), c.vmovdqu(new.y, Mem(w1)).y)
    w1, halves, *_ = move(c, (R10, w1), (R11, scratch), (RDI, a), (RSI, z), (RDX, scratch), (R9, further),
                          (RCX, c.named('g', RAX)))
    high, n, m = Halves(c, halves, 1024), t.bytes, (Q - 1) // (2 * gamma)
    k, _, factor, shift = divisor(gamma)

    def each(*vs):
        v = c.narrow('vpackusdw', *(Vec(c.vpsrld(new, mirrored(c, v, gamma), k), v.at) for v in vs))
        quotient = c.vpmulhuw(new, v.reg, c.const(factor, 2))
        high.store(Vec(c.vpsrlw(new, quotient, shift), v.at))
    inverse(c, each, {halves: 16})
    bits = c.leaq(newg, Mem(halves, 2048))

    def use_hint(v, first):
        both = c.vpsubusb(new, c.const(2 * m - 1, 1, True), v.reg)  # 2 r1 + [r0 > 0]; saturates for n = q - 1
        broadcast = c.vpbroadcastq if n == 64 else c.vpbroadcastd
        hints = broadcast(new, Mem(bits, first // 8, n // 8))
        hints = c.vpshufb(new, hints, c.const([(i - first) // 8 for i in v.at], 1))
        bit = c.const([1 << i % 8 for i in v.at], 1)
        positive = c.vpand(new, both, c.const(1, 1))
        r1 = c.vpsrlw(new, c.vpsubb(new, both, positive), 1)  # even bytes: no bit crosses into the next
        change = c.vpsubb(new, c.vpaddb(new, positive, positive), c.const(1, 1))  # +1 or -1
        if t.evex:
            c.vpaddb(r1, r1, change, mask=c.vptestmb(newk, hints, bit))
        else:
            hinted = c.vpcmpeqb(new, c.vpand(new, hints, bit), bit)
            r1 = c.vpaddb(new, r1, c.vpand(new, change, hinted))
        if m == 16:
            r1 = c.vpand(new, r1, c.const(15, 1))
        else:
            r1 = c.vpminub(new, r1, c.vpaddb(new, r1, c.const(m, 1)))  # -1 becomes m - 1
            r1 = c.vpminub(new, r1, c.vpsubb(new, r1, c.const(m, 1)))  # m becomes 0
        return Vec(r1, v.at)
    pack_w1(c, w1, high, gamma, use_hint, {bits: n // 4})


# Products by the challenge: sums of tau shifted copies, read at the addresses that aim wrote

def sums(c, aimed, further, op, count, terms):
    """Adds count registers from each of terms addresses. Advances aimed past these."""
    n, total = c.t.bytes, []
    for i in range(terms):
        p = c.addq(c.pointer(Mem(aimed, 8 * i)), further)
        for k in range(count):
            if k == len(total):
                total.append(c.vmovdqu(new, Mem(p, n * k)))
            else:
                getattr(c, op)(total[k], total[k], Mem(p, n * k))
    c.addq(aimed, 8 * terms)
    return total


def per_nibble(eta):
    """How many entries of at most 2 eta a nibble can add up."""
    return 15 // (2 * eta)


class Nibbles:
    """A sum of windows. A group g adds as many windows as a nibble can hold. The bytewise sums of g (whole)
    and of g >> 4, shifted in 16 bits (upper), determine the sums of the lower and of the upper nibbles."""

    def __init__(self, c, aimed, further, eta):
        self.c, self.aimed, self.further = c, aimed, further
        self.count, self.group = 128 // c.t.bytes, per_nibble(eta)
        self.whole = self.upper = None

    def add_group(self):
        c = self.c
        g = sums(c, self.aimed, self.further, 'vpaddb', self.count, self.group)
        if self.whole is None:
            self.whole, self.upper = g, [c.vpsrlw(new, x, 4) for x in g]
            return
        for whole, upper, x in zip(self.whole, self.upper, g):
            c.vpaddb(whole, whole, x)
            c.vpaddb(upper, upper, c.vpsrlw(new, x, 4))

    def entries(self):
        """The 256 sums as registers of bytes; each must be below 256."""
        c, low, high = self.c, [], []
        for whole, upper in zip(self.whole, self.upper):
            # An even byte of upper also holds 16 times the lower nibbles of the next byte.
            crossed = c.vpand(new, c.vpsrlw(new, whole, 4), c.const(0xf0, 2))
            high.append(c.vpsubb(new, upper, crossed))
        for whole, h in zip(self.whole, high):
            low.append(c.vpsubb(new, whole, c.vpand(new, c.vpsllw(new, h, 4), c.const(0xf0, 1))))
        return low + high


def add_terms(c, parts, unrolled, name):
    """For eta = 4, where a group is one term. parts is {Nibbles: number of terms}; they share a loop."""
    turns = min(terms - 1 for terms in parts.values()) // unrolled
    for part, terms in parts.items():
        for _ in range(terms - turns * unrolled):
            part.add_group()

    def body():
        for _ in range(unrolled):
            for part in parts:
                part.add_group()
    c.repeat(turns, {}, body, name)
    return [part.entries() for part in parts]


SPLIT = 25, 24  # for eta = 4 the 49 terms overflow a byte and are summed in two parts


def small_product(file, t, eta):
    """The vectors at r8 (times_c) hold a mask to complement with, a number to add per part, and a shuffle."""
    how = {2: 'Bytes hold the sums of the 3 rax + 3 terms.', 4: 'Two bytewise sums are combined in 16 bits.'}
    c = Code(file, t, f'product{eta}', local=True,
             doc='Stores beta + 1 + c s or beta + 1 - c s at r11, from the addresses at r9, each plus r10. '
             f'The vectors at r8 select the sign\nand the order. {how[eta]} rdi, rsi and r11 are preserved.')
    choice, aimed, further, out = (c.named('g', r) for r in (R8, R9, R10, R11))
    c.f.result, n = [c.named('g', r) for r in (RDI, RSI, R11)], t.bytes

    def signed(x, part):
        return c.vpaddb(new, c.vpxor(new, x, Mem(choice)), Mem(choice, n + n * part))

    def ordered(x):
        return c.vpshufb(new, x, Mem(choice, 3 * n)) if n == 32 else x

    if eta == 2:
        total = Nibbles(c, aimed, further, eta)
        total.add_group()
        c.repeat(c.named('g', RAX), {}, total.add_group, 'terms')
        for k, x in enumerate(total.entries()):
            c.vmovdqa(Mem(out, n * k), ordered(signed(x, 0)))
        return
    assert 2 * eta * max(SPLIT) + 1 < 256
    one = Nibbles(c, aimed, further, eta)
    if t.evex:
        other = Nibbles(c, c.leaq(newg, Mem(aimed, 8 * SPLIT[0])), further, eta)
        first, second = add_terms(c, {one: SPLIT[0], other: SPLIT[1]}, 1, 'terms')
        first = [signed(x, 0) for x in first]
    else:  # 16 registers hold one part at a time
        first = [Mem(out, 512 + i) for i in range(0, 256, n)]
        for place, x in zip(first, *add_terms(c, {one: SPLIT[0]}, 2, 'terms')):
            c.vmovdqa(place, signed(x, 0))
        second, = add_terms(c, {Nibbles(c, aimed, further, eta): SPLIT[1]}, 2, 'more')
    # This order makes the results of vpunpck consecutive.
    unpacking = [8 * (i // 16) + n // 2 * (i // 8 % 2) + i % 8 for i in range(n)]
    for k, (x, y) in enumerate(zip(first, second)):
        y = signed(y, 1)
        x, y = (ordered(c.permute(r, list(range(n)), unpacking)) for r in (x, y))
        for half, op in enumerate((c.vpunpcklbw, c.vpunpckhbw)):
            total = c.vpmaddubsw(new, op(new, x, y), c.const(1, 1))
            c.vmovdqa(Mem(out, 2 * n * k + n * half), total)


def times_c(c, aimed, further, scratch, tau, eta, sign, at):
    """Calls small_product for beta + 1 + sign c s; at is the order of eight entries. Windows give k eta - c s
    for k terms, and the complement is 255 less that. Returns the address of the result, the bytes of an
    entry, and load(k), which brings register k as words."""
    n, lanes = c.t.bytes, c.t.lanes
    parts = (tau, 0) if eta == 2 else SPLIT
    group = per_nibble(2)
    assert sum(parts) == tau and (eta == 4 or tau % group == 0 and 2 * eta * tau + 1 < 256)
    flip, plus = (255, [2 * parts[0] * eta + 2, 2 * parts[1] * eta + 1]) if sign > 0 else (0, [1, 0])
    choice = [flip] * n + [plus[0]] * n + [plus[1]] * n + [i + k for i in range(0, n, 8) for k in at]
    scratch, *regs = move(c, (R11, scratch), (R9, aimed), (R10, further), (RAX, tau // group - 1))
    regs.append(c.leaq(c.named('g', R8), c.in_memory(choice, 1)))
    c.fence()
    c.callq(f'fastpq_dsa_product{eta}_{c.t.name}', reads=regs + [scratch], writes=changed(c, RSI, RDI, R11))
    c.constants_here()
    op, width = (c.vpmovzxbd, 1) if eta == 2 else (c.vpmovzxwd, 2)
    return scratch, width, lambda k: op(new, Mem(scratch, width * lanes * k, width * lanes))


def r0(file, t, name, tau, eta, gamma):
    c = Code(file, t, name, '(low, aimed, further, scratch): subtracts c s2 from the low part; returns 1 if '
             'an entry reaches gamma2 - beta.')
    low, aimed, further, scratch = c.args(4)
    n = t.lanes
    product, width, load = times_c(c, aimed, further, scratch, tau, eta, -1, order(t, 0)[:8])
    tests = c.tests()

    def body():
        for k in range(4):
            x = c.vmovdqa(new, Mem(low, 4 * n * k))
            x = c.vpsubd(new, x, load(k))  # gamma2 - beta - 1 - (r0 - c s2)
            c.vmovdqa(Mem(low, 4 * n * k), x)
            c.below(tests, x, 2 * (gamma - tau * eta) - 1, unsigned=True)
    c.repeat(64 // n, {low: 16 * n, product: 4 * n * width}, body, 'entries')
    c.verdict(tests)


def z(file, t, name, tau, eta, log):
    """The field of z is gamma1 - z = the field of the mask less c s1, so neither is unpacked in full."""
    c = Code(file, t, name, '(out, mask, aimed, further, scratch): z, packed; returns 1 if an entry reaches '
             'gamma1 - beta.\nTwo fields are kept together in a 64-bit quadword, the lower one at the top '
             'of its 32-bit word. The test is made on the field less beta + 1.')
    out, mask, aimed, further, scratch = c.args(5)
    n, bits, beta = t.lanes, log + 1, tau * eta
    up = 32 - bits  # the position of the lower field
    step = n * bits // 2  # bytes of mask and out in an iteration; 64 more may be touched
    product, width, load = times_c(c, aimed, further, scratch, tau, eta, 1, range(8))
    tests = c.tests()

    def body():
        for k in range(4):
            pairs = range(n * k // 2, n * (k + 1) // 2)
            want = [2 * bits * i // 8 + b - 1 if 1 <= b <= 5 else None for i in pairs for b in range(8)]
            x = c.gather(Mem(mask), want, 0, step + 64)  # the five bytes of a pair, from bit 8 on
            if bits == 20:
                x = c.vpsllq(new, x, up - 8)
            else:  # 36 bits: a pair begins at bit 0 or 4 of its first byte
                x = c.vpsllvq(new, x, c.const([up - 8 - 2 * bits * i % 8 for i in pairs], 8))
                x = c.vpand(new, x, c.const((2 ** (2 * bits) - 1) << up, 8))
            x = c.vpsubd(new, x, c.vpsllvd(new, load(k), c.const([up, 0])))  # gamma1 - beta - 1 - z
            c.below(tests, x, [2 ** bits - 2 * beta - 1 << s for s in (up, 0)], unsigned=True)
            x = c.vpaddd(new, x, c.const([beta + 1 << s for s in (up, 0)]))
            c.store_bytes(Mem(out), *c.close_gaps(x, pairs, 2 * bits, up), step + 64)
    c.repeat(64 // n, {out: step, mask: step, product: 4 * n * width}, body, 'entries')
    c.verdict(tests)


def prepare_t0(file, t):
    c = Code(file, t, 'prepare_t0', '(out, packed): the tail t0, -t0, t0, 1536 bytes.')
    out, packed = c.args(2)
    n = t.lanes

    def body():
        for i in range(0, 64, 2 * n):
            vs = [c.fields(Mem(packed), 13, range(j, j + n), 0, 104) for j in (i, i + n)]
            field = c.sort(c.narrow('vpackusdw', *vs), 2).reg  # 2^12 - t0
            c.vmovdqa(Mem(out, 512 + 2 * i), c.vpsubw(new, field, c.const(2 ** 12, 2)))
            t0 = c.vpsubw(new, c.const(2 ** 12, 2, True), field)
            c.vmovdqa(Mem(out, 2 * i), t0)
            c.vmovdqa(Mem(out, 1024 + 2 * i), t0)
    c.repeat(4, {out: 128, packed: 104}, body, 'entries')


FIT = (2 ** 15 - 1) // 2 ** 12  # seven terms of t0, |t0| <= 2^12, have a sum of 16 bits


def tail_product(file, t):
    c = Code(file, t, 'tail_product', local=True,
             doc='Stores -c t0 in 32 bits at r11, from the r8 + 7 rax addresses at r9, each plus r10; r8 <= '
             '7. rdi, rsi and rdx are preserved, r11 is advanced.\nSeven terms fit in 16 bits. Over such '
             'groups g, the sum of g modulo 2^16 and the sum of g >> 4 determine the full sum.')
    groups, first, tail, further, out = (c.named('g', r) for r in (RAX, R8, R9, R10, R11))
    c.f.result, n, count = c.args(3) + [out], t.lanes, 4
    natural = labels(range(2 * n), 2)
    unpacking = labels([4 * (i // 8) + n * (i // 4 % 2) + i % 4 for i in range(2 * n)], 2)

    def body():
        aimed = c.movq(newg, tail)
        whole = [c.vpxor(v, v, v) for v in c.v(count)]

        def term():
            p = c.addq(c.pointer(Mem(aimed)), further)
            for k, x in enumerate(whole):
                c.vpaddw(x, x, Mem(p, t.bytes * k))
        c.repeat(c.movq(newg, first), {aimed: 8}, term, 'first')
        upper = [c.vpsraw(new, g, 4) for g in whole]

        def group():
            for k, g in enumerate(sums(c, aimed, further, 'vpaddw', count, FIT)):
                c.vpaddw(whole[k], whole[k], g)
                c.vpaddw(upper[k], upper[k], c.vpsraw(new, g, 4))
        c.repeat(c.movq(newg, groups), {}, group, 'group')
        for k in range(count):
            rest = c.vpsubw(new, whole[k], c.vpsllw(new, upper[k], 4))  # the sum of g mod 16
            rest, top = (c.permute(r, natural, unpacking) for r in (rest, upper[k]))
            for half, op in enumerate((c.vpunpcklwd, c.vpunpckhwd)):
                total = c.vpmaddwd(new, op(new, rest, top), c.const([1, 16], 2))  # rest + 16 top
                c.vmovdqa(Mem(out, t.bytes * (2 * k + half)), total)
    c.repeat(128 // n // count, {out: 8 * n * count, further: 4 * n * count}, body, 'part')


def hint(file, t, name, tau, eta, gamma):
    """MakeHint as machine_dsa.h derives it. With u for the x of that file, x = gamma2 - beta - 1 - u here."""
    can_reach = tau * 2 ** 12 >= gamma  # whether |c t0| < gamma2 needs a test
    doc = '(bits, low, w1, further, c, scratch): returns the number of hints'
    if can_reach:
        doc += ', plus 1024 if c t0 reaches gamma2'
    c = Code(file, t, name, doc + '.\nx is gamma2 - beta - 1 less the number that is compared with gamma2 '
             'and -gamma2.')
    bits, low, w1, further, tail, scratch = c.args(6)
    groups = (tau - 1) // FIT  # after a first group of 1 to FIT terms
    assert (groups + 1) * (FIT * 2 ** 12 >> 4) < 2 ** 15  # the sum of g >> 4 in tail_product
    regs = move(c, (R11, scratch), (R9, tail), (R10, further), (R8, tau - FIT * groups), (RAX, groups))
    c.fence()
    c.callq(f'fastpq_dsa_tail_product_{t.name}', reads=regs, writes=changed(c, RDX, RSI, RDI))
    c.constants_here()
    product = c.leaq(newg, Mem(regs[0], -1024))
    n, width, entries = t.lanes, w1_bits(gamma), 4 * t.lanes
    ones = c.g()
    tests = c.tests() if can_reach else None
    c.xorl(ones.l, ones.l)
    least = -tau * eta - 1  # u > gamma2 if x < least
    most = 2 * gamma + least  # u < -gamma2 if x > most, u = -gamma2 if x = most

    def hints(first):
        """A mask or a vector of the hints of n entries."""
        at = range(first, first + n)
        minus, place = c.vmovdqa(new, Mem(product, 4 * first)), Mem(low, 4 * first)  # -c t0, low
        if can_reach:
            c.below(tests, c.vpabsd(new, minus), gamma)
        x = c.vpaddd(new, minus, place if n == 16 else c.vpermq(new, place, 0xd8))  # low in index order
        want = [width * i // 8 + b if 8 * b < width * i % 8 + width else None for i in at for b in range(4)]
        field = c.gather(Mem(w1), want, 0, entries * width // 8)
        select = c.const([(2 ** width - 1) << width * i % 8 for i in at])
        if t.evex:
            above = c.vpcmpd(newk, x, c.const(least), LESS)
            c.vpaddd(x, x, c.const(1), mask=c.vptestmd(newk, field, select))  # x + [w1 != 0] > most
            return c.korw(above, above, c.vpcmpd(newk, x, c.const(most), GREATER))
        w1_zero = c.vpcmpeqd(new, c.vpand(new, field, select), c.const(0))
        less = c.vpaddd(new, x, w1_zero)  # x - [w1 = 0] > most - 1
        above = c.vpcmpgtd(new, c.const(least, hold=True), x)
        return Vec(c.vpor(new, above, c.vpcmpgtd(new, less, c.const(most - 1))), at)

    def body():
        if t.evex:
            two, four = (c.kunpckbw, c.kunpckwd) if n == 8 else (c.kunpckwd, c.kunpckdq)
            halves = []
            for first in (0, 2 * n):
                a, b = hints(first), hints(first + n)
                halves.append(two(a, b, a))
            word = c.kmovq(newg, four(halves[0], halves[1], halves[0]))
        else:
            found = [hints(first) for first in range(0, entries, n)]
            v = c.narrow('vpacksswb', c.narrow('vpackssdw', *found[:2]), c.narrow('vpackssdw', *found[2:]))
            word = c.vpmovmskb(newg.l, c.sort(v, 1).reg)
        if n == 16:
            c.movq(Mem(bits), word)
        else:
            c.movl(Mem(bits, 0, 4), word.l)
        c.addq(ones, c.popcntq(newg, word))
    steps = {bits: entries // 8, low: 4 * entries, product: 4 * entries, w1: entries * width // 8}
    c.repeat(256 // entries, steps, body, 'entries')
    if can_reach:
        c.verdict(tests)
        c.shll(c.returns().l, 10)
        c.addq(c.returns(), ones)
    else:
        c.movq(c.returns(), ones)


def files():
    targets = [Target('avx2', 'y', False, False), Target('avx512y', 'y', True, False),
               Target('avx512', 'z', True, True)]
    if os.environ.get('WIDE'):  # a fourth target, in 512-bit registers without VBMI, for bench/ideas
        targets.append(Target('avx512w', 'z', True, False))
    for t in targets:
        file = File(t.machine, f'dsa_{t.name}', 'ML-DSA: the routines of c/machine_dsa.h.')
        sample(file, t)
        if t.lanes == 8:  # serves 512 bits too
            challenge(file, t)
        for eta in (2, 4):
            if t.vbmi or not t.evex:  # those for AVX2 serve AVX-512 without VBMI2 too
                eta_sampler(file, t, eta)
                pack_eta(file, t, eta)
            windows(file, t, eta)
            small_product(file, t, eta)
        transform_end(file, t)
        ntt_small(file, t)
        for log in (17, 19):
            unpack_ntt(file, t, f'mask_ntt{log}', log + 1)
            unpack_ntt(file, t, f'z_by{log}', log + 1, True)
        unpack_ntt(file, t, 'prepare_t1', 10)
        prepare_t0(file, t)
        tail_product(file, t)
        verify_c(file, t)
        aim(file, t, 'aim', 1)
        aim(file, t, 'hint_c', 2)
        row(file, t)
        key_row(file, t)
        for d in (32, 88):
            commit_row(file, t, f'commit_by{d}', (Q - 1) // d)
            verify_row(file, t, f'verify_by{d}', (Q - 1) // d)
        for n, p in SETS.items():
            assert p['l'] <= LONGEST
            for name in ('verify_c', 'aim', 'hint_c'):
                entry(file, t, f'{name}{n}', name)
            entry(file, t, f'key_row{n}', 'key_row', p['l'])
            for name in ('commit', 'verify'):
                entry(file, t, f'{name}_row{n}', f'{name}_by{(Q - 1) // p["gamma"]}', p['l'])
            entry(file, t, f'z_ntt{n}', f'z_by{p["log"]}', 2 ** p['log'] - p['tau'] * p['eta'] - 1)
            r0(file, t, f'r0_{n}', p['tau'], p['eta'], p['gamma'])
            z(file, t, f'z_{n}', p['tau'], p['eta'], p['log'])
            hint(file, t, f'hint{n}', p['tau'], p['eta'], p['gamma'])
        yield file
