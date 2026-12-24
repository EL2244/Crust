"""ML-DSA on AArch64: writes dsa_sample_neon.S, with the samplers, the challenge and the packing of short
secrets. c/machine_dsa.h holds the contracts; c/dsa_sample_portable.c, the same routines in C. Testing for
the end once per group, the samplers write up to 64 bytes past entry 255, as the contracts allow."""
from a64 import A64
from core import File, Mem, new, newg

Q = 8380417


def load_constants(f, place, n):
    """Loads n 128-bit vectors from the constant at place and returns their registers."""
    at = f.FASTP_ADR(newg, place)
    regs = f.v(n)
    for i in range(0, n - 1, 2):
        f.ldp(regs[i].q, regs[i + 1].q, Mem(at, 16 * i))
    if n % 2:
        f.ldr(regs[-1].q, Mem(at, 16 * (n - 1)))
    return regs


def return_count(f, first, at, size):
    """Returns the number of size-byte entries from first to at, capped at 256."""
    n = f.sub(newg, at, first)
    limit = f.mov(newg, 256)
    if size > 1:
        f.lsr(n, n, size.bit_length() - 1)
    with f.together():
        f.cmp(n, limit)
        f.csel(f.returns(), n, limit, 'lo')


def sample(file):
    """RejNTTPoly (Algorithm 30)."""
    f = file.function('fastpq_dsa_sample_neon', (
        'size_t sample(int32_t *a, const uint8_t *bytes, size_t blocks, size_t count)\n'
        'Stores sixteen candidates at a time. About once in 64 times one of them is not below q, '
        'and the sixteen are redone one by one.'), public=True)
    a, source, blocks, count = f.args(4)
    # where each group of four candidates begins in the one or two registers that hold it
    start = [0, 12, 8, 4]
    spread = [b for s in start for j in range(4) for b in (s + 3 * j, s + 3 * j + 1, s + 3 * j + 2, 255)]
    keep = [127 if i % 3 == 2 else 255 for i in range(48)]  # 23 bits of three bytes
    lift = list((2 ** 23 - Q).to_bytes(4, 'little')) * 4
    constants = load_constants(f, file.constant('uniform', spread + keep + lift, 1), 8)
    spread, keep, lift = constants[:4], constants[4:7], constants[7]
    at = f.add(newg, a, count, 'lsl #2')
    end = f.add(newg, a, 1024)
    sixteen = f.mov(newg, 16)
    q = f.movz(newg.w, Q % 65536)
    f.movk(q.w, Q >> 16, 'lsl #16')
    left = f.mul(newg, blocks, f.mov(newg, 56))  # candidates
    singles = f.g()  # how many to take one by one
    f.branch('b', 'next', after=0)

    f.label('sixteen', 4)
    r = f.row(3)
    f.ldp(r[0].q, r[1].q, Mem(source))
    f.ldr(r[2].q, Mem(source, 32))
    for x, k in zip(r, keep):
        f.and_(x.b16, x.b16, k.b16)
    holding = r[:1], r[:2], r[1:], r[2:]
    c = [f.tbl(new.b16, [x.b16 for x in regs], s.b16) for regs, s in zip(holding, spread)]
    f.stp(c[0].q, c[1].q, Mem(at))
    f.stp(c[2].q, c[3].q, Mem(at, 32))
    x = f.umax(new.s4, c[0].s4, c[1].s4)
    y = f.umax(new.s4, c[2].s4, c[3].s4)
    largest = f.umax(new.s4, x.s4, y.s4)
    f.note('bit 23 of x + 2^23 - q is set if and only if x >= q')
    high = f.addhn(new.h4, largest.s4, lift.s4)
    over = f.fmov(newg, high.d)
    f.mov(singles, 16)
    f.tst(over, 0x0080008000800080)
    f.branch('b.ne', 'close')
    f.add(source, source, 48)
    f.add(at, at, 64)
    f.sub(left, left, 16)
    f.label('next')
    f.cmp(left, sixteen)
    f.ccmp(at, end, 2, 'hs')  # 2 sets the carry flag, which reads as at >= end
    f.branch('b.lo', 'sixteen', after=2)
    f.note('a block has 56 candidates, so eight may be left')
    f.mov(singles, left)
    f.cmp(left, 0)
    f.ccmp(at, end, 2, 'ne')
    f.branch('b.hs', 'done', after=2)

    f.label('close')
    f.sub(left, left, singles)
    f.label('one')
    x = f.ldr(newg.w, Mem(source, step=3))
    f.and_(x.w, x.w, 2 ** 23 - 1)
    f.str(x.w, Mem(at))
    further = f.add(newg, at, 4)
    with f.together():
        f.cmp(x.w, q.w)
        f.csel(at, further, at, 'lo')
    f.subs(singles, singles, 1)
    f.branch('b.ne', 'one')
    f.branch('b', 'next', after=0)

    f.label('done')
    return_count(f, a, at, 4)


def eta(file, eta):
    """RejBoundedPoly (Algorithm 31) on 136 bytes: four iterations of 32 bytes, and eight bytes."""
    f = file.function(f'fastpq_dsa_eta{eta}_neon', (
        'size_t eta(int8_t *s, const uint8_t *bytes, size_t count)\n'
        'Four bytes hold a group of eight 4-bit candidates. '
        'The byte of accept flags indexes a table of the positions to take them from.'))
    s, source, count = f.args(3)
    bound = 15 if eta == 2 else 9
    # Candidate k of a group is in byte k / 2 of the register of low nibbles (k even) or of high nibbles (k
    # odd).
    rows = [[k // 2 + 16 * (k % 2) for k in range(8) if m >> k & 1] for m in range(256)]
    rows = [b for row in rows for b in row + [0] * (8 - len(row))]
    table = f.FASTP_ADR(newg, file.constant('places', rows, 1))
    values = [eta - b % (2 * eta + 1) for b in range(16)]
    value, weight = load_constants(f, file.constant(f'eta{eta}', values + [3, 12, 48, 192] * 4, 1), 2)
    low, odd, below, below16 = [f.movi(new.b16, x) for x in (15, 0xaa, bound, 16 * bound)]
    group = {g: f.movi(new.b8, 4 * g) for g in (1, 2, 3)}  # where group g begins in its registers
    at = f.add(newg, s, count)
    end = f.add(newg, s, 256)

    def split(x):
        """The values of the low and of the high nibbles of sixteen bytes, and the flags: in a group, bits
        2k and 2k + 1 are those of the nibbles of byte k."""
        nibble = f.and_(new.b16, x.b16, low.b16)
        pair = f.row(2)
        f.tbl(pair[0].b16, [value.b16], nibble.b16)
        f.tbl(pair[1].b16, [value.b16], f.ushr(new.b16, x.b16, 4).b16)
        good = f.cmhi(new.b16, below.b16, nibble.b16)
        f.bit(good.b16, f.cmhi(new.b16, below16.b16, x.b16).b16, odd.b16)
        return pair, f.and_(good.b16, good.b16, weight.b16)

    def take(pairs, flags, groups):
        """Stores the accepted values of each group."""
        good = f.addp(new.b16, flags[0].b16, flags[1].b16)
        f.addp(good.b16, good.b16, good.b16)  # byte g has the flags of group g
        masks = f.umov(newg, good.d[0])
        counts = f.umov(newg, f.cnt(new.b8, good.b8).d[0])
        for g in range(groups):
            index = f.ldr(new.d, Mem(table, index=f.ubfx(newg, masks, 8 * g, 8), scale=8))
            if g % 4:
                f.add(index.b8, index.b8, group[g % 4].b8)
            taken = f.tbl(new.b8, [x.b16 for x in pairs[g // 4]], index.b8)
            f.str(taken.d, Mem(at))
            f.add(at, at, f.ubfx(newg, counts, 8 * g, 8))

    iterations = f.mov(newg, 4)
    f.label('turn', 4)
    f.cmp(at, end)
    f.branch('b.hs', 'done')
    x, y = f.v(2)
    f.ldp(x.q, y.q, Mem(source, step=32))
    (x_pair, x_flags), (y_pair, y_flags) = split(x), split(y)
    take([x_pair, y_pair], [x_flags, y_flags], 8)
    f.subs(iterations, iterations, 1)
    f.branch('b.ne', 'turn')
    f.cmp(at, end)
    f.branch('b.hs', 'done')
    pair, flags = split(f.ldr(new.d, Mem(source)))
    take([pair], [flags, flags], 2)
    f.label('done')
    return_count(f, s, at, 1)


def pack_eta(file, eta):
    """BitPack (Algorithm 17) with fields of three or four bits."""
    f = file.function(f'fastpq_dsa_pack_eta{eta}_neon',
                      'void pack_eta(uint8_t *out, const int8_t *s), with entries of s in [-eta, eta]')
    out, s = f.args(2)
    bits = 3 if eta == 2 else 4
    top = f.movi(new.b16, eta)

    def pairs(i):
        """32 values eta - s from entry 32 i on, two in each byte."""
        x = f.v(2)
        f.ldp(x[0].q, x[1].q, Mem(s, 32 * i))
        for y in x:
            f.sub(y.b16, top.b16, y.b16)
            f.usra(y.h8, y.h8, 8 - bits)  # the pair is in the low byte of the halfword
        return f.uzp1(new.b16, x[0].b16, x[1].b16)
    if eta == 4:
        for i in range(0, 8, 2):
            x, y = pairs(i), pairs(i + 1)
            f.stp(x.q, y.q, Mem(out, 16 * i))
        return
    # Output byte i is byte i % 3 of word i / 3, counted from the first of the two registers of its tbl.
    close = [i // 3 * 4 + i % 3 - i // 16 * 16 for i in range(48)]
    close = load_constants(f, file.constant('close', close, 1), 3)
    six = f.movi(new.h8, 63)
    twelve = f.movi(new.s4, 15, 'msl #8')  # 0xfff
    for i in range(2):
        words = f.row(4)
        for j, w in enumerate(words):
            x = pairs(4 * i + j)             # 6 bits in each byte
            y = f.ushr(new.h8, x.h8, 2)
            f.bit(y.b16, x.b16, six.b16)     # 12 bits in each halfword
            f.ushr(w.s4, y.s4, 4)
            f.bit(w.b16, y.b16, twelve.b16)  # 24 bits in each word
        for j in range(3):
            x = f.tbl(new.b16, [words[j].b16, words[j + 1].b16], close[j].b16)
            f.str(x.q, Mem(out, 48 * i + 16 * j))


def challenge(file):
    """SampleInBall (Algorithm 29), on the positions of the terms in place of the coefficients."""
    f = file.function('fastpq_dsa_challenge_neon', (
        'size_t challenge(uint16_t *offsets, const uint8_t *bytes, size_t len, size_t tau)\n'
        'Byte n of the four registers holds the position of term n, drawn at step i = 256 - tau + n. '
        'A term at the drawn position\n'
        'moves to position i. A rejected byte counts as i, where no term is, and is overwritten. '
        'Terms not yet drawn hold 255.'), public=True)
    offsets, source, length, tau = f.args(4)
    to = f.mov(newg, offsets)  # x0 takes the result
    signs = f.ldr(new.d, Mem(source))
    end = f.add(newg, source, length)
    i = f.sub(newg, f.mov(newg, 256), tau)
    f.add(source, source, 8)
    first = f.dup(new.b16, i.w)
    numbers = load_constants(f, file.constant('steps', range(64), 1), 4)
    # for n >= tau they wrap and are never reached
    steps = [f.add(new.b16, first.b16, n.b16) for n in numbers]
    places = [f.movi(new.b16, 255) for _ in steps]
    result = f.returns()
    f.mov(result, 0)
    f.label('next', 4)
    f.cmp(source, end)
    f.branch('b.hs', 'done')
    now = f.dup(new.b16, i.w)
    j = f.v()
    f.ld1r([j.b16], Mem(source, 0, 1))
    f.umin(j.b16, j.b16, now.b16)
    for place, step in zip(places, steps):
        moved = f.cmeq(new.b16, place.b16, j.b16)
        drawn = f.cmeq(new.b16, step.b16, now.b16)
        f.bit(place.b16, j.b16, drawn.b16)
        f.bit(place.b16, now.b16, moved.b16)
    byte = f.ldrb(newg.w, Mem(source, step=1))
    with f.together():
        f.cmp(byte, i)
        f.cinc(i, i, 'ls')
    f.cmp(i, 256)
    f.branch('b.ne', 'next')
    f.note('256 - position, plus 256 where the sign bit is set')
    which = [n // 8 for n in range(64)] + [1 << n % 8 for n in range(16)]  # the byte and the bit of sign n
    *which_byte, which_bit = load_constants(f, file.constant('signs', which, 1), 5)
    one = f.movi(new.b16, 1)
    zero = f.movi(new.b16, 0)
    for k, place in enumerate(places):
        high = f.tbl(new.b16, [signs.b16], which_byte[k].b16)
        high = f.cmtst(new.b16, high.b16, which_bit.b16)  # 0 or -1
        f.sub(high.b16, one.b16, high.b16)                # 1 or 2
        x = f.usubw(new.h8, f.zip1(new.b16, zero.b16, high.b16).h8, place.b8)
        y = f.usubw2(new.h8, f.zip2(new.b16, zero.b16, high.b16).h8, place.b16)
        f.stp(x.q, y.q, Mem(to, 32 * k))
    f.mov(result, 1)
    f.label('done')


def files():
    file = File(A64(), 'dsa_sample_neon', 'ML-DSA: samplers, challenge, packing of s.')
    sample(file)
    for e in (2, 4):
        eta(file, e)
        pack_eta(file, e)
    challenge(file)
    return [file]
