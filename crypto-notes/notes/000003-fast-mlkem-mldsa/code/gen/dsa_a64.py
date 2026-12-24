"""ML-DSA on Neon: the routines of c/machine_dsa.h, apart from the samplers (dsa_sample_a64.py).

files() at the end lists three files. The family neon targets cores with one slow vector multiplier, wide
those with two or more; both use dsa_windows, which has the products with the challenge. In neon a job, the
permutation of a lone Keccak state (lone_a64.py), is interleaved with the functions named _with.

b0..b7  the bits of the index of a coefficient: two of them select the lane, the others the vector
hat     the negated NTT in the order of FIPS 204, so that an inverse NTT returns -w
low     the low part plus gamma2; r0 subtracts c s2 + beta + 1
window  e = (-s, s, -s) + eta, entries j and j + 128 in the nibbles of byte j
tail    of t0: -t0, t0, -t0 in halfwords; for its c, addresses. Of t1: its hat; for its c, hat and an address

Products by constants use Shoup's method (times). In the NTTs each register has a bound on the absolute values
of its words (within). Each function loads and stores words within the bounds listed below; the order of the
calls is not checked against them. Read times, forward_head and forward_tail, then products, row_head and
row_tail. Rows end by rounding and packing."""
import itertools

from a64 import A64
from core import PLAIN, File, Function, Mem, new, newg
from keccak import RC
from lone_a64 import OWED, STATE, Lone

Q, ZETA = 8380417, 1753
SETS = {44: dict(L=4, tau=39, eta=2, bits=18, m=44),  # bits of a field of z; m = (q - 1) / (2 gamma2)
        65: dict(L=5, tau=49, eta=4, bits=20, m=16),
        87: dict(L=7, tau=60, eta=2, bits=20, m=16)}
ROOM = 4096 - 2 * STATE  # the offset in scratch (DSA_SCRATCH bytes) of the two copies of a job's state
CUT = 22  # the quotient of a sum of products by q is estimated from its bits above this position
JOB_TEMPS = [4, 5, 27, 28, 29]  # more registers for inner functions with a job; mask_head needs all of them
FORWARD, INVERSE = (3, 3), (2, 4)  # rounds of a job in an iteration of the head and of the tail
ZERO = 255  # an index for which tbl writes zero
# Bounds in memory. The NTT has one for each of its inputs: masks and z, s and c, t1 2^13. The proofs and the
# tests let rows take any NTT within 5.6 q, for which the last three bounds are slightly larger.
ENTRY = 2 ** 19, 4, 1023 << 13  # before the NTT,
OPENED = 2.1 * Q, 2.05 * Q, 3.05 * Q  # after its head,
HAT = 4.2 * Q, 4.1 * Q, 5.1 * Q  # and at its end
REMAINDER, DOUBLED, OUT = 0.95 * Q, 15.2 * Q, 0.54 * Q  # after products, row_head and row_tail


class Core(A64):
    """slow: a multiplication of four words occupies the only vector multiplier for two cycles (Neoverse N1),
    so some multiplications by q are done with shifts. Inner functions save no registers. They preserve x0 to
    x5, or x0 to x3 with a job, which also uses x19 to x29."""

    def __init__(self, tag, slow, inner=False, job=False):
        super().__init__(tag=tag)
        self.slow = slow
        self.reach = 48 if job else 32
        self.issue = 8 if slow else 7
        self.loads = 'l0', 'l1', 'l0a'  # the units by which schedule.packed knows a load
        if inner:
            self.pool['g'] = list(range(6, 18)) + (JOB_TEMPS if job else [])

    def cost(self, ins):
        latency, units = super().cost(ins)
        if not self.slow:  # twice the units
            twice = {'v0': ['v0', 'v2'], 'v1': ['v1', 'v3'], 'l0': ['l0', 'l2'], 'i0': ['i0', 'i2']}
            return latency, [u for unit in units[::-1] for u in twice.get(unit, [unit])]
        if units == ['v0']:  # in steps of two cycles: one product of words, or two long products
            return 3, ['v0', 'w0'] if ins.op[1:4] in ('mul', 'mla', 'mls') else ['v0']
        if units[0][0] == 'v':
            return -(-latency // 2), ['v1', 'w1']
        return -(-latency // 2), [u + k for u in units for k in 'ab']


class Job(Lone):
    """A Keccak permutation spread over several inner functions, in the same registers in all of them. The
    state alternates between state + STATE and spare; an odd number of rounds swaps the two pointers."""

    def __init__(self, f):
        self.f, self.kept = f, [f.named('g', n) for n in range(19, 27)]
        self.state, self.spare, self.constants, *self.c = self.kept

    def carry(self, n):
        """Interleaves n rounds with the code of the current block."""
        f, block = self.f, self.f.blocks[-1]

        def part():
            self.rounds(n)
            for i in block.code:  # Lone has the other copy at state + 0
                m = i.load or i.store
                if m and m.base is self.state and m.offset < STATE:
                    m.base = self.spare
                f.machine.effects(i)
            if n % 2:
                old = f.add(newg, self.state, STATE)
                f.sub(self.state, self.spare, STATE)
                f.mov(self.spare, old)
        if not PLAIN:  # the vector code is scheduled on its own first
            f.spare = 1
            constants = {r for i in block.code for r in i.reads} - {r for i in block.code for r in i.writes}
            block.code = [block.code[i] for i in f.packed(block, constants)]
        self.weave(part)
        f.eager, block.ordered = None, True


class Kit:
    """An output file, with the settings that its functions share."""

    def __init__(self, name, tag, slow):
        self.tag, self.slow = tag, slow
        self.file = File(Core(tag, slow), 'dsa_' + name, 'ML-DSA on Neon.')

    def symbol(self, name, job):
        return f'fastpq_dsa_{name}{"_with" if job else ""}_{self.tag}'

    def function(self, name, doc, public=False, inner=False, rounds=0):
        """rounds: of a job, in each iteration; for an outer function with a job, any nonzero number."""
        if rounds:
            doc += f' Each loop iteration has {rounds} rounds of the job.' if inner else ' With a job.'
        machine = Core(self.tag, self.slow, inner, rounds > 0)
        f = Function(machine, self.symbol(name, rounds), doc, public, inner)
        f.eager, f.job, f.carried = 3, Job(f), rounds
        f.shift_credit = 0  # see less_multiple
        f.bounds = {}  # see within
        if rounds and inner:
            f.result = f.job.kept
        self.file.functions.append(f)
        return f

    def call(self, f, name, *args, job=False):
        """Calls an inner function with arguments from x6 on, each a register or a pair (register, offset)."""
        regs = inner_args(f, len(args))
        for r, a in zip(regs, args):
            if not isinstance(a, tuple):
                f.mov(r, a)
                continue
            base, offset = a
            if offset > 4095:  # beyond the 12 bits of an immediate
                base, offset = f.add(r, base, 1, 'lsl #12'), offset - 4096
            f.emit('add' if offset >= 0 else 'sub', r, base, abs(offset))
        reads = regs + (f.job.kept if job or name == 'job_end' else [])
        writes = [f.named('v', n) for n in range(32)] + (f.job.kept if job or name == 'job_begin' else [])
        writes += [f.named('g', n) for n in [*range(6, 18), 30] + (JOB_TEMPS if job else [])]
        f.fence()
        f.bl(self.symbol(name, job), reads=reads, writes=writes)
        f.fence()

    def table(self, f, name, values, width=4):
        return f.FASTP_ADR(newg, self.file.constant(name, values, width))

    def vector(self, f, name, values, width=4):
        return f.ldr(new.q, Mem(self.table(f, name, values, width)))


def inner_args(f, n):
    return [f.named('g', 6 + i) for i in range(n)]


def load_words(f, base, offset, n, step=None):
    """Loads one or two words of 64 bits."""
    w = f.g(n)
    f.emit('ldp' if n == 2 else 'ldr', *w, Mem(base, offset, step=step))
    return w


def store_words(f, w, place):
    f.emit('stp' if len(w) == 2 else 'str', *w, place)


def job_ends(kit):
    """Lone.begin and Lone.end as separate functions, which also move the state to scratch and back."""
    f = kit.function('job_begin', 'XORs the block at x6 into the state at x7 and keeps the result near the '
                     'end of the scratch at x8.', inner=True)
    job = f.job
    f.result = job.kept
    block, state, scratch = inner_args(f, 3)
    f.add(job.state, scratch, ROOM)
    f.mov(job.spare, job.state)
    f.FASTP_ADR(job.constants, kit.file.constant('rounds', RC, 8))
    for i in range(0, 25, 2):
        w = load_words(f, state, 8 * i, min(2, 25 - i))
        if i < 17:
            for lane, word in zip(w, load_words(f, block, 8 * i, min(2, 17 - i))):
                f.eor(lane, lane, word)
        for j, lane in enumerate(w, i):
            if j < 5:
                f.mov(job.c[j], lane)
            else:
                f.eor(job.c[j % 5], job.c[j % 5], lane)
            if OWED[j]:
                f.ror(lane, lane, OWED[j])
        store_words(f, w, Mem(job.state, STATE + 8 * i))

    f = kit.function('job_end', 'Writes the state to x6, and 168 bytes of it to x7.', inner=True)
    state, out = inner_args(f, 2)
    for i in range(0, 25, 2):
        w = load_words(f, f.job.state, STATE + 8 * i, min(2, 25 - i))
        for j, lane in enumerate(w, i):
            if OWED[j]:
                f.ror(lane, lane, 64 - OWED[j])
        store_words(f, w, Mem(state, 8 * i))
        if i < 21:
            store_words(f, w[:21 - i], Mem(out, 8 * i))


def splat(f, value, shape='s4'):
    """value in all lanes."""
    assert 0 <= value < 2 ** 32
    r = f.movz(newg.w, value & 0xffff)
    if value >> 16:
        f.movk(r.w, value >> 16, 'lsl #16')
    return f.dup(getattr(new, shape), r.w)


def pair(f, base, offset):
    """Loads two vectors."""
    x, y = f.v(2)
    f.ldp(x.q, y.q, Mem(base, offset))
    return [x, y]


def store_pair(f, x, y, place):
    f.stp(x.q, y.q, place)


def loop(f, count):
    """Opens a loop of count iterations; returns the function that closes it, with the rounds of a job."""
    n = f.movz(newg, count)
    name = f'loop{len(f.blocks)}'
    f.label(name, 4)

    def end():
        if f.carried:
            f.job.carry(f.carried)
        f.subs(n, n, 1)
        f.branch('b.ne', name)
    return end


def flag(f, bad, failed):
    """Adds the failures of a comparison to bad."""
    f.orr(bad.b16, bad.b16, failed.b16)


def verdict(f, bad, to=None):
    """Sets to, or the return register, to 1 if bad is not 0, else to 0."""
    x = f.orr(new.b16, bad.b16, f.ext(new.b16, bad.b16, bad.b16, 8).b16)
    x = f.cmtst(new.d2, x.d2, x.d2)
    f.umov(to or f.returns(), f.ushr(new.d2, x.d2, 63).d[0])


# Products modulo q

def root(e):
    return pow(ZETA, e % 512, Q)


def zeta(k):
    """The table of FIPS 204, Appendix B."""
    return root(int(f'{k:08b}'[::-1], 2))


def shoup(w):
    """The centred representative of w, and w' = w 2^31 / q rounded to the nearest integer."""
    w = (w + Q // 2) % Q - Q // 2
    return [w, (w * 2 ** 32 + Q) // (2 * Q)]


def columns(ws):
    """Four factors as a vector of the w and a vector of the w'."""
    return [x for column in zip(*map(shoup, ws)) for x in column]


def lanes(regs, k):
    """Factor k in registers that hold two pairs w, w' each."""
    return regs[k // 2].s[k % 2 * 2], regs[k // 2].s[k % 2 * 2 + 1]


def load_columns(f, table, offset):
    return [r.s4 for r in pair(f, table, offset)]


def less_multiple(f, p, t, q, share):
    """p -= t q. With a slow multiplier, this share of the calls uses q = 2^23 - 2^13 + 1 and shifts,
    which moves work to the other vector unit."""
    if f.machine.slow:
        f.shift_credit += share
    if f.shift_credit < 1:
        f.mls(p.s4, t.s4, q)
        return
    f.shift_credit -= 1
    u = f.shl(new.s4, t.s4, 13)
    f.sub(p.s4, p.s4, t.s4)
    f.add(p.s4, p.s4, u.s4)
    f.shl(u.s4, u.s4, 10)
    f.sub(p.s4, p.s4, u.s4)


def within(f, x, *bound, bits=32):
    """Records that the words of x are within the bound, one number per input of the routine."""
    assert max(bound) < 2 ** (bits - 1), f.name
    f.bounds[x] = x.writer, bound
    return x


def bound_of(f, x):
    writer, bound = f.bounds[x]
    assert writer is x.writer, f.name  # not changed since
    return bound


def loaded(f, xs, *bound):
    return [within(f, x, *bound) for x in xs]


def check_stored(f, xs, *bound):
    assert all(a <= b for x in xs for a, b in zip(bound_of(f, x), bound, strict=True)), f.name


def times(f, x, w, q, share):
    """x w mod q, within q / 2 + |x| q / 2^32. w is a pair w, w' of lanes or of vectors."""
    t = f.sqrdmulh(new.s4, x.s4, w[1])  # round(x w' / 2^31)
    p = f.mul(new.s4, x.s4, w[0])
    less_multiple(f, p, t, q, share)
    return within(f, p, *(Q / 2 + b * Q / 2 ** 32 for b in bound_of(f, x)))


def butterfly(f, x, i, j, t, into=(new, new)):
    """x[i], x[j] = x[i] + t, x[i] - t."""
    bound = [a + b for a, b in zip(bound_of(f, x[i]), bound_of(f, t), strict=True)]
    x[i], x[j] = loaded(f, [f.add(into[0].s4, x[i].s4, t.s4), f.sub(into[1].s4, x[i].s4, t.s4)], *bound)


def transposed(f, x, y, shape):
    """The even and the odd elements of x and y, interleaved."""
    both = [op(getattr(new, shape), getattr(x, shape), getattr(y, shape)) for op in (f.trn1, f.trn2)]
    return loaded(f, both, *map(max, bound_of(f, x), bound_of(f, y)))


def reciprocal(a):
    """r = floor(2^47 / a). For 0 < b < q, floor(b r / 2^47) = floor((b - 1) / a): r is just below 2^47 / a,
    which costs a multiple of a one unit and no other b any. By monotonicity, checking the steps suffices."""
    r = 2 ** 47 // a
    assert r < 2 ** 31
    assert all(k * a * r >> 47 == k - 1 and (k * a + 1) * r >> 47 == k for k in range(1, (Q - 1) // a + 1))
    return r


# The NTT (Algorithm 41)

def head_table(kit, f):
    """q and the first fifteen twiddle factors, then -gamma1 for 18 and for 20 bits (at 128 and 144)."""
    factors = [x for k in range(1, 16) for x in shoup(zeta(k))]
    return kit.table(f, 'head', [Q, 0] + factors + [-2 ** 17] * 4 + [-2 ** 19] * 4)


def forward_head(f, table, out, load, advance):
    """The layers on b7..b4, in a loop over (b2, b3). load(m) returns the vector with (b4..b7) = m. The result
    is stored at out + 256 (b2, b3) + 16 m."""
    w = {0: f.ldr(new.q, Mem(table))}
    q = w[0].s[0]
    end = loop(f, 4)
    x = {}
    for layer in range(4):
        half = 8 >> layer
        for j in range(16):
            if j & half:
                continue
            k = (1 << layer) + j // (2 * half)
            if k // 2 not in w:
                w[k // 2] = f.ldr(new.q, Mem(table, 16 * (k // 2)))
            if layer == 0:
                x[j], x[j + 8] = load(j), load(j + 8)
            butterfly(f, x, j, j + half, times(f, x[j + half], lanes(w, k), q, .6))
            if layer == 3:
                check_stored(f, [x[j], x[j + 1]], *OPENED[:len(bound_of(f, x[j]))])
                store_pair(f, x[j], x[j + 1], Mem(out, 16 * j))
    f.add(out, out, 256)
    advance()
    end()


def forward_tail(kit, rounds):
    """An iteration takes four values of m = (b4..b7). x[4 m + b2 + 2 b3] begins with the lanes (b0, b1); two
    transpositions bring b1 and b0 into the index, and st2 restores the order."""
    f = kit.function('forward_tail', 'The NTT layers on b3..b0, from the 1024 bytes at x7 to the hat at x6. '
                     'Each layer adds at most 0.51 q.', inner=True, rounds=rounds)
    out, src = inner_args(f, 2)
    factors = []
    for m in range(16):  # 160 bytes: for b3 at 0, b2 at 16, b1 at 32, b0 at 96
        factors += shoup(zeta(16 + m)) + [0, 0] + shoup(zeta(32 + 2 * m)) + shoup(zeta(33 + 2 * m))
        for b3 in 0, 1:
            factors += columns(zeta(64 + 4 * m + 2 * b3 + lane // 2) for lane in range(4))
        for b3 in 0, 1:
            factors += columns(zeta(128 + 8 * m + 4 * b3 + lane) for lane in range(4))
    table = kit.table(f, 'tail', factors)
    q = splat(f, Q).s4
    end = loop(f, 4)
    x = {}
    for m in 0, 2:
        for b2 in 0, 1:
            i = 4 * m + b2
            x[i], x[i + 4] = loaded(f, pair(f, src, 256 * b2 + 16 * m), *OPENED)
            x[i + 2], x[i + 6] = loaded(f, pair(f, src, 256 * (b2 + 2) + 16 * m), *OPENED)
            for j in i, i + 4:
                w = f.ldr(new.d, Mem(table, 160 * (j // 4)))
                butterfly(f, x, j, j + 2, times(f, x[j + 2], lanes([w], 0), q, .45))
    halves = [(4 * m + 2 * b3, 160 * m, b3) for m in range(4) for b3 in (0, 1)]
    for i, at, b3 in halves:
        w = f.ldr(new.d, Mem(table, at + 16 + 8 * b3))
        butterfly(f, x, i, i + 1, times(f, x[i + 1], lanes([w], 0), q, .45))
        x[i], x[i + 1] = transposed(f, x[i], x[i + 1], 'd2')  # by b1, lanes (b0, b2)
    for i, at, b3 in halves:
        w = load_columns(f, table, at + 32 + 32 * b3)
        butterfly(f, x, i, i + 1, times(f, x[i + 1], w, q, .45))
        x[i], x[i + 1] = transposed(f, x[i], x[i + 1], 's4')  # by b0, lanes (b1, b2)
    for i, at, b3 in halves:
        w = load_columns(f, table, at + 96 + 32 * b3)
        product = times(f, x[i + 1], w, q, .45)
        check_stored(f, [product], *[0.51 * Q] * 3)  # what the last layer adds
        butterfly(f, x, i, i + 1, product, f.row(2))
        check_stored(f, [x[i], x[i + 1]], *HAT)
        f.st2([x[i].s4, x[i + 1].s4], Mem(out, step=32))
    f.add(src, src, 64)
    f.add(table, table, 640)
    end()


def plain_head(kit):
    f = kit.function('plain_head', 'The first NTT layers for the 32-bit words at x7, stored to x6.',
                     inner=True)
    out, src = inner_args(f, 2)
    forward_head(f, head_table(kit, f), out, lambda m: within(f, f.ldr(new.q, Mem(src, 64 * m)), *ENTRY),
                 lambda: f.add(src, src, 16))


def stage(f, scratch, sixteen, kind):
    """Stores the words that sixteen calls of sixteen() return at scratch + 1024, for transform. kind is the
    place of the input in ENTRY."""
    words = f.add(newg, scratch, 1024)
    end = loop(f, 16)
    x = sixteen()
    check_stored(f, x, ENTRY[kind])
    store_pair(f, x[0], x[1], Mem(words, step=32))
    store_pair(f, x[2], x[3], Mem(words, step=32))
    end()


def transform(kit, f, out, scratch):
    kit.call(f, 'plain_head', scratch, (scratch, 1024))
    kit.call(f, 'forward_tail', out, scratch)


class Fields:
    """Loads of four fields of bits bits that begin at a byte boundary: tbl moves the bytes of each into a
    lane, and a shift moves its lowest bit to bit to. With to + bits = 32 the bits above it drop out."""

    def __init__(self, kit, f, bits, to):
        assert bits % 2 == 0
        self.f, self.size = f, 16 if bits > 16 else 8  # bytes of a load
        self.back = self.size - bits // 2  # those of them after the four fields
        need = -(-(bits + 6) // 8)  # bytes of a field, which begins at an even bit
        low = 4 - need if to + bits == 32 else 0  # zero bytes below them in the lane
        index, shifts = [], []
        for j in range(4):
            byte, bit = divmod(bits * j, 8)
            index += [ZERO] * low + [min(byte + k, bits // 2 - 1) for k in range(need)]
            index += [ZERO] * (4 - need - low)
            shifts += [to - bit - 8 * low, 0, 0, 0]
        late = [i if i == ZERO else i + self.back for i in index]
        table = kit.table(f, f'fields{bits}', index + late + shifts, 1)
        self.index, self.late = pair(f, table, 0)
        self.shifts = f.ldr(new.q, Mem(table, 32))

    def load(self, src, offset, last=False):
        """last: the load starts earlier to avoid reading past the string."""
        f = self.f
        x = f.v()
        if last:
            offset -= self.back
        op = 'ldur' if offset % self.size or offset < 0 else 'ldr'
        f.emit(op, x.q if self.size == 16 else x.d, Mem(src, offset))
        x = f.tbl(new.b16, [x.b16], (self.late if last else self.index).b16)
        return f.ushl(new.s4, x.s4, self.shifts.s4)


def centred(kit, f, bits, table):
    """Returns load(src, at, last): four entries of v - gamma1 = -y, v being the packed number."""
    fields = Fields(kit, f, bits, 32 - bits)
    minus_gamma1 = Mem(table, {18: 128, 20: 144}[bits])

    def load(src, at, last=False):
        x = f.ldr(new.q, minus_gamma1)
        return within(f, f.usra(x.s4, fields.load(src, at, last).s4, 32 - bits), 2 ** (bits - 1))
    return load


def stage_packed(kit, f, bits, check=None):
    """Unpacks the mask or z at x1 for transform, without reading past its end."""
    _, src, scratch = f.args(3)
    load = centred(kit, f, bits, head_table(kit, f))

    def sixteen():
        x = [load(src, bits // 2 * j, last=j == 3) for j in range(4)]
        if check:
            check(x)
        f.add(src, src, 2 * bits)
        return x
    stage(f, scratch, sixteen, 0)


def mask_ntt(kit, bits, rounds):
    f = kit.function(f'mask_ntt{bits - 1}', f'The negated NTT of a mask, bounded by {HAT[0] / Q:.1f} q in '
                     'absolute value.', rounds=rounds)
    out, src, scratch, *job = f.args(6 if rounds else 3)
    if kit.slow and not rounds:  # seldom called, so it has no head of its own
        stage_packed(kit, f, bits)
        transform(kit, f, out, scratch)
        return
    if rounds:
        state, block, squeezed = job
        kit.call(f, 'job_begin', block, state, scratch)
        scratch = f.job.state, -ROOM  # the pointers are swapped an even number of times in each call
        squeezed = f.mov(newg, squeezed)
    kit.call(f, f'mask_head{bits - 1}', scratch, src, job=rounds)
    kit.call(f, 'forward_tail', out, scratch, job=rounds)
    if rounds:
        kit.call(f, 'job_end', state, squeezed)

    f = kit.function(f'mask_head{bits - 1}', 'The first NTT layers for the mask at x7, stored to x6.',
                     inner=True, rounds=rounds)
    out, src = inner_args(f, 2)
    table = head_table(kit, f)
    load = centred(kit, f, bits, table)
    near = f.add(src, src, 256)  # two bases, so that the offsets fit the range of ldur
    far = f.add(newg, src, 256)

    def entries(m):
        return load(near, 2 * bits * m - 256) if m < 12 else load(far, 2 * bits * m - 512)

    def advance():
        f.add(near, near, bits // 2)
        f.add(far, far, bits // 2)
    forward_head(f, table, out, entries, advance)


def z_ntt(kit, N, bits, tau, eta, **_):
    f = kit.function(f'z_ntt{N}', 'As for a mask, with the check of the norm.', public=True)
    out, _, scratch = f.args(3)
    bound = splat(f, 2 ** (bits - 1) - tau * eta)
    bad = f.movi(new.d2, 0)
    result = f.g()

    def check(x):
        for r in x:
            flag(f, bad, f.cmge(new.s4, f.abs(new.s4, r.s4).s4, bound.s4))
    stage_packed(kit, f, bits, check)
    verdict(f, bad, result)
    transform(kit, f, out, scratch)
    f.mov(f.returns(), result)


def small_ntt(kit, f, out, src, scratch):
    """The negated NTT of 256 signed bytes, each within 4."""
    zero = f.movi(new.d2, 0)

    def sixteen():
        x = f.ldr(new.q, Mem(src, step=16))
        negated = f.ssubl(new.h8, zero.b8, x.b8), f.ssubl2(new.h8, zero.b16, x.b16)
        return loaded(f, [r for h in negated for r in (f.sxtl(new.s4, h.h4), f.sxtl2(new.s4, h.h8))], 4)
    stage(f, scratch, sixteen, 1)
    transform(kit, f, out, scratch)


def ntt_small(kit):
    f = kit.function('ntt_small', f'The negated NTT of s, bounded by {HAT[1] / Q:.1f} q in absolute value.')
    small_ntt(kit, f, *f.args(3))


def verify_c(kit, N):
    f = kit.function(f'verify_c{N}', 'The negated NTT of c, followed by the address of the first tail.',
                     public=True)
    out, _, first, scratch, c = f.args(5)
    f.str(first, Mem(out, 1024))
    small_ntt(kit, f, out, c, scratch)


def prepare_t1(kit):
    f = kit.function('prepare_t1', f'The negated NTT of t1 2^13, bounded by {HAT[2] / Q:.1f} q in absolute '
                     'value.', public=True)
    out, src, scratch = f.args(3)
    fields = Fields(kit, f, 10, 13)
    mask = splat(f, 1023 << 13)

    def sixteen():
        x = []
        for j in range(4):
            t1 = f.and_(new.b16, fields.load(src, 5 * j, last=j == 3).b16, mask.b16)
            x.append(within(f, f.neg(new.s4, t1.s4), 1023 << 13))
        f.add(src, src, 20)
        return x
    stage(f, scratch, sixteen, 2)
    transform(kit, f, out, scratch)


# Rows: a sum of products, then the inverse NTT (Algorithm 42). It is computed as a cyclic transform with
# Cooley-Tukey butterflies, so many twiddle factors are 1. This leaves coefficient j multiplied by 256 ZETA^j,
# and a last multiplication, the twist, removes that factor.

def products(kit, n):
    f = kit.function(f'products{n}', f'The sum of {n} products of the polynomials from x7 and x8 on, the '
                     'last being at x9 and x10, to x6 + 64 (b3..b6) + 32 b2 +\n16 b1 with lanes (b0, b7). '
                     f'Sums are below 2^52 and their remainders below {REMAINDER / Q:.2f} q.', inner=True)
    out, a, b, *last = inner_args(f, 5)
    c = kit.vector(f, 'barrett', [Q, (2 ** (32 + CUT) + Q) // (2 * Q), 0, 0])
    q, inverse = c.s[0], c.s[1]  # inverse = round(2^(31 + CUT) / q)
    bases = [[f.add(p, p, 1024)] for p in (a, b)]  # ldp reaches 1024 bytes either way: two polynomials a base
    for some in bases:
        for _ in range(n // 2 - 1):
            some.append(f.add(newg, some[-1], 2048))
    s = f.v(8)  # sums in 64 bits: s[b7 + 2 b1 + 4 b2], lanes b0

    # sums and remainders yield after each few instructions, so that they can be interleaved; remainders has
    # read all of s at its first yield
    def sums():
        for i in range(n):
            if i < n - 1:
                left, right, at = bases[0][i // 2], bases[1][i // 2], 1024 * (i % 2 - 1)
                most = Q * max(HAT[:2])  # an entry of the matrix by a mask, z or s
            else:
                left, right, at = *last, 0
                most = max(most, HAT[2] * HAT[1])  # the same, or t1 by c
            low, high = (f.smlal, f.smlal2) if i else (f.smull, f.smull2)
            for b7 in 0, 1:
                us, vs = pair(f, left, at + 512 * b7), pair(f, right, at + 512 * b7)
                for b2 in 0, 1:
                    total = most + (bound_of(f, s[b7 + 4 * b2])[0] if i else 0)
                    low(s[b7 + 4 * b2].d2, us[b2].s2, vs[b2].s2)
                    high(s[b7 + 2 + 4 * b2].d2, us[b2].s4, vs[b2].s4)
                    for r in s[b7 + 4 * b2], s[b7 + 2 + 4 * b2]:
                        within(f, r, total, bits=53)
                yield
        for p in bases[0] + bases[1] + last:
            f.add(p, p, 32)

    def remainders():
        high = [f.rshrn(new.s2, s[2 * i].d2, CUT) for i in range(4)]  # round(s / 2^CUT)
        low = []  # s mod 2^32
        total = max(bound_of(f, r)[0] for r in s)
        for i in range(4):
            f.rshrn2(high[i].s4, s[2 * i + 1].d2, CUT)
            low.append(f.uzp1(new.s4, s[2 * i].s4, s[2 * i + 1].s4))
        for i in range(4):
            yield
            less_multiple(f, low[i], f.sqrdmulh(new.s4, high[i].s4, inverse), q, 1)
            within(f, low[i], Q / 2 + 2 ** (CUT - 1) + total * Q / 2 ** (CUT + 32))  # three roundings
            if i % 2:
                check_stored(f, low[i - 1:i + 1], REMAINDER)
                store_pair(f, low[i - 1], low[i], Mem(out, step=32))
            yield

    def emit(*streams):
        for _ in itertools.zip_longest(*streams):
            pass
    if kit.slow:  # the remainders of one iteration go between the sums of the next
        emit(sums())
        end = loop(f, 15)
        emit(remainders(), sums())
        end()
        emit(remainders())
    else:
        end = loop(f, 16)
        emit(sums())
        emit(remainders())
        end()


def row_head(kit, rounds):
    """An iteration takes one value of (b4, b5); x[i] has (b0..b3) = i and the lanes (b6, b7)."""
    f = kit.function('row_head', 'The layers on b0..b3, from x7 to x6 + 256 (b4, b5) + 64 (b2, b3) + 16 '
                     f'(b6, b7). Four doublings leave them below {DOUBLED / Q:.1f} q.', inner=True,
                     rounds=rounds)
    out, src = inner_args(f, 2)
    order = [0, 4, 2, 6, 1, 3, 5, 7]  # powers of the 16th root of unity; q takes the place of the first
    table = kit.table(f, 'cyclic', [Q, 0] + [x for k in order[1:] for x in shoup(root(-32 * k))])
    w = pair(f, table, 0) + pair(f, table, 32)
    q = w[0].s[0]
    end = loop(f, 4)
    x = {}
    for i in range(0, 16, 4):
        low, high = (loaded(f, pair(f, src, 8 * i + 512 * b6), REMAINDER) for b6 in (0, 1))
        for b1 in 0, 1:
            j = i + 2 * b1
            x[j], x[j + 1] = transposed(f, low[b1], high[b1], 's4')
            butterfly(f, x, j, j + 1, x[j + 1])

    def store(j):
        """Transposes four vectors, back to the lanes (b0, b1)."""
        check_stored(f, [x[j + n] for n in range(4)], DOUBLED)
        y = [op(new.s4, x[j + n].s4, x[j + n + 1].s4) for op in (f.trn1, f.trn2) for n in (0, 2)]
        y = [op(new.d2, y[n].d2, y[n + 1].d2) for op in (f.trn1, f.trn2) for n in (0, 2)]
        store_pair(f, y[0], y[1], Mem(out, 16 * j))
        store_pair(f, y[2], y[3], Mem(out, 16 * j + 32))
    for half in 2, 4, 8:
        for i in range(16):
            if i & half:
                continue
            k = order.index(i % half * 8 // half)
            butterfly(f, x, i, i + half, times(f, x[i + half], lanes(w, k), q, .2) if k else x[i + half])
            if half == 8 and i % 4 == 3:
                store(i - 3)
                store(i + 5)
    f.add(src, src, 128)
    f.add(out, out, 256)
    end()


def row_tail(kit, rounds):
    """An iteration takes one value of (b2, b3); x[m] has (b4..b7) = m."""
    f = kit.function('row_tail', 'The layers on b4..b7 and the twist, from x7 to x6 + 256 (b2, b3) + 16 '
                     f'(b4..b7). The results are bounded by {OUT / Q:.2f} q in absolute value.',
                     inner=True, rounds=rounds)
    out, src = inner_args(f, 2)
    factors = []
    for g in range(4):  # 31 pairs of vectors: 15 for the layers, 16 for the twist
        for half in 1, 2, 4, 8:
            for i in range(half):
                factors += columns(root(-(16 * i + 4 * g + lane) * 16 // half) for lane in range(4))
        for m in range(16):
            factors += columns(root(-(16 * m + 4 * g + lane)) * pow(256, -1, Q) for lane in range(4))
    table = kit.table(f, 'twist', factors)
    q = splat(f, Q).s4
    end = loop(f, 4)
    x = {}
    for m in 0, 1, 2, 3, 8, 9, 10, 11:
        x[m], x[m + 4] = loaded(f, pair(f, src, 256 * (m % 4) + 16 * (m // 4)), DOUBLED)
    for half in 1, 2, 4, 8:
        for k in range(half):
            w = load_columns(f, table, 32 * (half - 1 + k))
            for i in range(k, 16, 2 * half):
                butterfly(f, x, i, i + half, times(f, x[i + half], w, q, .55))
            if half < 8:
                continue
            for m in k, k + 8:
                x[m] = times(f, x[m], load_columns(f, table, 32 * (15 + m)), q, .55)
            if k % 2:
                for m in k - 1, k + 7:
                    check_stored(f, [x[m], x[m + 1]], OUT)
                    store_pair(f, x[m], x[m + 1], Mem(out, 16 * m))
    f.add(src, src, 64)
    f.add(out, out, 256)
    f.add(table, table, 31 * 32)
    end()


def row(kit, f, n, scratch, a, b, last=None, job=None):
    """Leaves -w at scratch and returns an argument for it. last: the addresses of the last term, if it does
    not follow the others. job: the addresses of the state, the block and the output of a permutation."""
    if job:  # calls take their arguments from x6 on
        state, out = f.mov(newg, job[0]), f.mov(newg, job[2])
        kit.call(f, 'job_begin', job[1], state, scratch)
    kit.call(f, f'products{n}', scratch, a, b, *(last or [(p, 1024 * (n - 1)) for p in (a, b)]))
    first, second = (scratch, 0), (scratch, 1024)
    if job:  # calls with a job preserve x0 to x3 only; the registers of a and b are free now
        state, out = f.mov(newg, state), f.mov(newg, out)
        first, second = (f.job.state, -ROOM), (f.job.state, 1024 - ROOM)
    kit.call(f, 'row_head', second, first, job=job)
    kit.call(f, 'row_tail', first, second, job=job)
    if job:
        kit.call(f, 'job_end', state, out)
    return first


def rows(kit, N, L, m, **_):
    f = kit.function(f'key_row{N}', 'A row of t, rounded and packed.')
    t1, t0, a, b, s2, scratch = f.args(6)
    row(kit, f, L, scratch, a, b)
    kit.call(f, 'key_end', t1, t0, s2, scratch)

    f = kit.function(f'verify_row{N}', 'A row of w, with c t1 as its last term.', public=True)
    w1, a, b, further, c, scratch = f.args(6)
    f.add(further, further, f.ldr(newg, Mem(c, 1024)))
    row(kit, f, L + 1, scratch, a, b, last=[further, c])
    kit.call(f, f'verify_end{m}', w1, scratch)

    for with_job in (False, True) if kit.slow else (False,):
        f = kit.function(f'commit_row{N}', 'A row of w, its high part packed and its low part kept.',
                         rounds=int(with_job))
        w1, low, a, b, scratch, *job = f.args(8 if with_job else 5)
        kit.call(f, f'commit_end{m}', w1, low, row(kit, f, L, scratch, a, b, job=job))


def reader(f, w):
    """Returns entries(), which loads the next 32 entries of the output of row, in index order."""
    def entries():
        x = [r for column in zip(*(pair(f, w, 256 * g) for g in range(4))) for r in column]
        f.add(w, w, 32)
        return x
    return entries


# Packing

class Packer:
    """Packs 32 numbers of bits bits, one to a word. join closes the gap inside each half of a vector and
    shifts the upper half up when it starts mid-byte. store gathers the bytes of eight such vectors using
    tbl. A byte straddling two halves is the OR of two lookups. for_join and for_store load the constants."""

    def __init__(self, kit, f, bits):
        assert bits % 2 == 0  # so all upper halves begin at the same bit of a byte, 0 or 4
        self.kit, self.f, self.bits = kit, f, bits

    def for_join(self):
        bits = self.bits
        self.up = self.kit.vector(self.f, f'up{bits}', [32 - bits, 0] * 2)
        self.down = self.kit.vector(self.f, f'down{bits}', [bits - 32, bits - 32 + 2 * bits % 8], 8)

    def for_store(self):
        half = 2 * self.bits  # bits in a half
        size = 2 * half  # bytes in all
        self.shared = half % 8 > 0
        first, second, self.parts = [], [], []
        for v in range(0, size, 16):
            owners = {k: [h for h in range(16) if h * half < 8 * k + 8 and 8 * k < (h + 1) * half]
                      for k in range(v, v + 16)}  # the halves that have bits in byte k
            start = owners[v][0] // 2
            stop = max(h for some in owners.values() for h in some) // 2 + 1
            assert stop - start <= 4  # registers of a tbl
            for index, n in (first, 0), (second, 1):
                index += [8 * (some[n] - 2 * start) + k - some[n] * half // 8 if len(some) > n else ZERO
                          for k, some in owners.items()]
            self.parts.append((start, stop, min(16, size - v)))
        self.table = self.kit.table(self.f, f'squeeze{half}', first + second if self.shared else first, 1)

    def join(self, to, x):
        x = self.f.ushl(new.s4, x.s4, self.up.s4)
        self.f.ushl(to.d2, x.d2, self.down.d2)

    def store(self, out, row):
        f = self.f
        for v, (start, stop, size) in enumerate(self.parts):
            source = [r.b16 for r in row[start:stop]]
            x = f.tbl(new.b16, source, f.ldr(new.q, Mem(self.table, 16 * v)).b16)
            if self.shared:
                index = f.ldr(new.q, Mem(self.table, 16 * (v + len(self.parts))))
                f.orr(x.b16, x.b16, f.tbl(new.b16, source, index.b16).b16)
            f.str({16: x.q, 8: x.d}[size], Mem(out, step=size))


def doubled(f, x, y, bits, shape='s4'):
    """The fields of two vectors as one vector of fields of twice the width: even + 2^bits odd. Bits above a
    field are discarded at even positions only."""
    even = f.uzp1(getattr(new, shape), getattr(x, shape), getattr(y, shape))
    odd = f.uzp2(getattr(new, shape), getattr(x, shape), getattr(y, shape))
    return f.sli(getattr(even, shape), getattr(odd, shape), bits)


def narrowed(f, x, upper=False):
    """The low bytes of the lower (or upper) halfwords of sixteen words."""
    pick = f.uzp2 if upper else f.uzp1
    return f.uzp1(new.b16, *(pick(new.h8, x[i].h8, x[i + 1].h8).b16 for i in (0, 2)))


def w1_packer(kit, f, m, out):
    """Returns pack(x, y), w1Encode of 32 bytes below m. For m = 16 the value 16 is packed as 0."""
    if m == 16:
        return lambda x, y: f.str(doubled(f, x, y, 4, 'b16').q, Mem(out, step=16))
    index = kit.vector(f, 'threes', [k for k in range(16) if k % 4 < 3] + [ZERO] * 4, 1)

    def pack(x, y):
        for r in x, y:
            f.sli(r.h8, f.ushr(new.h8, r.h8, 8).h8, 6)  # a + 2^8 b becomes a + 2^6 b
            f.sli(r.s4, f.ushr(new.s4, r.s4, 16).s4, 12)  # a + 2^16 b becomes a + 2^12 b
            f.str(f.tbl(new.b16, [r.b16], index.b16).q, Mem(out, step=12))  # 4 bytes too many
    return pack


# The ends of rows. They take -w within OUT. umin(x, x + q) brings x in (-q, q) into [0, q).

def key_end(kit):
    """Power2Round (Algorithm 35) and the packing of both parts."""
    f = kit.function('key_end', 'With t in [0, q): t1 = (t + 4095) >> 13, and 4096 - t0 = 4096 - t modulo '
                     '2^13. From -w at x9 and s2 at x8 to t1 at x6 and t0 at x7.', inner=True)
    t1, t0, s2, w = inner_args(f, 4)
    entries = reader(f, w)
    assert OUT + 4 < Q  # w + s2
    q, rounding, mask = splat(f, Q), splat(f, 4095), splat(f, 2 ** 26 - 1)
    pack1, pack0 = Packer(kit, f, 20), Packer(kit, f, 26)  # two fields to a word
    pack1.for_store()
    pack0.for_store()
    pack1.for_join()
    pack0.for_join()
    end = loop(f, 4)
    high, low = f.row(8), f.row(8)
    for j in 0, 1:
        minus_w, s = entries(), []
        for r in pair(f, s2, 32 * j):
            s += [f.sxtl(new.h8, r.b8), f.sxtl2(new.h8, r.b16)]
        for k in range(4):
            rounded = []
            for upper in 0, 1:
                t = f.neg(new.s4, widening(f, 'ssubw', minus_w[2 * k + upper], s[k], upper).s4)  # w + s2
                f.umin(t.s4, t.s4, f.add(new.s4, t.s4, q.s4).s4)
                rounded.append(f.add(new.s4, t.s4, rounding.s4))
            pack1.join(high[4 * j + k], doubled(f, *(f.ushr(new.s4, t.s4, 13) for t in rounded), 10))
            # The complement of t + 4095 is -4096 - t, which is 4096 - t modulo 2^13.
            pack0.join(low[4 * j + k], f.bic(new.b16, mask.b16, doubled(f, *rounded, 13).b16))
    pack1.store(t1, high)
    pack0.store(t0, low)
    f.add(s2, s2, 64)
    end()


def widening(f, op, x, y, upper):
    """x op the lower or the upper four halfwords of y."""
    if upper:
        return f.emit(op + '2', new.s4, x.s4, y.h8)
    return f.emit(op, new.s4, x.s4, y.h4)


def commit_end(kit, m):
    """Decompose (Algorithm 36) and w1Encode."""
    f = kit.function(f'commit_end{m}', 'With b = w + gamma2 modulo q in [0, q), r1 = floor((b - 1) / 2 '
                     'gamma2), or 0 for b = 0, and r0 + gamma2 = b - r1 2 gamma2:\nthe last interval needs '
                     'no case of its own. From -w at x8 to w1 at x6 and low at x7.', inner=True)
    w1, low, w = inner_args(f, 3)
    entries = reader(f, w)
    alpha = (Q - 1) // m  # 2 gamma2
    shift = (alpha >> 16).bit_length()  # alpha = 2^shift part, and part fits a halfword
    assert alpha % 2 ** shift == 0 and OUT + alpha // 2 < Q
    gamma, gamma_q = splat(f, alpha // 2), splat(f, alpha // 2 + Q)
    inverse, part = splat(f, reciprocal(alpha)), splat(f, alpha >> shift, 'h8')
    pack = w1_packer(kit, f, m, w1)
    end = loop(f, 8)
    minus_w, high = entries(), []
    for i in range(0, 8, 2):
        b = [f.umin(new.s4, f.sub(new.s4, gamma.s4, r.s4).s4, f.sub(new.s4, gamma_q.s4, r.s4).s4)
             for r in minus_w[i:i + 2]]
        # b inverse / 2^31: r1 in the upper halfword
        quotients = [f.sqdmulh(new.s4, r.s4, inverse.s4) for r in b]
        r1 = f.uzp2(new.h8, quotients[0].h8, quotients[1].h8)
        scaled = f.shl(new.h8, r1.h8, shift)
        f.umlsl(b[0].s4, scaled.h4, part.h4)
        f.umlsl2(b[1].s4, scaled.h8, part.h8)
        store_pair(f, b[0], b[1], Mem(low, step=32))
        high.append(r1)
    pack(*(f.uzp1(new.b16, high[i].b16, high[i + 1].b16) for i in (0, 2)))
    end()


def verify_end(kit, m):
    """UseHint (Algorithm 40) and w1Encode."""
    f = kit.function(f'verify_end{m}', 'With a = w modulo q, u = floor((a - 1) / gamma2) modulo 2m indexes '
                     'the half interval, and UseHint returns\n((u xor h) + 1) >> 1 modulo m. With b = -w '
                     'modulo q, u = 2m - 1 - floor((max(b, 1) - 1) / gamma2).\nFrom -w at x7 to w1 at x6, '
                     'which holds the hints on entry.', public=True, inner=True)
    w1, w = inner_args(f, 2)
    entries = reader(f, w)
    hints = f.row(2)
    f.ldp(hints[0].q, hints[1].q, Mem(w1))
    q, one = splat(f, Q), f.movi(new.b16, 1)
    inverse = splat(f, reciprocal((Q - 1) // (2 * m)))
    table = kit.table(f, 'bits', [k // 8 for k in range(16)] + [1 << k % 8 for k in range(16)], 1)
    byte, bit = pair(f, table, 0)  # of the hint for each of sixteen entries
    two, top, wrap = f.movi(new.b16, 2), f.movi(new.b16, 2 * m - 1), f.movi(new.b16, m)
    pack = w1_packer(kit, f, m, w1)
    end = loop(f, 8)
    x, high = entries(), []
    for r in x:
        f.umin(r.s4, r.s4, f.add(new.s4, r.s4, q.s4).s4)
        f.sqdmulh(r.s4, r.s4, inverse.s4)  # the quotient is in the upper halfword
    for i in 0, 4:
        u = f.sub(new.b16, top.b16, narrowed(f, x[i:i + 4], upper=True).b16)
        h = f.tbl(new.b16, [r.b16 for r in hints], byte.b16)
        h = f.cmtst(new.b16, h.b16, bit.b16)
        f.add(byte.b16, byte.b16, two.b16)
        h = f.ushr(new.b16, h.b16, 7)
        f.uhadd(u.b16, f.eor(new.b16, u.b16, h.b16).b16, one.b16)
        if m != 16:
            f.bic(u.b16, u.b16, f.cmeq(new.b16, u.b16, wrap.b16).b16)  # m becomes 0
        high.append(u)
    pack(*high)
    end()


# Products with the challenge: sums of tau shifted copies, read at the addresses that aim wrote

def windows(kit, eta):
    f = kit.function(f'windows{eta}', 'The packed numbers are p = eta - s. Of the five parts of 128 bytes, '
                     'the third and fourth are complements of the first two.')
    out, src, _ = f.args(3)
    top = f.movi(new.b16, 2 * eta)
    both = f.movi(new.b16, 17 * 2 * eta)  # 2 eta in both nibbles
    bad = f.movi(new.d2, 0)
    entries = unpack4(f, src) if eta == 4 else unpack3(kit, f, src)
    for i in range(8):
        p0, p1 = entries(i), entries(i + 8)  # entries j and j + 128
        flag(f, bad, f.cmhi(new.b16, f.umax(new.b16, p0.b16, p1.b16).b16, top.b16))
        n0 = f.sub(new.b16, top.b16, p0.b16)  # eta + s
        f.sli(p0.b16, p1.b16, 4)
        f.sli(p1.b16, n0.b16, 4)
        parts = [p0, p1, f.sub(new.b16, both.b16, p0.b16), f.sub(new.b16, both.b16, p1.b16), p0]
        for k, r in enumerate(parts):
            f.str(r.q, Mem(out, 128 * k + 16 * i))
    verdict(f, bad)


def unpack4(f, src):
    """Returns entries(i): sixteen fields of 4 bits from 16 i on, one to a byte."""
    mask = f.movi(new.b16, 15)
    nibbles = [(f.and_(new.b16, r.b16, mask.b16), f.ushr(new.b16, r.b16, 4))
               for i in range(4) for r in pair(f, src, 32 * i)]

    def entries(i):
        low, high = nibbles[i // 2]
        return (f.zip2 if i % 2 else f.zip1)(new.b16, low.b16, high.b16)
    return entries


def unpack3(kit, f, src):
    """The same for fields of 3 bits: eight of them lie in the three bytes from 3 h on."""
    packed = f.row(6)
    mask = f.movi(new.b16, 7)
    f.ld1([r.b16 for r in packed[:4]], Mem(src, step=64))
    f.ld1([r.b16 for r in packed[4:]], Mem(src))
    shifts = kit.vector(f, 'shifts3', [-(3 * j % 8) for j in range(8)], 2)
    # Groups h and h + 16 lie 48 bytes apart and share a row of the table.
    table = kit.table(f, 'index3', [3 * h % 16 + min(3 * j // 8 + k, 2)
                                    for h in range(16) for j in range(8) for k in (0, 1)], 1)

    def eight(h):
        source = packed[3 * h // 16:3 * h // 16 + 2]
        index = f.ldr(new.q, Mem(table, 16 * (h % 16)))
        x = f.tbl(new.b16, [r.b16 for r in source], index.b16)
        return f.ushl(new.h8, x.h8, shifts.h8)

    def entries(i):
        x = f.uzp1(new.b16, eight(2 * i).b16, eight(2 * i + 1).b16)
        return f.and_(new.b16, x.b16, mask.b16)
    return entries


def aim(kit, name, tau, shift):
    """aim for windows (shift 0), hint_c for tails of t0 (shift 1)."""
    f = kit.function(name, f'The addresses x2 + {1 << shift} times the offsets, eight at a time.',
                     public=True)
    out, offsets, first = f.args(3)
    base = f.dup(new.d2, first)
    end = loop(f, -(-tau // 8))
    x = f.ldr(new.q, Mem(offsets, step=16))
    for y in f.ushll(new.s4, x.h4, shift), f.ushll2(new.s4, x.h8, shift):
        store_pair(f, f.uaddw(new.d2, base.d2, y.s2), f.uaddw2(new.d2, base.d2, y.s4), Mem(out, step=32))
    end()


def terms(f, at, further, n):
    """Yields the 64 bytes of each of the next n terms, whose addresses are read from at."""
    for i in range(0, n, 2):
        count = min(2, n - i)
        for r in load_words(f, at, 0, count, step=8 * count):
            p = f.add(newg, r, further)
            yield pair(f, p, 0) + pair(f, p, 32)


def summed(f, shape, stream, n):
    """The sum of the next n terms."""
    total = next(stream)
    for _ in range(n - 1):
        x = next(stream)
        total = [f.add(getattr(new, shape), getattr(t, shape), getattr(v, shape)) for t, v in zip(total, x)]
    return total


def small_product(kit, N, tau, eta, **_):
    f = kit.function(f'small_product{N}', 'c s + beta + 1 in halfwords to x6, from the addresses at x7 and '
                     'the offset x8. An iteration makes 64 entries and those\n128 further on. The bytes are '
                     'summed modulo 256 and their upper nibbles separately. For eta = 2 three terms fit in '
                     'a nibble before\nthat; for eta = 4 a byte holds 25 terms, so there are two sums.',
                     inner=True)
    out, c, further = inner_args(f, 3)
    if eta == 2:
        group, parts, first, groups = 3, 1, 0, 1  # terms of a group; sums; groups before the loop and in it
    else:
        group, parts, first, groups = 1, 2, 1, 8
    turns = (tau // group - first) // groups
    assert (first + turns * groups) * group == tau and 2 * eta * group < 16
    most = group * (-(-first // parts) + turns * -(-groups // parts))  # terms of the first sum (take)
    assert 2 * eta * most + 1 < 256
    end_half = loop(f, 2)
    at = f.mov(newg, c)
    sums = []  # of bytes and of upper nibbles; the first begins with 1 in both nibbles
    for start in (1, 0)[:parts]:
        sums.append([[f.movi(new.b16, n * start) for _ in range(4)] for n in (17, 1)])

    def take(n):
        stream = terms(f, at, further, n * group)
        for i in range(n):
            whole, upper = sums[i % parts]
            for w, u, x in zip(whole, upper, summed(f, 'b16', stream, group)):
                f.add(w.b16, w.b16, x.b16)
                f.usra(u.b16, x.b16, 4)
    take(first)
    end = loop(f, turns)
    take(groups)
    end()
    entries = []  # for each part: the sums of lower nibbles, then of upper nibbles
    for whole, upper in sums:
        lower = [f.sub(new.b16, w.b16, f.shl(new.b16, u.b16, 4).b16) for w, u in zip(whole, upper)]
        entries.append(lower + upper)
    low, high = (f.uxtl, f.uxtl2) if parts == 1 else (f.uaddl, f.uaddl2)
    for i in range(8):
        x = low(new.h8, *(e[i].b8 for e in entries))
        y = high(new.h8, *(e[i].b16 for e in entries))
        store_pair(f, x, y, Mem(out, 256 * (i // 4) + 32 * (i % 4)))
    f.add(out, out, 128)
    f.add(further, further, 64)
    end_half()


def r0(kit, N, tau, eta, m, **_):
    f = kit.function(f'r0_{N}', 'low becomes low - c s2 - beta - 1, which has to lie in '
                     '[0, 2 (gamma2 - beta) - 2].')
    low, c, further, scratch = f.args(4)
    kit.call(f, f'small_product{N}', scratch, c, further)
    limit = splat(f, (Q - 1) // m - 2 * tau * eta - 2)
    bad = f.movi(new.d2, 0)
    end = loop(f, 16)
    cs = pair(f, scratch, 0)
    for i in 0, 1:
        x = [widening(f, 'usubw', r, cs[i], upper) for upper, r in enumerate(pair(f, low, 32 * i))]
        store_pair(f, x[0], x[1], Mem(low, 32 * i))
        flag(f, bad, f.orr(new.b16, *(f.cmhi(new.s4, r.s4, limit.s4).b16 for r in x)))
    f.add(low, low, 64)
    f.add(scratch, scratch, 32)
    end()
    verdict(f, bad)


def z(kit, N, tau, eta, bits, **_):
    """The field of z is gamma1 - z = v - c s1, with v the field of the mask."""
    f = kit.function(f'z_{N}', 'With v the packed number, v - c s1 - beta - 1 has to lie in '
                     '[0, 2 gamma1 - 2 beta - 2].')
    out, mask, c, further, scratch = f.args(5)
    kit.call(f, f'small_product{N}', scratch, c, further)
    beta = tau * eta
    bad = f.movi(new.d2, 0)
    fields = Fields(kit, f, bits, 32 - bits)
    limit, back = splat(f, 2 ** bits - 2 * beta - 2), splat(f, beta + 1)
    pack = Packer(kit, f, bits)
    pack.for_join()
    pack.for_store()
    end = loop(f, 8)
    row = f.row(8)
    cs = pair(f, scratch, 0) + pair(f, scratch, 32)
    for j in range(8):
        v = f.ushr(new.s4, fields.load(mask, bits // 2 * j).s4, 32 - bits)
        x = widening(f, 'usubw', v, cs[j // 2], j % 2)
        flag(f, bad, f.cmhi(new.s4, x.s4, limit.s4))
        pack.join(row[j], f.add(new.s4, x.s4, back.s4))
    pack.store(out, row)
    f.add(mask, mask, 4 * bits)
    f.add(scratch, scratch, 64)
    end()
    verdict(f, bad)


def prepare_t0(kit):
    f = kit.function('prepare_t0', '-t0, t0, -t0 in 16-bit halfwords. The packed numbers are 4096 - t0.')
    out, src, _ = f.args(3)
    index = [min(13 * j // 8 + k, 12) for j in range(8) for k in range(4)]  # eight fields in 13 bytes
    right = [b for j in range(8) for b in (-(13 * j % 8), 0, 0, 0)]
    table = kit.table(f, 'fields13', index + [i + 3 for i in index] + right, 1)
    early, late, shifts = (pair(f, table, 32 * i) for i in range(3))
    mask, half = splat(f, 8191, 'h8'), splat(f, 4096, 'h8')
    far = f.add(newg, out, 1024)
    end = loop(f, 8)
    x = []
    for i in range(4):
        last = i == 3  # this load starts three bytes early, so as to end with the 52 bytes
        r = f.ldur(new.q, Mem(src, 13 * i - (3 if last else 0)))
        words = [f.ushl(new.s4, f.tbl(new.b16, [r.b16], k.b16).s4, s.s4)
                 for k, s in zip(late if last else early, shifts)]
        x.append(f.and_(new.b16, f.uzp1(new.h8, words[0].h8, words[1].h8).b16, mask.b16))
    for i in 0, 2:
        minus = [f.sub(new.h8, r.h8, half.h8) for r in x[i:i + 2]]
        plus = [f.sub(new.h8, half.h8, r.h8) for r in x[i:i + 2]]
        for base, at, y in (out, 0, minus), (out, 512, plus), (far, 0, minus):
            store_pair(f, y[0], y[1], Mem(base, at + 16 * i))
    for p, n in (src, 52), (out, 64), (far, 64):
        f.add(p, p, n)
    end()


def hint(kit, N, tau, eta, m, **_):
    """MakeHint in the form that machine_dsa.h derives, with its x; an iteration makes 32 hints."""
    f = kit.function(f'hint{N}', 'e = gamma2 - x is summed in 32-bit words, from sums of seven terms in '
                     'halfwords. The hint is 1 if e, unsigned, exceeds\n2 gamma2, less 1 where w1 is not 0.')
    bits, low, w1, further, c, _ = f.args(6)
    gamma, width = (Q - 1) // (2 * m), (m - 1).bit_length()
    can_reach = tau * 2 ** 12 >= gamma  # whether |c t0| < gamma2 needs a test
    base = splat(f, 2 * gamma - tau * eta - 1)
    ones, bad = f.movi(new.d2, 0), f.movi(new.d2, 0)
    index = [width * j // 8 + k for j in range(32) for k in (0, 1)]  # two bytes that hold field j of w1
    select = [b for j in range(8) for b in ((2 ** width - 1) << width * j % 8).to_bytes(2, 'little')]
    weights = [1 << k % 8 for k in range(16)]
    table = kit.table(f, f'nonzero{width}', index + select + weights, 1)
    end = loop(f, 8)

    def start():
        """gamma2 less the low part that r0 has accepted."""
        return [f.sub(new.s4, base.s4, r.s4) for i in range(4) for r in pair(f, low, 32 * i)]
    e = start()
    at = f.mov(newg, c)

    def take(n):
        for i, s in enumerate(summed(f, 'h8', terms(f, at, further, n), n)):  # 7 * 2^12 < 2^15
            f.ssubw(e[2 * i].s4, e[2 * i].s4, s.h4)
            f.ssubw2(e[2 * i + 1].s4, e[2 * i + 1].s4, s.h8)
    end_groups = loop(f, tau // 7)
    take(7)
    end_groups()
    if tau % 7:
        take(tau % 7)
    if can_reach:
        limit = splat(f, gamma)
        for r, s in zip(e, start()):
            ct0 = f.sub(new.s4, s.s4, r.s4)
            flag(f, bad, f.cmge(new.s4, f.abs(new.s4, ct0.s4).s4, limit.s4))
    packed = f.row(2)
    field, weight = pair(f, table, 64)
    limit = splat(f, 2 * gamma)
    f.ldr(packed[0].q, Mem(w1))
    if width == 6:
        f.ldr(packed[1].d, Mem(w1, 16))
    else:
        packed = packed[:1]
    for i, index in enumerate(pair(f, table, 0) + pair(f, table, 32)):
        x = f.tbl(new.b16, [r.b16 for r in packed], index.b16)
        nonzero = f.cmtst(new.h8, x.h8, field.h8)  # -1 where w1 is not 0
        for upper in 0, 1:
            r = e[2 * i + upper]
            f.cmhi(r.s4, r.s4, widening(f, 'saddw', limit, nonzero, upper).s4)
    h = [narrowed(f, e[:4]), narrowed(f, e[4:])]  # bytes of 0 or -1
    f.sub(ones.b16, f.sub(new.b16, ones.b16, h[0].b16).b16, h[1].b16)
    x = f.addp(new.b16, *(f.and_(new.b16, r.b16, weight.b16).b16 for r in h))
    for _ in 0, 1:  # three pairwise sums gather eight bits in a byte
        x = f.addp(new.b16, x.b16, x.b16)
    f.str(x.s, Mem(bits, step=4))
    for p, n in (low, 128), (w1, 4 * width), (further, 64):
        f.add(p, p, n)
    end()
    count = f.umov(f.returns().w, f.uaddlv(new.h, ones.b16).h[0])
    if can_reach:
        verdict(f, bad, low)
        f.orr(count, count, low, 'lsl #10')


def ring(kit):
    """NTTs and rows. The 24 rounds of a job go to two loops of four iterations."""
    assert 4 * sum(FORWARD) == 4 * sum(INVERSE) == len(RC)
    if kit.slow:
        job_ends(kit)
    for make in key_end, plain_head, ntt_small, prepare_t1:
        make(kit)
    for make, rounds in (forward_tail, FORWARD[1]), (row_head, INVERSE[0]), (row_tail, INVERSE[1]):
        make(kit, 0)
        if kit.slow:
            make(kit, rounds)
    for n in range(4, 9):
        products(kit, n)
    for m, bits in (44, 18), (16, 20):
        commit_end(kit, m)
        verify_end(kit, m)
        mask_ntt(kit, bits, 0)
        if kit.slow:
            mask_ntt(kit, bits, FORWARD[0])
    for N, p in SETS.items():
        z_ntt(kit, N, **p)
        rows(kit, N, **p)
        verify_c(kit, N)
    return kit.file


def files():
    yield ring(Kit('neon', 'neon', slow=True))
    yield ring(Kit('wide', 'wide', slow=False))
    kit = Kit('windows', 'neon', slow=True)
    windows(kit, 2)
    windows(kit, 4)
    prepare_t0(kit)
    for N, p in SETS.items():
        aim(kit, f'aim{N}', p['tau'], 0)
        aim(kit, f'hint_c{N}', p['tau'], 1)
        for make in small_product, r0, z, hint:
            make(kit, N, **p)
    yield kit.file
