"""Virtual registers, dependencies, register allocation and the assembly text of a function.

A routine is written as calls on a Function: f.vpaddw(d, a, b), result first on both architectures. Registers
are made by f.v(), f.g() and f.k(), or by passing new as the result. x86.py and a64.py record what each
instruction reads and writes. finish() brings a function from the order in which it was written to text:

    split      gives each value of an overwritten register a register of its own
    waits      lists what each instruction depends on
    arrange    chooses an order for each block that respects waits
    allocate   numbers the registers from their live ranges (live, spans); check_registers checks them
    idle       drops instructions that have no effect

A block uses the first of these orders that applies. The choice affects only speed.

    plain      as written, for every block, with PLAIN=1 in the environment: the text to read first
    found      from a timed search, in orders/ under the digest of the block; checked against waits
    ordered    as written, if the block is marked ordered or reach is 0 (Keccak loops, entry and exit code)
    packed     for routines that use nearly all vector registers, where eager is set (schedule.py)
    listed     list scheduling (schedule.py; kem_a64.py takes that of stages_a64.py)

The author of a routine is responsible for three things. Flags pass only within together() or to the branch
that ends a block (check_flags). A call lists the registers that it reads and changes (check_reads,
check_calls). Memory under different base registers is taken to be disjoint unless the operands name the same
region (addresses.py); a barrier like lfence needs a dedicated block or ordered code. Code that moves
instructions before finish() (staged in stages_a64.py, weave in lone_a64.py, the rounds in rounds_a64.py)
answers for their order itself.
"""
import contextlib
import functools
import glob
import hashlib
import os
import sys
import types

import schedule

HERE = os.path.dirname(os.path.abspath(__file__))
PLAIN = bool(os.environ.get('PLAIN'))  # every block in the order in which it is written
LISTED = PLAIN or bool(os.environ.get('LISTED'))  # no orders from orders/


class Reg:
    """kind is g (general), v (vector) or k (mask). number, if given, fixes the register. among restricts the
    numbers allowed; row lists registers that get consecutive numbers; whole is explained at split."""

    def __init__(self, kind, number=None, among=None, name=None):
        self.kind, self.number, self.among, self.name = kind, number, among, name
        self.fixed = number is not None
        self.row = None
        self.whole = self
        self.writer = None  # the last instruction written down that changes it

    def __getattr__(self, shape):  # r.y, r.h8, r.w: the register at another width or arrangement
        if shape.startswith('__'):
            raise AttributeError(shape)
        return View(self, shape)


class View:
    def __init__(self, reg, shape, lane=None):
        self.reg, self.shape, self.lane = reg, shape, lane

    def __getitem__(self, lane):  # r.h[3]
        return View(self.reg, self.shape, lane)


class New:
    """Requests a fresh register as the result: new (vector), new.h8, newg (general), newk (mask)."""

    def __init__(self, kind, shape=None):
        self.kind, self.shape = kind, shape

    def __getattr__(self, shape):
        return New(self.kind, shape)


new, newg, newk = New('v'), New('g'), New('k')


class Mem:
    """size bytes at base + index * scale + offset; base is a register or the label of a constant. step moves
    the base after the access (AArch64); spread repeats one element in all lanes (x86)."""

    def __init__(self, base, offset=0, size=None, index=None, scale=1, region=None, step=None, spread=False):
        self.base, self.offset, self.size, self.index, self.scale = base, offset, size, index, scale
        self.region, self.step, self.spread = region, step, spread

    def __add__(self, n):
        return Mem(self.base, self.offset + n, self.size, self.index, self.scale, self.region, self.step,
                   self.spread)

    def sized(self, size, spread=False):
        return Mem(self.base, self.offset, size, self.index, self.scale, self.region, self.step, spread)


class Ins:
    """An instruction. The machine's effects() fills in writes, reads, load and store. Options: mask and zero
    (AVX-512), reads and writes (registers that the text does not name), unset (see emit), target (of a
    branch)."""

    def __init__(self, op, args, **options):
        self.op, self.args, self.options = op, args, options
        self.writes, self.reads, self.load, self.store = [], [], None, None
        self.notes = []     # comments printed before it
        self.then = []      # instructions that stay directly after it; with them it is a group
        self.origin = None  # the line of the generator that wrote it

    def all(self):
        return [self] + self.then

    def named(self):
        """The registers in its text."""
        return regs_in(self.args + [self.options.get('mask')])


def flat(groups):
    return [ins for group in groups for ins in group.all()]


def reg_of(a):
    return a.reg if isinstance(a, View) else a


def regs_in(a):
    """The registers that an operand names."""
    if isinstance(a, (list, tuple)):
        return [r for b in a for r in regs_in(b)]
    if isinstance(a, Mem):
        return [r for r in (a.base, a.index, a.step) if isinstance(r, Reg)]
    a = reg_of(a)
    return [a] if isinstance(a, Reg) else []


def renamed(a, names):
    """The operand with its registers replaced. Addresses are left as they are."""
    if isinstance(a, (list, tuple)):
        return [renamed(b, names) for b in a]
    if isinstance(a, View):
        return View(names.get(a.reg, a.reg), a.shape, a.lane)
    return names.get(a, a) if isinstance(a, Reg) else a


def caller():
    """File, line and function of the nearest caller outside this file, after the function that called it."""
    frames, frame = [], sys._getframe(1)
    while frame and len(frames) < 2:
        if frame.f_code.co_filename != __file__ and not frame.f_code.co_name.startswith('<'):
            frames.append(frame)
        frame = frame.f_back
    path = ' > '.join(f.f_code.co_name for f in reversed(frames))
    return f'{os.path.basename(frames[0].f_code.co_filename)}:{frames[0].f_lineno} {path}'


class Block:
    """Straight-line code. end holds the branch, with the instructions that set its flags."""

    def __init__(self, label, align=None):
        self.label, self.align = label, align
        self.code, self.end = [], []
        self.ordered = False  # whether code is in its final order

    def sequence(self, order=None):
        """All instructions, with the groups of code in the given order."""
        code = self.code if order is None else [self.code[k] for k in order]
        return flat(code + self.end)


class NoRegister(Exception):
    pass


class Function:
    """machine supplies effects(ins), cost(ins), text(ins), the register pools and the calling convention.
    public: handles public data only. local: not visible to C. inner: local, with no stack frame."""

    def __init__(self, machine, name, doc='', public=False, inner=False, local=False):
        self.machine, self.name, self.doc, self.public = machine, name, doc, public
        self.inner, self.local = inner, inner or local
        self.blocks = [Block(None)]
        self.notes = []      # for the next instruction
        self.glue = None     # within together(): empty, then the first instruction of the group
        self.count = 0       # of fresh registers
        self.physical = {}   # the fixed registers by kind and number
        self.result = []     # registers that are live at the return
        self.restored = []   # registers that it changes and changes back
        self.arity = 0       # the number of arguments
        self.own_convention = False  # a global symbol that only assembly calls
        self.parted = False  # whether split has run
        self.reach, self.eager, self.spare = machine.reach, None, 0  # see schedule.py

    # Registers

    def fresh(self, kind, among=None):
        self.count += 1
        return Reg(kind, among=among and list(among), name=f'{kind}{self.count}')

    def v(self, n=None, among=None):
        return self.fresh('v', among) if n is None else [self.fresh('v', among) for _ in range(n)]

    def g(self, n=None, among=None):
        return self.fresh('g', among) if n is None else [self.fresh('g', among) for _ in range(n)]

    def k(self):
        return self.fresh('k')

    def row(self, n, among=None):
        """n vector registers with consecutive numbers, for tbl, ld2 and the like."""
        regs = self.v(n, among)
        for r in regs:
            r.row = regs
        return regs

    def named(self, kind, number):
        return self.physical.setdefault((kind, number), Reg(kind, number, name=f'{kind}={number}'))

    def args(self, n):
        self.arity = max(self.arity, n)
        return [self.named('g', number) for number in self.machine.arguments[:n]]

    def returns(self):
        """The register that holds the function's return value."""
        self.result = [self.named('g', self.machine.value)]
        return self.result[0]

    # Code

    def __getattr__(self, op):  # f.and_(...) is the instruction and
        if op.startswith('__'):
            raise AttributeError(op)
        return lambda *args, **options: self.emit(op.rstrip('_'), *args, **options)

    def emit(self, op, *args, **options):
        """Appends an instruction and returns the register of its first operand."""
        args = list(args)
        is_new = bool(args) and isinstance(args[0], New)
        if is_new:
            r = self.fresh(args[0].kind, options.pop('among', None))
            args[0] = View(r, args[0].shape) if args[0].shape else r
        ins = Ins(op, args, **options)
        ins.origin = caller() if PLAIN else None
        self.machine.effects(ins)
        assert not is_new or {'mask', 'unset'} & set(options) or reg_of(args[0]) not in ins.reads, op
        if is_new or options.get('unset'):  # the old contents of the result do not matter
            ins.reads = [r for r in ins.reads if r not in regs_in(args[0])]
        ins.reads += options.get('reads', [])
        ins.writes += options.get('writes', [])
        for r in ins.writes:
            r.writer = ins
        ins.notes, self.notes = self.notes, []
        if self.glue:
            self.glue[0].then.append(ins)
        else:
            if self.glue is not None:
                self.glue.append(ins)
            self.blocks[-1].code.append(ins)
        return reg_of(args[0]) if args and not isinstance(args[0], (list, tuple)) else None

    def note(self, text):
        self.notes.append(text)

    @contextlib.contextmanager
    def together(self):
        """with f.together(): the instructions stay adjacent so that flags can pass between them."""
        self.glue = []
        yield
        self.glue = None

    def label(self, name, align=None):
        self.blocks.append(Block(name, align))

    def branch(self, op, *args, after=1):
        """Ends the block. The last argument is a label. The final groups before the branch, as many as after
        says, set its flags and remain at the end."""
        block = self.blocks[-1]
        ins = Ins(op, list(args[:-1]) + [f'L{self.name}_{args[-1]}'], target=args[-1])
        ins.origin = caller() if PLAIN else None
        self.machine.effects(ins)
        cut = len(block.code) - after
        block.code, block.end = block.code[:cut], block.code[cut:] + [ins]
        self.blocks.append(Block(None))

    def call(self, inner, reads):
        """Calls an inner function. Arguments and results are in fixed registers. Anything it writes is
        clobbered."""
        self.fence()
        clobbered = [self.named(*r) for r in sorted(inner.written() | self.machine.link)]
        self.emit(self.machine.call, inner.name, reads=reads, writes=clobbered)
        self.fence()

    def fence(self):
        """No instruction is moved across this point."""
        self.blocks.append(Block(None))

    # Dependencies

    def split(self):
        """When a block overwrites a register, the new value gets a new register, a part of the original (its
        whole). Parts share one number unless a search has found a better assignment. The last value keeps the
        original if it is read after the block."""
        code = [b.sequence() for b in self.blocks]
        stay = set()  # implicit operands, addresses and members of register lists
        for ins in (i for c in code for i in c):
            stay.update(ins.options.get('reads', []), ins.options.get('writes', []))
            rows = [a for a in ins.args if isinstance(a, list) and len(a) > 1]
            stay.update(regs_in(rows + [a for a in ins.args if isinstance(a, Mem)]))
        for block, live_out in zip(self.blocks, self.live(code)):
            body = flat(block.code)
            needed = live_out.union(*(i.reads for i in flat(block.end)))
            starts = [[r for r in self.overwritten(i) if r not in stay] for i in body]
            last = {r: n for n, regs in enumerate(starts) for r in regs}
            now = {}  # the current part of each register
            for n, (ins, regs) in enumerate(zip(body, starts)):
                before = dict(now)
                for r in regs:
                    now[r] = r if r in needed and last[r] == n else self.fresh(r.kind, r.among)
                    now[r].whole = r
                    if r not in ins.reads:
                        before[r] = now[r]
                ins.args = [renamed(a, before if k else now) for k, a in enumerate(ins.args)]
                ins.reads, ins.writes = renamed(ins.reads, before), renamed(ins.writes, now)
                if 'mask' in ins.options:
                    ins.options['mask'] = renamed(ins.options['mask'], before)

    def overwritten(self, ins):
        """The registers in which ins starts a new value: it does not read them, or reads them only as another
        operand, as in add x, x, y on AArch64. The probe has a new register as its result to tell."""
        regs = [r for r in ins.writes if not r.row and self.machine.movable(r)]
        if not ins.args:
            return [r for r in regs if r not in ins.reads]
        result = renamed(ins.args[0], {r: Reg(r.kind) for r in ins.writes})
        probe = Ins(ins.op, [result] + ins.args[1:], **ins.options)
        self.machine.effects(probe)
        return [r for r in regs
                if r not in ins.reads or r in regs_in(ins.args[0]) and probe.writes[0] not in probe.reads]

    def waits(self, code, whole=False):
        """Per group, the earlier groups it must follow: {index: whether it uses that one's result}. With
        whole, the parts of a register count as one register."""
        writer, readers, version, accesses, out = {}, {}, {}, {}, []
        for i, group in enumerate(code):
            wait = {}
            for ins in group.all():
                reads = [r.whole if whole else r for r in ins.reads]
                writes = [r.whole if whole else r for r in ins.writes]
                for r in reads:  # read after write
                    if r in writer:
                        wait[writer[r]] = True
                    readers.setdefault(r, []).append(i)
                for m, stores in (ins.load, False), (ins.store, True):
                    if m is None or isinstance(m.base, str):  # constants are never written
                        continue
                    # Offsets can be compared only between uses of the same value of the same base.
                    origin = None if m.index else (m.base, version.get(m.base, 0))
                    access = i, origin, m.offset, m.offset + m.size
                    loaded, stored = accesses.setdefault(m.region or m.base, ([], []))
                    for j in overlapping(access, stored):
                        wait[j] = wait.get(j, False) or not stores
                    if stores:
                        for j in overlapping(access, loaded):
                            wait.setdefault(j, False)
                    (stored if stores else loaded).append(access)
                for r in writes:  # write after read, write after write
                    version[r] = version.get(r, 0) + 1
                    for j in readers.get(r, []) + ([writer[r]] if r in writer else []):
                        wait.setdefault(j, False)
                    writer[r], readers[r] = i, []
            wait.pop(i, None)
            out.append(wait)
        return out

    def check_flags(self):
        """Each flag that an instruction reads is set before it in its group or in the end of its block."""
        for block in self.blocks:
            for run in [group.all() for group in block.code] + [flat(block.end)]:
                have = set()
                for ins in run:
                    assert self.machine.reads_flags(ins) <= have, f'{self.name}: flags for {ins.op}'
                    have |= self.machine.sets_flags(ins)

    listed, packed = schedule.listed, schedule.packed

    # Register numbers

    def live(self, code, result=None):
        """For each block the registers live at its end. code has the instructions of each block."""
        at = {b.label: n for n, b in enumerate(self.blocks)}
        live_in = [set() for _ in code] + [set(self.result if result is None else result)]
        live_out = [None] * len(code)
        changed = True
        while changed:
            changed = False
            for n, b in reversed(list(enumerate(self.blocks))):
                live = set() if b.end and self.machine.jumps(b.end[-1]) else live_in[n + 1]
                if b.end:
                    live = live | live_in[at[b.end[-1].options['target']]]
                live_out[n] = live
                for ins in reversed(code[n]):
                    live = (live - set(ins.writes)) | set(ins.reads)
                if live != live_in[n]:
                    live_in[n], changed = live, True
        return live_out

    def spans(self, orders):
        """For each register the ranges of positions, ends included, in which it holds a value. An instruction
        has two positions: it reads at the first and writes at the second."""
        code = [b.sequence(o) for b, o in zip(self.blocks, orders)]
        live_out = self.live(code)
        spans, place = {}, 2 * sum(map(len, code)) + 2
        for n in reversed(range(len(code))):
            until = {r: place for r in live_out[n]}
            for ins in reversed(code[n]):
                place -= 2
                for r in set(ins.writes):
                    spans.setdefault(r, []).append((place + 1, until.pop(r, place + 1)))
                for r in ins.reads:
                    until.setdefault(r, place)
            for r, end in until.items():
                spans.setdefault(r, []).append((place - 1, end))
        return spans

    def allocate(self, orders, given={}):
        """Numbers the fixed registers first, then those in given (from a search), then the others in order of
        first appearance."""
        parts, spans = self.spans(orders), {}
        for r, span in parts.items():
            spans.setdefault(r if r in given else r.whole, []).extend(span)
        places = {r: positions(span) for r, span in spans.items()}
        taken, number, last = {}, {}, {}

        def fits(row, first):
            return all(n in self.allowed(r) and given.get(r, n) == n
                       and not places.get(r, 0) & taken.get((r.kind, n), 0) for n, r in enumerate(row, first))

        def turn(r):
            return not r.fixed, r not in given, min(spans[r]), r.name
        for r in sorted(spans, key=turn):
            if r in number:
                continue
            row = r.row or [r]
            if r.fixed:
                first = r.number
            else:
                choice = [given[r] - row.index(r)] if r in given else self.machine.choice(row[0], last)
                first = next((n for n in choice if fits(row, n)), None)
                if first is None:
                    raise NoRegister(f'{self.name}: no register for {r.name}')
            for n, q in enumerate(row, first):
                number[q] = n
                taken[q.kind, n] = taken.get((q.kind, n), 0) | places.get(q, 0)
                last[q.kind, n] = places.get(q, 0).bit_length()
        number = {**{r: number[r.whole] for r in parts if r not in number}, **number}
        self.check_registers(parts, number)
        return number

    def allowed(self, r):
        return (r.among or self.machine.pool[r.kind]) + [r.whole.number]

    def check_registers(self, spans, number):
        """No two registers with the same number hold a value at the same position."""
        taken = {}
        for r, span in spans.items():
            key = r.kind, number[r]
            assert not positions(span) & taken.get(key, 0), f'{self.name}: two values in {key}'
            taken[key] = taken.get(key, 0) | positions(span)

    # Order

    def identity(self, block):
        """The digest of a block's position, operations and registers, under which orders/ holds it. Also the
        registers without a number, in order of first appearance."""
        code = flat(block.code)
        regs = list(dict.fromkeys(r for i in code for r in i.named() if not r.fixed))
        name = {r: f'{r.kind}{n}' for n, r in enumerate(regs)}
        text = [' '.join([i.op] + [name.get(r, r.name) for r in i.named()]) for i in code]
        n = self.blocks.index(block)
        labelled = max(k for k in range(n + 1) if k == 0 or self.blocks[k].label)
        position = f'{self.name} {self.blocks[labelled].label} {n - labelled}'
        return hashlib.sha256('\n'.join([position] + text).encode()).hexdigest()[:16], regs

    def found(self):
        """The orders from orders/ by block, checked against waits, and their register numbers."""
        orders, given, known = {}, {}, searched()
        for b in self.blocks:
            b.waits = self.waits(b.code)
            digest, regs = self.identity(b)
            if digest in known:
                numbers, orders[b] = known[digest]
                assert sorted(orders[b]) == list(range(len(b.code))), self.name
                place = {i: p for p, i in enumerate(orders[b])}
                assert all(place[j] < place[i] for i, wait in enumerate(b.waits) for j in wait), self.name
                given.update(zip(regs, numbers, strict=True))
                used.add(digest)
        return orders, given

    def arrange(self):
        """The order of each block and the register numbers. Instructions move less if registers run out."""
        if not self.parted:
            self.check_flags()
            self.split()
            self.parted = True
        found, given = self.found()
        if self.eager is not None and not PLAIN:
            live_out = self.live([b.sequence() for b in self.blocks])
            needed = [live | {r for i in b.end for r in i.reads} for b, live in zip(self.blocks, live_out)]
            for self.spare in range(3):
                orders = [found.get(b) or self.packed(b, live) for b, live in zip(self.blocks, needed)]
                with contextlib.suppress(NoRegister):
                    return orders, self.allocate(orders, given)
        for reach in [] if PLAIN else [r for r in (self.reach, 48, 24, 12, 6) if r <= self.reach]:
            orders = [found.get(b) or self.listed(b, reach) for b in self.blocks]
            with contextlib.suppress(NoRegister):
                return orders, self.allocate(orders, given)
        orders = [found.get(b) or list(range(len(b.code))) for b in self.blocks]
        return orders, self.allocate(orders, given)

    @functools.cached_property
    def arranged(self):
        return self.arrange()

    @functools.cached_property
    def idle(self):
        """An instruction is left out if nothing reads its results or if it moves a register to itself.
        Groups, ends of blocks, stores and calls are kept, as is anything that sets a fixed register from
        nothing."""
        orders, number = self.arranged
        code = [b.sequence(o) for b, o in zip(self.blocks, orders)]
        idle = set()
        for block, sequence, live in zip(self.blocks, code, self.live(code)):
            for ins in reversed(sequence):
                alone = ins in block.code and not (ins.then or ins.store or ins.options.get('writes'))
                sets_fixed = ins.writes and ins.writes[0].whole.fixed and not ins.reads
                unread = ins.writes and not live & set(ins.writes) and not sets_fixed
                if alone and (unread or moves_to_itself(ins, number)):
                    idle.add(ins)
                else:
                    live = (live - set(ins.writes)) | set(ins.reads)
        return idle

    def written(self):
        number = self.arranged[1]
        return {(r.kind, number[r]) for b in self.blocks for i in b.sequence() if i not in self.idle
                for r in i.writes}

    # Text

    def line(self, ins, number):
        text = '  ' + self.machine.text(ins, number.__getitem__)
        return f'{text:56} /* {ins.origin} */' if ins.origin else text

    def finish(self):
        orders, number = self.arranged
        enter, leave = self.machine.frame(set() if self.inner else self.written(),
                                          {(r.kind, r.number) for r in self.result})
        last = self.blocks[-1].code
        if last and self.machine.jumps(last[-1]):  # goes on in another function
            assert not enter and len(last) == 1, self.name
            leave = []
        lines = [f'FASTP_TEXT {self.name}']
        doc = self.doc.strip()
        if self.public:
            doc = (doc + ' For public data.').strip()
        if doc:
            lines.append('/* ' + doc.replace('\n', '\n * ') + ' */')
        lines += ['  .p2align 6', f'FASTP_{"STATIC" if self.local else "LOCAL"} {self.name}'] + enter
        for b, order in zip(self.blocks, orders):
            if b.label and b.align:
                lines.append(f'  .p2align {b.align}')
            if b.label:
                lines.append(f'L{self.name}_{b.label}:')
            for ins in b.sequence(order):
                lines += [f'/* {n} */' for n in ins.notes]
                if ins not in self.idle:
                    lines.append(self.line(ins, number))
        return '\n'.join(lines + leave + [f'FASTP_END {self.name}', ''])


def positions(span):
    """The positions of the ranges as the bits of an integer."""
    bits = 0
    for start, end in span:
        bits |= (2 << end) - (1 << start)
    return bits


def overlapping(access, earlier):
    """The indices of the earlier accesses that may touch a byte of this one."""
    _, origin, start, end = access
    return [j for j, o, a, b in earlier if o is None or o != origin or a < end and start < b]


def moves_to_itself(ins, number):
    if not (ins.op in ('mov', 'movq') or ins.op == 'add' and ins.args[2:] == [0]):
        return False
    to, source = ins.args[:2]
    return (isinstance(to, Reg) and isinstance(source, Reg)
            and (to.kind, number[to]) == (source.kind, number[source]))


# Orders found by a timed search (tools/search.py)

DIGITS = '0123456789abcdefghijklmnopqrstuv'
used = set()  # the digests that found() has met


def read_orders(path):
    """A paragraph has the digest of a block, its register numbers as digits (- for none), and for every
    position the distance from it to the index, as written, of the group that is placed there."""
    with open(path) as file:
        paragraphs = [p.split() for p in file.read().split('\n\n')]
    return {digest: ([DIGITS.index(c) for c in names.strip('-')], [p + int(d) for p, d in enumerate(moves)])
            for digest, names, *moves in paragraphs}


@functools.cache
def searched():
    """All of orders/*.txt; none with LISTED or PLAIN."""
    paths = [] if LISTED else sorted(glob.glob(os.path.join(HERE, 'orders', '*.txt')))
    return {digest: o for path in paths for digest, o in read_orders(path).items()}


class File:
    """Functions and their constants."""

    def __init__(self, machine, name, doc):
        self.machine, self.name, self.doc = machine, name, doc
        self.functions, self.constants = [], {}

    def function(self, name, doc='', public=False, inner=False, local=False):
        self.functions.append(Function(self.machine, name, doc, public, inner, local))
        return self.functions[-1]

    def constant(self, name, values, width):
        """values as integers of width bytes each; returns their address."""
        data = b''.join((v % 256 ** width).to_bytes(width, 'little') for v in values)
        label = f'L{self.name}_{name}'
        assert self.constants.setdefault(label, (data, width)) == (data, width), name
        return Mem(label, 0)

    def callee(self, ins):
        return next((f for f in self.functions if ins.args[-1:] == [f.name]), None)

    def clobbered(self, f):
        """The registers that a call of f changes, by kind and number."""
        changed = f.written() - (set() if f.inner else f.machine.saved)
        for ins in f.blocks[-1].code[-1:]:
            if f.machine.jumps(ins):
                changed |= self.clobbered(self.callee(ins))
        return changed - {(r.kind, r.number) for r in f.restored}

    def check_calls(self):
        """A call names as written all registers that it and the called function change. As waits does not see
        the memory that the called function uses, the block of a call has no loads or stores."""
        for f, code in ((f, b.sequence()) for f in self.functions for b in f.blocks):
            for ins in (i for i in code if i.op == f.machine.call):
                named = {(r.kind, r.number) for r in ins.writes}
                assert self.clobbered(self.callee(ins)) | f.machine.link <= named, f'{f.name}: {ins.args}'
                assert not any(i.load or i.store for i in code), f'{f.name}: memory beside {ins.args}'

    def arguments(self, f):
        """The registers, other than the stack pointer, that f reads before it writes them. A result that it
        writes is read at the end, and a call writes what the called function changes."""
        def effects(ins):
            reads, writes = set(ins.reads), set(ins.writes)
            if ins.options.get('unset'):
                reads -= writes
            if ins.op == f.machine.call:
                changed = self.clobbered(self.callee(ins)) | f.machine.link
                writes = {r for r in writes if (r.kind, r.number) in changed}
            return types.SimpleNamespace(reads=reads, writes=writes)
        code = [list(map(effects, b.sequence(o))) for b, o in zip(f.blocks, f.arranged[0])]
        live = f.live(code, [r for r in f.result if any(r in i.writes for c in code for i in c)])[0]
        for ins in reversed(code[0]):
            live = (live - ins.writes) | ins.reads
        assert all(r.whole.fixed for r in live), f'{f.name}: a read before the first write'
        return {(r.kind, r.whole.number) for r in live} - {('g', f.machine.stack)}

    def check_reads(self):
        """A call or jump names the arguments of the function. Those of a function that C calls are among the
        registers that args() has returned."""
        arguments = {f: self.arguments(f) for f in self.functions}
        for f, ins in ((f, i) for f in self.functions for b in f.blocks for i in b.sequence()):
            if (ins.op == f.machine.call or f.machine.jumps(ins)) and self.callee(ins):
                named = {(r.kind, r.number) for r in ins.reads}
                assert arguments[self.callee(ins)] <= named, f'{f.name}: arguments of {ins.args}'
        for f in self.functions:
            from_c = {('g', n) for n in f.machine.arguments[:f.arity]}
            assert f.local or f.own_convention or arguments[f] <= from_c, f'{f.name}: arguments'

    def text(self):
        self.check_calls()
        self.check_reads()
        lines = [f'#include "{self.machine.header}"', f'/* Written by gen/main.py.\n * {self.doc} */', '']
        lines += self.machine.extensions + [f.finish() for f in self.functions]
        if self.constants:
            lines.append(f'FASTP_RODATA {self.name}')
        for label, (data, width) in self.constants.items():
            lines += ['  .p2align 6, 0', label + ':']
            directive = {1: '.byte', 2: '.short', 4: '.long', 8: '.quad'}[width]
            for i in range(0, len(data), 64):
                words = [data[j:j + width] for j in range(i, min(i + 64, len(data)), width)]
                lines.append(f'  {directive} ' + ', '.join(hex(int.from_bytes(w, 'little')) for w in words))
        return '\n'.join(lines + ['FASTP_TEXT', ''])
