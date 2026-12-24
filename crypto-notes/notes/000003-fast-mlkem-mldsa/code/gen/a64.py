"""What AArch64 instructions read and write, a rough cost, and the assembly text.

Vector registers take a shape: r.b16 r.h8 r.s4 r.d2 (and b8 h4 s2 d1) as vectors, r.h[3] as a lane, r.q r.d
r.s as scalars. General registers print as x<n>; r.w is the 32-bit view. A list of views is printed in
braces: [r.b16, s.b16], or [r.d[0]] for a lane."""
import re

from core import Mem, Reg, View, regs_in

KEPT = {'g': list(range(19, 31)), 'v': list(range(8, 16))}  # callee-saved, with x29 and x30
BYTES = {'q': 16, 'd': 8, 's': 4, 'h': 2, 'b': 1, 'x': 8, 'w': 4}

# What an instruction does with its first operand; it reads the others. Loads write, and stores read, all
# operands before the address. An instruction that is not listed stops the generator.
WRITES = set('''
    FASTP_ADR abs add addhn addp and bcax bic cinc cmeq cmge cmhi cmhs cmtst cnt csel dup eon eor eor3 ext
    fmov lsr mov movi movz mrs mul neg orn orr rax1 ror rshrn saddw saddw2 shl smull smull2 sqdmulh sqrdmulh
    ssubl ssubl2 ssubw ssubw2 sub subs sxtl sxtl2 tbl trn1 trn2 uaddl uaddl2 uaddlv uaddw uaddw2 ubfx uhadd
    umax umaxv umin umov ushl ushll ushll2 ushr usubw usubw2 uxtl uxtl2 uzp1 uzp2 xar zip1 zip2'''.split())
UPDATES = set('bif bit mla mls movk rshrn2 sli smlal smlal2 sri ssra umlsl umlsl2 usra'.split())
READS = set('.inst b b.hi b.hs b.lo b.ne bl cbnz cbz ccmp cmp dsb isb msr tbz tst'.split())
LOADS = set('ld1 ld1r ld2 ld3 ldp ldr ldrb ldur'.split())
STORES = set('st2 stp str stur'.split())
READ_FLAGS = set('b.hi b.hs b.lo b.ne ccmp cinc csel'.split())
SET_FLAGS = set('ccmp cmp subs tst'.split())


class A64:
    """tag is the suffix of the function names."""
    header, arguments, value, call = 'fastp_asm_a64.h', list(range(8)), 0, 'bl'
    stack = 31            # the number of sp
    saved = {('g', n) for n in KEPT['g']}  # by frame, which keeps only the lower halves of v8 to v15
    link = {('g', 30)}    # changed by a call itself
    issue, reach = 4, 32  # for schedule.py

    def __init__(self, sha3=False, tag='neon'):
        self.tag = tag
        self.extensions = ['FASTP_TEXT', '  .arch_extension sha3', ''] if sha3 else []
        self.pool = {'g': list(range(18)) + KEPT['g'][:10],
                     'v': list(range(8)) + list(range(16, 32)) + KEPT['v']}

    def choice(self, r, last):
        """Candidate registers, least recently used first; callee-saved registers come last."""
        return sorted(r.among or self.pool[r.kind],
                      key=lambda n: (n in KEPT[r.kind], last.get((r.kind, n), -1)))

    def movable(self, r):
        """Whether split may give a value of r another register (not for sp)."""
        return not (r.kind == 'g' and r.number == 31)

    def jumps(self, ins):
        return ins.op == 'b'

    def reads_flags(self, ins):
        return {'NZCV'} if ins.op in READ_FLAGS else set()

    def sets_flags(self, ins):
        return {'NZCV'} if ins.op in SET_FLAGS else set()

    def size(self, a):
        if isinstance(a, list):
            return sum(map(self.size, a))
        if isinstance(a, Reg):
            return 8
        return BYTES[a.shape[0]] * int(a.shape[1:] or 1)

    def effects(self, ins):
        op, args = ins.op, ins.args
        if op in LOADS or op in STORES:
            *values, m = args
            if m.size is None:
                args[-1] = m = m.sized(1 if op == 'ldrb' else sum(map(self.size, values)))
            ins.reads = regs_in(m)
            if op in STORES:
                ins.store, ins.writes = m, []
                ins.reads += regs_in(values)
            else:
                ins.load, ins.writes = m, regs_in(values)
                ins.reads += [v.reg for a in values if isinstance(a, list) for v in a if v.lane is not None]
            if m.step is not None:
                ins.writes.append(m.base)
        elif op in READS:
            ins.reads = regs_in(args)
        else:
            assert op in WRITES or op in UPDATES, op
            ins.writes, ins.reads = regs_in(args[0]), regs_in(args[1:])
            one_lane = isinstance(args[0], View) and args[0].lane is not None
            with_constant = op in ('bic', 'orr') and isinstance(args[1], int)
            if op in UPDATES or one_lane or with_constant:
                ins.reads += ins.writes

    def cost(self, ins):
        """The latency and the units that can execute the instruction, modelled on Neoverse N1 and V1."""
        if ins.store:
            return 4, ['l0', 'l1']
        if ins.load:
            return 6, ['l0', 'l1']
        if not any(r.kind == 'v' for r in ins.writes + ins.reads):
            return (3, ['m']) if ins.op == 'mul' else (1, ['i0', 'i1', 'm'])
        if re.match('mul|ml[as]|[su]m[ul]|sqr?dm', ins.op):
            return 4, ['v0']
        if re.match('[su]?q?r?sh[lr]|s[lr]i|[su]r?sra|[su]?q?xt', ins.op):
            return 2, ['v1']
        return 2, ['v0', 'v1']

    def operand(self, a, number):
        if isinstance(a, int):
            return f'#{a}'
        if isinstance(a, str):  # a label, a condition or a shift such as 'ror #3'
            return a
        if isinstance(a, list):
            if a[0].lane is None:
                return '{' + ', '.join(self.operand(v, number) for v in a) + '}'
            return '{' + ', '.join(f'v{number(v.reg)}.{v.shape}' for v in a) + '}' + f'[{a[0].lane}]'
        if isinstance(a, Mem):
            return self.address(a, number)
        if isinstance(a, Reg):
            return 'sp' if number(a) == 31 else f'x{number(a)}'
        n = number(a.reg)
        if a.lane is not None:
            return f'v{n}.{a.shape}[{a.lane}]'
        return f'{a.shape}{n}' if len(a.shape) == 1 else f'v{n}.{a.shape[1:]}{a.shape[0]}'

    def address(self, m, number):
        if isinstance(m.base, str):
            return f'{m.base}+{m.offset}' if m.offset else m.base
        base = self.operand(m.base, number)
        assert not (m.offset and (m.step is not None or m.index))
        if m.step is not None:
            return f'[{base}], {self.operand(m.step, number)}'
        if m.index:
            shift = f', lsl #{m.scale.bit_length() - 1}' if m.scale > 1 else ''
            return f'[{base}, {self.operand(m.index, number)}{shift}]'
        return f'[{base}, #{m.offset}]' if m.offset else f'[{base}]'

    def text(self, ins, number):
        return f'{ins.op} {", ".join(self.operand(a, number) for a in ins.args)}'.strip()

    def frame(self, written, live):
        """Entry and exit lines. Callee-saved registers are saved pairwise."""
        kept = []
        for kind, letter in ('g', 'x'), ('v', 'd'):
            for pair in zip(KEPT[kind][::2], KEPT[kind][1::2]):
                if any((kind, n) in written for n in pair):
                    kept += [f'{letter}{n}' for n in pair]
        if not kept:
            return [], ['  ret']
        size = 8 * len(kept)
        dwarf = [int(r[1:]) + (64 if r[0] == 'd' else 0) for r in kept]
        enter, leave = [f'  sub sp, sp, #{size}', f'  .cfi_def_cfa 31, {size}'], []
        for i in range(0, len(kept), 2):
            enter.append(f'  stp {kept[i]}, {kept[i + 1]}, [sp, #{8 * i}]')
            leave.append(f'  ldp {kept[i]}, {kept[i + 1]}, [sp, #{8 * i}]')
        enter += [f'  .cfi_offset {r}, {8 * i - size}' for i, r in enumerate(dwarf)]
        leave += [f'  add sp, sp, #{size}', '  .cfi_def_cfa 31, 0'] + [f'  .cfi_restore {r}' for r in dwarf]
        return enter, leave + ['  ret']
