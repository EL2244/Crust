"""x86-64: what instructions read and write, a rough cost, and AT&T text. Operands are given result first."""
import re

from core import new, Mem, Reg, View, regs_in

GENERAL = 'rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split()
KEPT = [3, 5, 12, 13, 14, 15]  # callee-saved
BYTES = {'x': 16, 'y': 32, 'z': 64, 'q': 8, 'l': 4, 'w': 2, 'b': 1}

# What an instruction does with its first operand; it reads the others. One that is not listed stops the
# generator. None of these has an implicit register operand, apart from the flags, the calls, and
# vzeroupper, which only the exit code uses.
WRITES = set('''
    andnq imulq leaq movabsq movl movq movzbl movzwl popcntl popcntq rorxq stmxcsr
    kandw kmovb kmovd kmovq kmovw knotb knotw korw kunpckbw kunpckdq kunpckwd kxnorw kxorq
    vblendvpd vbroadcasti128 vbroadcasti32x4 vextracti128 vextracti32x4 vextracti64x2 vextracti64x4
    vinserti128 vinserti32x4 vmovd vmovdqa vmovdqa64 vmovdqu vmovdqu64 vmovhps vmovmskps vmovq vmovshdup
    vmovsldup vpabsd vpabsw vpackssdw vpacksswb vpackusdw vpackuswb vpaddb vpaddd vpaddq vpaddw vpand vpandd
    vpandn vpblendd vpblendmq vpblendmw vpblendvb vpblendw vpbroadcastb vpbroadcastd vpbroadcastq
    vpbroadcastw vpcmpb vpcmpd vpcmpeqb vpcmpeqd vpcmpeqq vpcmpeqw vpcmpgtb vpcmpgtd vpcmpgtw vpcmpub vpcmpud
    vpcmpuw vpcompressb vpcompressd vpcompressw vperm2i128 vpermb vpermd vpermq vpermw vpextrd vpextrq
    vpinsrq vpmaddubsw vpmaddwd vpmaxub vpmaxuw vpminub vpminud vpminuw vpmovmskb vpmovsxbd vpmovzxbd
    vpmovzxbq vpmovzxbw vpmovzxwd vpmovzxwq vpmuldq vpmulhrsw vpmulhuw vpmulhw vpmulld vpmullw vpmultishiftqb
    vpmuludq vpor vpord vprold vprolq vprolvq vpshufb vpshufd vpslld vpsllq vpsllvd vpsllvq vpsllw vpsraw
    vpsrld vpsrldq vpsrlq vpsrlvq vpsrlvw vpsrlw vpsubb vpsubd vpsubq vpsubusb vpsubw vptestmb vptestmd
    vpunpckhbw vpunpckhdq vpunpckhqdq vpunpckhwd vpunpcklbw vpunpckldq vpunpcklqdq vpunpcklwd vpxor vpxord
    vpxorq vshufi64x2 vshufps'''.split())
UPDATES = set('''
    addq andl cmovae cmovaq cmovbq decb decl decq incq negl negq orl pxor sbbl sbbq shll shrl subq xorl xorq
    vpdpwssd vpermi2d vpermi2q vpermt2d vpternlogd vpternlogq'''.split())
READS = set('''
    cmpb cmpq testl testq kortestb kortestw vptest ldmxcsr lfence vzeroupper
    callq ja jae jb je jmp jnc jne'''.split())
XORS = {'xorl', 'xorq', 'pxor', 'vpxor', 'vpxord', 'vpxorq', 'kxorq'}  # of a register with itself: zero
# The carry and zero flags that an instruction reads, and those that it sets where the code relies on it.
READ_FLAGS = {'cmovae': 'C', 'cmovaq': 'CZ', 'cmovbq': 'C', 'sbbl': 'C', 'sbbq': 'C',
              'ja': 'CZ', 'jae': 'C', 'jb': 'C', 'jnc': 'C', 'je': 'Z', 'jne': 'Z'}
SET_ZERO = set('decb decl decq incq'.split())  # these keep the carry
SET_BOTH = set('''addq andl cmpb cmpq kortestb kortestw negl negq orl sbbl sbbq shll shrl subq testl testq
    vptest xorl xorq'''.split())

# The names that instructions of AVX2 have in AVX-512.
EVEX = {'vmovdqu': 'vmovdqu64', 'vmovdqa': 'vmovdqa64', 'vpand': 'vpandd', 'vpor': 'vpord', 'vpxor': 'vpxord',
        'vinserti128': 'vinserti32x4', 'vextracti128': 'vextracti32x4', 'vbroadcasti128': 'vbroadcasti32x4'}


class X86:
    """width is x, y or z, the usual width of vectors; registers is 16 or 32."""
    header, extensions, call = 'fastp_asm.h', [], 'callq'
    arguments, value = [7, 6, 2, 1, 8, 9], 0  # System V: rdi, rsi, rdx, rcx, r8, r9; rax
    stack = 4                                 # rsp
    saved = {('g', n) for n in KEPT}          # by frame
    link = set()                              # registers that a call itself changes
    issue, reach, loads = 4, 24, ['2']        # for schedule.py

    def __init__(self, width, registers):
        self.width, self.bytes = width, BYTES[width]
        self.pool = {'g': [0, 1, 2, 6, 7, 8, 9, 10, 11] + KEPT, 'v': list(range(registers)),
                     'k': list(range(1, 8))}

    def choice(self, r, last):
        return r.among or self.pool[r.kind]

    def movable(self, r):
        """Whether split may give a value of r another register: not for rax, rcx, rdx and rsp."""
        return not (r.kind == 'g' and r.number in (0, 1, 2, 4))

    def jumps(self, ins):
        return ins.op == 'jmp'

    def reads_flags(self, ins):
        return set(READ_FLAGS.get(ins.op, ''))

    def sets_flags(self, ins):
        return set('CZ' if ins.op in SET_BOTH else 'Z' if ins.op in SET_ZERO else '')

    def size(self, a):
        return BYTES[a.shape] if isinstance(a, View) else self.bytes if a.kind == 'v' else 8

    def effects(self, ins):
        op, mask = ins.op, ins.options.get('mask')
        assert op in WRITES or op in UPDATES or op in READS, op
        for i, m in enumerate(ins.args):
            if isinstance(m, Mem) and op != 'leaq':
                if m.size is None:  # the widest register operand, or 64 bytes
                    sizes = [self.size(a) for a in ins.args if isinstance(a, (Reg, View))]
                    ins.args[i] = m = m.sized(max(sizes, default=64), m.spread)
                if i == 0 and op not in READS:
                    ins.store = m
                if i > 0 or op not in WRITES:
                    ins.load = m
        first, rest = (ins.args or [None])[0], ins.args[1:]
        ins.reads = regs_in(rest) + regs_in(mask)
        if isinstance(first, Mem) or op in READS:
            ins.reads += regs_in(first)
            return
        ins.writes = regs_in(first)
        merges = mask and not ins.options.get('zero') and ins.writes[0].kind == 'v'
        if op in UPDATES or op == 'imulq' and len(rest) == 1 or merges:
            ins.reads += ins.writes
        if op in XORS and not mask and all(regs_in(a) == ins.writes and not isinstance(a, Mem) for a in rest):
            ins.reads = []

    def cost(self, ins):
        """The latency and the execution ports, modelled on Ice Lake."""
        op, wide, load = ins.op, self.width == 'z', 6 if ins.load else 0
        if ins.store:
            return 4, ['4', '9']
        if re.match(r'v?mov|vpbroadcast|vbroadcast|kmov', op) and ins.load:
            return 6, ['2', '3']
        if re.match(r'vpmul|vpmadd|vpdp', op):
            return load + (10 if op == 'vpmulld' else 5), ['0'] if wide else ['0', '1']
        if re.match(r'vps[lr][la]|vpro[lr]|vpabs|vpmin|vpmax', op):
            return load + 1, ['0'] if wide else ['0', '1']
        if re.match(r'vperm|vinsert|vextract|vshuf[if]|vpmov|vpcompress|vpcmp', op):
            return load + 3, ['5']
        if re.match(r'vpshuf|vpunpck|vpack|vshuf|vmovs[hl]dup', op):
            return load + 1, ['5']
        if op[0] == 'v':
            return load + 1, ['0', '5'] if wide else ['0', '1', '5']
        return load + (3 if re.match('imul|popcnt', op) else 1), ['0', '1', '5', '6']

    def operand(self, a, number):
        if isinstance(a, int):
            return f'${a}'
        if isinstance(a, str):
            return a
        if isinstance(a, Mem):
            if isinstance(a.base, str):
                return f'{a.base}{a.offset:+d}(%rip)' if a.offset else f'{a.base}(%rip)'
            base = self.operand(a.base, number) if a.base else ''
            index = f',{self.operand(a.index, number)},{a.scale}' if a.index else ''
            return f'{a.offset or ""}({base}{index})'
        r, shape = (a.reg, a.shape) if isinstance(a, View) else (a, self.width if a.kind == 'v' else 'q')
        n = number(r)
        if r.kind == 'v':
            return f'%{shape}mm{n}'
        if r.kind == 'k':
            return f'%k{n}'
        name = GENERAL[n] if n < 16 else f'x{n}'  # search.py probes numbers that the assembler rejects
        if n >= 8:
            return '%' + name + {'q': '', 'l': 'd', 'w': 'w', 'b': 'b'}[shape]
        return '%' + {'q': name, 'l': 'e' + name[1:], 'w': name[1:], 'b': name[1:].rstrip('x') + 'l'}[shape]

    def text(self, ins, number):
        out = [self.operand(a, number) for a in ins.args]
        for i, a in enumerate(ins.args):
            if isinstance(a, Mem) and a.spread:
                widest = max(self.size(b) for b in ins.args if isinstance(b, (Reg, View)))
                out[i] += '{1to%d}' % (widest // a.size)
        if ins.options.get('mask'):
            out[0] += '{' + self.operand(ins.options['mask'], number) + '}'
            if ins.options.get('zero'):
                out[0] += '{z}'
        return f'{ins.op} {", ".join(reversed(out))}'.strip()

    def frame(self, written, live):
        """Entry and exit lines. Callee-saved registers are restored through a vector register that holds no
        result: on Zen 3 and 4, a quadword loaded into a general register should not afterwards be used as an
        address (README, Loads on Zen 3 and 4)."""
        kept = [n for n in KEPT if ('g', n) in written]
        if not kept:
            return [], ['  retq']
        spare = min(range(32), key=lambda n: (('v', n) in live, ('v', n) not in written, n))
        enter, leave = [], []
        for i, n in enumerate(kept):
            enter += [f'  pushq %{GENERAL[n]}', f'  .cfi_def_cfa %rsp, {16 + 8 * i}',
                      f'  .cfi_offset %{GENERAL[n]}, {-16 - 8 * i}']
            leave += [f'  vmovq {8 * (len(kept) - 1 - i) or ""}(%rsp), %xmm{spare}',
                      f'  vmovq %xmm{spare}, %{GENERAL[n]}']
        leave += [f'  leaq {8 * len(kept)}(%rsp), %rsp', '  .cfi_def_cfa %rsp, 8']
        leave += [f'  .cfi_restore %{GENERAL[n]}' for n in kept]
        return enter, leave + ['  retq']


def unloaded(f, data, spare):
    """A vector of 16, 32 or 64 bytes built from immediates, through the general register spare, for constants
    that decide addresses (README, Loads on Zen 3 and 4). Of 64 bytes, quadword i has to be quadword 0 with
    one number added to each byte."""
    low = range(16)  # the registers that VEX encodings reach

    def number(eight):
        return f.movabsq(spare, int.from_bytes(eight, 'little', signed=True))

    def word(eight):
        return f.vmovq(new.x, number(eight), among=low).x
    if data == data[:8] * (len(data) // 8):
        shape = {16: new.x, 32: new.y, 64: new.z}[len(data)]
        return f.vpbroadcastq(shape, word(data[:8]), among=low)
    if len(data) == 64:
        steps = bytes((a - data[0]) % 256 for a in data[::8])
        assert all(data[i] == (data[i & 7] + steps[i >> 3]) % 256 for i in range(64))
        zero = f.v(among=low).x
        zero = f.vpxor(zero, zero, zero)
        steps = f.vpmovzxbq(new, word(steps))
        steps = f.vpmultishiftqb(new, zero, steps)  # byte 0 of each quadword in all its bytes
        return f.vpaddb(new, steps, f.vpbroadcastq(new, word(data[:8])))
    halves = {h: f.vpinsrq(new.x, word(h[:8]), number(h[8:]), 1, among=low) for h in (data[:16], data[-16:])}
    if len(data) == 16:
        return halves[data]
    return f.vinserti128(new.y, halves[data[:16]].y, halves[data[16:]].x, 1, among=low)
