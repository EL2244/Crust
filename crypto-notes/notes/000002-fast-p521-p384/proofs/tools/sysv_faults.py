"""sysv_faults.py: seeded faults for the statements on x86-64 functions.  Changes one thing at a time in a copy of add.S, searches for the certificates
again and checks the theorems on its function; prints what was changed and the outcome; fails unless each outcome is the one listed.  After a build.  JOBS: cases at a time.

Outcomes.  accepted: no rule is broken, or the model assumes the form to be harmless.  Strict, Ordered: SysV holds and that statement is refused.
Refusals of SysV: stops (the executor cannot go on), seen (the observer sees a secret), left (a secret is left behind), saved (a register is not
restored), call (another rule of the calling convention), assumes (an assumption on the operands is left), public (code marked as public is reached)."""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.environ.get('TMPDIR', '/tmp') + '/sysv_faults'


def changed(t, edits):
    """the text with the edits (function or None, old, new[, last occurrence]) made; None if one does not apply"""
    for fn, a, b, *last in edits:
        i = re.search(r'FASTP_(FUNC|LOCAL|STATIC) %s\n' % fn, t).start() if fn else 0
        j = t.index('FASTP_END %s\n' % fn, i) if fn else len(t)
        if a not in t[i:j]: return None
        k = t.rindex(a, i, j) if last and last[0] else t.index(a, i, j)
        t = t[:k] + b + t[k + len(a):]
    return t


def outcome(out):
    if 'error' not in out:
        return 'Strict' if 'strict=false' in out else 'Ordered' if 'ordered=false' in out else 'accepted' if 'strict=true' in out else 'no answer'
    first = re.search(r'error: (.*(\n(?!\S+:\d+:\d+: ).*){0,3})', out)[1]
    for name, p in (('not parsed', r'^file \d+, line'), ('assumes', r'noAssert|results without a value: \[N'), ('public', 'forSecrets'),
                    ('seen', 'final check failed'), ('left', r'not cleared \([1-9]'), ('saved', r'not restored: \[\d'), ('stops', r'step \d+'),
                    ('call', r'not cleared \(0\)|the check fails for rsp|Application type mismatch')):
        if re.search(p, first): return name
    return first[:200]


# at() puts code where rax, rcx, r8 and the words at rsp hold secrets
W_, BO, FB, AD, TB = 'fastp384_scalar_add_x86 fastp384_scalar_add_x86_body fastp384_sc_from_bytes_x86 fastp384_sc_add_x86 fastp384_words_to_bytes_x86'.split()
z1 = 'vpxor %xmm1, %xmm1, %xmm1'
mxset = 'stmxcsr -8(%rsp); movl $8127, -16(%rsp); ldmxcsr -16(%rsp)'
ed = lambda *e: e
def at(code):
    mark = '  movq $0, 48(%rsp)\n'
    return (FB, mark, mark + ''.join(('' if l.endswith(':') or l[0] == '#' else '  ') + l + '\n' for l in map(str.strip, code.split(';'))))
ADD = [
 ('nothing is changed', 'accepted', []),
 ('a branch on a secret', 'stops', [at('testq %rax, %rax; je Lm_x; nop; Lm_x:')]),
 ("a branch on a register of the caller's", 'stops', [at('testq %r13, %r13; je Lm_x; nop; Lm_x:')]),
 ('a secret index, in bounds', 'stops', [at('movl %eax, %r11d; andl $3, %r11d; movq (%rsp,%r11,8), %r11')]),
 ('a plain load of a secret', 'seen', [at('movq (%rsp), %r11')]),
 ('a plain load of 32 bits', 'seen', [at('movl (%rsp), %r11d')]),
 ('a plain load of a byte', 'seen', [at('movzbl (%rsp), %r11d')]),
 ('movzwl of a secret (the observer does not see it)', 'accepted', [at('movzwl (%rsp), %r11d')]),
 ('movw and movb of a secret (the observer does not see them)', 'accepted', [at('movw (%rsp), %r11w; movb (%rsp), %r11b')]),
 ('a secret through push and pop', 'seen', [at('pushq %rax; popq %r11')]),
 ('pdep under a secret mask', 'seen', [at('pdepq %rax, %rcx, %r11')]),
 ('pext under a secret mask', 'seen', [at('pextq %rax, %rcx, %r11')]),
 ('pdep of a secret under a constant mask', 'accepted', [at('movl $85, %edx; pdepq %rdx, %rcx, %r11')]),
 ('a load under a secret mask', 'seen', [at('kmovq %rax, %k1; vmovdqu64 (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('a store under a secret mask', 'seen', [at('kmovq %rax, %k1; vpxord %xmm16, %xmm16, %xmm16; vmovdqu64 %ymm16, -64(%rsp){%k1}; kxorq %k1, %k1, %k1')]),
 ('vpaddq from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpaddq (%rsp), %ymm16, %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpermq from memory under a secret mask (taken to read all)', 'accepted', [at('lfence; kmovq %rax, %k1; vpermq $0, (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('a broadcast from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpbroadcastq (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpexpandq under a secret mask', 'seen', [at('kmovq %rax, %k1; vpexpandq %ymm17, %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpcmpeqq from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpcmpeqq (%rsp), %ymm16, %k2{%k1}; kxorq %k1, %k1, %k1; kxorq %k2, %k2, %k2')]),
 ('vpmuludq without MXCSR set', 'seen', [at('vmovq %rax, %xmm1; vpmuludq %xmm1, %xmm1, %xmm1;'+z1)]),
 ('vpmuldq without MXCSR set', 'seen', [at('vmovq %rax, %xmm1; vpmuldq %xmm1, %xmm1, %xmm1;'+z1)]),
 ('vpmulld without MXCSR set', 'seen', [at('vmovq %rax, %xmm1; vpmulld %xmm1, %xmm1, %xmm1;'+z1)]),
 ('vpmullq without MXCSR set', 'seen', [at('vmovq %rax, %xmm1; vpmullq %xmm1, %xmm1, %xmm1;'+z1)]),
 ('a secret accumulator of vpmadd52 without MXCSR set', 'seen', [at('vmovq %rax, %xmm1; vpxor %xmm2, %xmm2, %xmm2; vpmadd52luq %xmm2, %xmm2, %xmm1;'+z1)]),
 ('vgf2p8affineqb without MXCSR set (taken to be constant time)', 'accepted', [at('vmovq %rax, %xmm1; vgf2p8affineqb $0, %xmm1, %xmm1, %xmm1;'+z1)]),
 ('vpmuludq with MXCSR set and both fences', 'accepted', [at(mxset+'; lfence; vmovq %rax, %xmm1; vpmuludq %xmm1, %xmm1, %xmm1;'+z1+'; lfence; ldmxcsr -8(%rsp)')]),
 ('the first lfence is dropped', 'Ordered', [at(mxset+'; vmovq %rax, %xmm1; vpmuludq %xmm1, %xmm1, %xmm1;'+z1+'; lfence; ldmxcsr -8(%rsp)')]),
 ('the second lfence is dropped', 'Ordered', [at(mxset+'; lfence; vmovq %rax, %xmm1; vpmuludq %xmm1, %xmm1, %xmm1;'+z1+'; ldmxcsr -8(%rsp)')]),
 ('MXCSR is not restored', 'saved', [at(mxset+'; lfence; vmovq %rax, %xmm1; vpmuludq %xmm1, %xmm1, %xmm1;'+z1)]),
 ('MXCSR is 0x1f80', 'seen', [at('stmxcsr -8(%rsp); movl $8064, -16(%rsp); ldmxcsr -16(%rsp); lfence; vmovq %rax, %xmm1; vpmuludq %xmm1, %xmm1, %xmm1;'+z1+'; lfence; ldmxcsr -8(%rsp)')]),
 ('a secret passes through MXCSR', 'stops', [at('stmxcsr -8(%rsp); movzwl %ax, %r11d; movl %r11d, -16(%rsp); ldmxcsr -16(%rsp); ldmxcsr -8(%rsp)')]),
 ('vaddpd on words that need not be normal numbers', 'assumes', [at(mxset+'; lfence; vmovq %rax, %xmm1; vaddpd %xmm1, %xmm1, %xmm1;'+z1+'; lfence; ldmxcsr -8(%rsp)')]),
 ('a prefetch at a secret address', 'stops', [at('prefetcht0 (%rax)')]),
 ('a prefetch at a secret index', 'seen', [at('movl %eax, %r11d; andl $3, %r11d; prefetcht0 (%rsp,%r11,8)')]),
 ('rep stosq with a secret count', 'stops', [at('movq %rdi, %rdx; movl %eax, %ecx; andl $1, %ecx; incl %ecx; leaq -64(%rsp), %rdi; xorl %eax, %eax; rep stosq; movq %rdx, %rdi')]),
 ('rep stosq of a secret', 'seen', [at('movq %rdi, %rdx; movl $2, %ecx; leaq -64(%rsp), %rdi; rep stosq; movq %rdx, %rdi')]),
 ('bt on memory with a secret index', 'stops', [at('btq %rax, (%rsp)')]),
 ('a shift by a secret count (taken to be constant time)', 'accepted', [at('shlq %cl, %rax')]),
 ('shld by a secret count (taken to be constant time)', 'accepted', [at('shldq %cl, %r8, %rax')]),
 ('lzcnt, tzcnt, popcnt of a secret (taken to be constant time)', 'accepted', [at('lzcntq %rax, %r11; tzcntq %rax, %r11; popcntq %rax, %r11')]),
 ('a nop with a secret address (no access)', 'accepted', [at('nopw (%rax,%rax,1)')]),
 ('lea of secrets (no access)', 'accepted', [at('leaq (%rax,%rcx,8), %r11')]),
 ('cmov from a secret address, condition false', 'stops', [at('xorl %r11d, %r11d; cmovneq (%rax), %r11')]),
 ('a secret is left in xmm1', 'left', [at('vmovq %rax, %xmm1')]),
 ('a secret is left in xmm31', 'left', [at('vmovq %rax, %xmm31')]),
 ('an upper lane survives pxor', 'left', [at('vpbroadcastq %rax, %ymm1; pxor %xmm1, %xmm1')]),
 ('an upper half is left dirty', 'Strict', [at('vpbroadcastq %rax, %ymm1;'+z1)]),
 ('vzeroupper, then xor', 'accepted', [at('vpbroadcastq %rax, %ymm1; vzeroupper;'+z1)]),
 ('a secret is left in k7', 'left', [at('kmovq %rax, %k7')]),
 ('a secret is left in k0', 'left', [at('kmovq %rax, %k0')]),
 ('r8 is not cleared', 'left', [ed(W_,'  xorl %r8d, %r8d\n','')]),
 ('r8 is cleared in 16 bits', 'left', [ed(W_,'  xorl %r8d, %r8d\n','  xorw %r8w, %r8w\n')]),
 ('flags from a secret at the end', 'left', [ed(W_,'  retq\n','  cmpq $0, (%r11)\n  movl $0, %r11d\n  retq\n',True),ed(W_,'  xorl %r11d, %r11d\n','  movq %rdi, %r11\n')]),
 ('the clearing of the stack is short', 'left', [ed(W_,'$536','$520')]),
 ('a secret in the gap that is not cleared', 'left', [at('leaq -6000(%rsp), %rsp; movq %rax, (%rsp); leaq 6000(%rsp), %rsp')]),
 ('a secret in the padding of the frame', 'left', [ed(W_,'#@ cut clear\n','  movq %r8, -8(%rbp)\n#@ cut clear\n')]),
 ('a store into an input', 'stops', [ed(FB,'  movbeq (%rsi), %rsi\n','  movb $0, (%rsi)\n  movbeq (%rsi), %rsi\n')]),
 ('a byte of an input is stored back', 'stops', [ed(FB,'  movbeq (%rsi), %rsi\n','  orb $0, 1(%rsi)\n  movbeq (%rsi), %rsi\n')]),
 ('a read one byte past an input', 'stops', [ed(FB,'  movbeq (%rsi), %rsi\n','  cmpq 41(%rsi), %rax\n  movbeq (%rsi), %rsi\n')]),
 ('a read one byte before an input', 'stops', [ed(FB,'  movbeq (%rsi), %rsi\n','  cmpb -1(%rsi), %al\n  movbeq (%rsi), %rsi\n')]),
 ('a write one byte past the output', 'stops', [ed(TB,'  retq\n','  movb $0, 48(%rdi)\n  retq\n')]),
 ('a read above the return address', 'stops', [ed(W_,'  pushq %rbp\n','  cmpq 8(%rsp), %rax\n  pushq %rbp\n')]),
 ('a store into constant data', 'stops', [at('movq %rax, Lp384_shell_cecec196accc52973(%rip)')]),
 ('a read past a block of data', 'stops', [at('cmpq Lp384_shell_cecec196accc52973+4096(%rip), %rax')]),
 ('the stack goes below its stated depth', 'call', [ed(W_,'  leaq 12288(%rsp), %rsp\n','  leaq -1024(%rsp), %rsp\n  movq $0, (%rsp)\n  leaq 13312(%rsp), %rsp\n')]),
 ('vmovdqa from an input, which need not be aligned', 'call', [ed(FB,'  movbeq (%rsi), %rsi\n','  vmovdqa (%rsi), %xmm1\n  '+z1+'\n  movbeq (%rsi), %rsi\n')]),
 ('r12 is not restored', 'saved', [ed(BO,'  vmovq %xmm14, %r12\n','')]),
 ('the upper half of r13 is cleared', 'left', [at('movl %r13d, %r13d')]),
 ('rsp is off by 8', 'stops', [ed(W_,'  leaq 8(%rsp), %rsp\n','  leaq 16(%rsp), %rsp\n',True)]),
 ('the output is written before the second input is read', 'call', [ed(BO,'  leaq 48(%rsp), %rdi\n','  movq $0, (%rbx)\n  leaq 48(%rsp), %rdi\n')]),
 ('a word is kept below the red zone', 'stops', [at('movq %rdi, -136(%rsp); vmovq -136(%rsp), %xmm1; vmovq %xmm1, %rdi;'+z1)]),
 ('a word comes below the red zone and back', 'stops', [at('leaq -256(%rsp), %rsp; movq %rdi, (%rsp); leaq 256(%rsp), %rsp; leaq -256(%rsp), %rsp; vmovq (%rsp), %xmm1; vmovq %xmm1, %rdi; leaq 256(%rsp), %rsp;'+z1)]),
 ('a reloaded pointer becomes an address', 'Ordered', [at('movq %rdi, -8(%rsp); movl $0, %edi; movq -8(%rsp,%rdi,1), %rdi')]),
 ('a reloaded pointer becomes an address after a fence', 'accepted', [at('movq %rdi, -8(%rsp); movl $0, %edi; movq -8(%rsp,%rdi,1), %rdi; lfence')]),
 ('a callee with a plain load is marked as public', 'public', [at('movq (%rsp), %r11'),ed(FB,'#@ stack 56\n','#@ public-code\n#@ stack 56\n')]),
 ('one line is marked as public', 'public', [at('#@ public-code; movq (%rsp), %r11; FASTP_END x_y')]),
 ('code marked as public is reached by push and ret', 'stops', [at('leaq Lm_y(%rip), %r11; pushq %r11; retq; Lm_y:; #@ public-code; movq (%rsp), %r11; FASTP_END x_y')]),
 ('ud2 on the path', 'stops', [at('ud2')]),
 ('an endless loop', 'stops', [at('Lm_z:; jmp Lm_z')]),
 ('zmm17 survives vzeroupper', 'left', [at('vpbroadcastq %rax, %zmm17; vzeroupper')]),
 ('bt at the end leaves flags undefined', 'left', [ed(W_,'  retq\n','  btq $0, (%r11)\n  clc\n  movl $0, %r11d\n  retq\n',True),ed(W_,'  xorl %r11d, %r11d\n','  movq %rdi, %r11\n')]),
 ('rol of a secret at the end', 'left', [ed(W_,'  retq\n','  movq 0(,%r11,1), %r11\n  rolq $1, %r11\n  movl $0, %r11d\n  retq\n',True),ed(W_,'  xorl %r11d, %r11d\n','  movq %rdi, %r11\n')]),
 ('vpmadd52 from memory under a secret mask', 'seen', [at(mxset+'; lfence; kmovq %rax, %k1; vpmadd52luq (%rsp), %xmm16, %xmm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16; lfence; ldmxcsr -8(%rsp)')]),
 ('vpternlog from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpternlogq $150, (%rsp), %ymm16, %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpmovzx from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpmovzxdq (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpblendmq from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpblendmq (%rsp), %ymm16, %ymm16{%k1}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpsllq from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpsllq $1, (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vbroadcasti64x2 under a secret mask', 'seen', [at('kmovq %rax, %k1; vbroadcasti64x2 (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vextracti64x2 to memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vpxord %xmm16, %xmm16, %xmm16; vextracti64x2 $1, %ymm16, -64(%rsp){%k1}; kxorq %k1, %k1, %k1')]),
 ('vinserti64x2 from memory under a secret mask (taken to read all)', 'accepted', [at('lfence; kmovq %rax, %k1; vinserti64x2 $1, (%rsp), %ymm16, %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vmovddup from memory under a secret mask (taken to read all)', 'accepted', [at('lfence; kmovq %rax, %k1; vmovddup (%rsp), %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vpmultishiftqb from memory under a secret mask (taken to read all)', 'accepted', [at('lfence; kmovq %rax, %k1; vpmultishiftqb (%rsp), %ymm16, %ymm16{%k1}{z}; kxorq %k1, %k1, %k1; vpxord %xmm16, %xmm16, %xmm16')]),
 ('vptestmq from memory under a secret mask', 'seen', [at('kmovq %rax, %k1; vptestmq (%rsp), %ymm16, %k2{%k1}; kxorq %k1, %k1, %k1; kxorq %k2, %k2, %k2')]),
 ('vpmuludq from memory without MXCSR set', 'seen', [at('vpxor %xmm1, %xmm1, %xmm1; vpmuludq (%rsp), %xmm1, %xmm1;'+z1)]),
 ('kmovq, movslq, movsbq of secrets (the observer does not see them)', 'accepted', [at('kmovq (%rsp), %k1; movslq (%rsp), %r11; movsbq (%rsp), %r11; kxorq %k1, %k1, %k1')]),
 ('a plain load of constant data', 'accepted', [at('movq Lp384_shell_cecec196accc52973(%rip), %r11')]),
 ('leave loads a secret', 'seen', [at('movq %rbp, %rdx; pushq %rax; movq %rsp, %rbp; leave; movq %rdx, %rbp')]),
 ('a return address chosen by cmov', 'stops', [at('leaq Lm_a(%rip), %r11; leaq Lm_b(%rip), %rdx; testq %rax, %rax; cmoveq %rdx, %r11; callq Lm_c; Lm_c:; movq %r11, (%rsp); retq; Lm_a:; nop; Lm_b:')]),
 ('an input is read twice', 'call', [ed(FB,'  movbeq (%rsi), %rsi\n','  vmovq (%rsi), %xmm1\n  '+z1+'\n  movbeq (%rsi), %rsi\n')]),
 ('a pointer reloaded by a vector load becomes an address (the rule does not follow it)', 'accepted', [at('movq %rdi, -8(%rsp); vmovq -8(%rsp), %xmm1; vmovq %xmm1, %rdi;'+z1)]),
 ('loaded flags choose an address', 'Ordered', [at('movq $0, -8(%rsp); cmpq $0, -8(%rsp); cmovneq %rsp, %rdi')]),
]
LEAN = '''import NistP.Entries.Provides
import NistP.Entries.Run
import NistP.Machine.Strict.Entry
namespace NistP.Entries.Fault
open Isa Isa.Core Isa.X86 Isa.Sym
x86_text prog "add.S"
sym_run "j.jobs" "target/m" "add.S"
sym_extract N prog "target/m"
abi_extract N prog "target/m"
theorem safe {env : Env} (hl : Loaded env prog) : Exported env prog "fastp384_scalar_add_x86" N.add.sig (fun _ _ _ => True) :=
  ⟨by cert_decide, N.add.sysV (F := noCalls) hl (wordSpec_true (fun _ _ => trivial) (by cert_decide))⟩
theorem pub {env : Env} (hl : Loaded env prog) :
    Public env prog "fastp384_scalar_add_x86" [output 48, input 48, input 48] 12560 (fun _ _ _ => True) :=
  ⟨N.add.sig.entry, safe hl, by cert_decide⟩
#eval IO.println s!"strict={Strict.checkPublic CALL} ordered={Strict.checkPublicOrder CALL true}"
end NistP.Entries.Fault
'''.replace('CALL', 'prog "fastp384_scalar_add_x86" [output 48, input 48, input 48] 12560 64 100000000')
JOBS = 'first 200\nentry add fastp384_scalar_add_x86 out:48 in:48 in:48\n void\n gap 12560\n use \nend\n'


def run(k):
    what, want, edits = ADD[k]
    d, text = '%s/%d' % (WORK, k), changed(open(HERE + '/add.S').read(), edits)
    if text is None: return what, want, 'not applied'
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    for f, t in (('add.S', text), ('j.jobs', JOBS), ('Fault.lean', LEAN)): open('%s/%s' % (d, f), 'w').write(t)
    try: r = subprocess.run([os.environ.get('LAKE', 'lake'), 'lean', d + '/Fault.lean'], capture_output=True, text=True, timeout=3600, cwd=HERE + '/..')
    except subprocess.TimeoutExpired: return what, want, 'time is up'
    return what, want, outcome(r.stdout + r.stderr)


wrong = 0
with ThreadPoolExecutor(int(os.environ.get('JOBS', os.cpu_count() // 2 or 1))) as pool:
    for what, want, got in pool.map(run, range(len(ADD))):
        wrong += got != want
        print(' | '.join([what, got] + ['EXPECTED ' + want] * (got != want)), flush=True)
sys.exit(wrong > 0)
