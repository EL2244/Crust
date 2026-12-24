#!/usr/bin/env python3
"""probes.py [--write]: assembles the small programs below with llvm-mc and compares them with common/Pins/Probes.lean, or writes it.
A line is: name, where the shell leaves a further copy of the secret (at the start, or after a call out), code for x86-64, code for AArch64."""
import os, subprocess, sys, tempfile
X = dict(L='mov 56(%rsi),%r10', B='movzbl 56(%rsi),%r10d', RET='cmp $0,%rsi; ret',
  END='and $0,%r10; and $0,%r11; and $0,%rax; and $0,%rcx; and $0,%rdx; cmp $0,%rax; ret',
  IN='lea 56(%rsi),%rsi; mov $8,%edx; mov $1,%ecx', NIL='mov $0,%edx; mov $1,%ecx', CMP='cmp $0,%rsi',
  REVEAL='push %rbx; mov 8(%rdi),%rax; mov (%rdi),%rdi; call *%rax; pop %rbx',
  REPLY='push %rbx; mov 16(%rdi),%rax; mov (%rdi),%rdi; call *%rax; pop %rbx',
  ARGS='lea 56(%rsi),%rax; mov $8,%ecx; lea (%rsi),%rdx; mov $0,%r11d',
  HASH='mov %rax,8(%r15); mov %rcx,16(%r15); mov %rdx,24(%r15); mov %r11,32(%r15); call h; mov $0,%r11d; '
       'mov %r11,8(%r15); mov %r11,16(%r15); mov %r11,24(%r15); mov %r11,32(%r15)',
  SP='lea (%rsp),%r11; push %r11; push %r11; push %r11; shl $3,%r10; lea (%rsp,%r10),%rsp')
A = dict(L='ldr x9,[x1,#56]', B='ldrb w9,[x1,#56]', RET='cmp x1,#0; ret',
  END='mov x9,#0; mov x10,#0; mov x11,#0; mov x12,#0; mov x13,#0; cmp x9,#0; ret',
  IN='add x1,x1,#56; mov x2,#8; mov x3,#1', NIL='mov x2,#0; mov x3,#1', CMP='cmp x1,#0',
  REVEAL='str x30,[sp,#-16]!; ldr x10,[x0,#8]; ldr x0,[x0]; blr x10; ldr x30,[sp],#16',
  REPLY='str x30,[sp,#-16]!; ldr x10,[x0,#16]; ldr x0,[x0]; blr x10; ldr x30,[sp],#16',
  ARGS='add x10,x1,#56; mov x11,#8; mov x12,x1; mov x13,#0',
  HASH='str x10,[x28,#8]; str x11,[x28,#16]; str x12,[x28,#24]; str x13,[x28,#32]; str x30,[sp,#-16]!; bl h; ldr x30,[sp],#16; '
       'mov x13,#0; str x13,[x28,#8]; str x13,[x28,#16]; str x13,[x28,#24]; str x13,[x28,#32]')
LISTS = {'leaky': '''
a branch, to the next instruction either way | | L; cmp $1,%r10; je 1f; 1: END | L; cmp x9,#1; b.eq 1f; 1: END
the target of a call | | B; lea 1f-1(%rip),%rax; lea (%rax,%r10),%rax; call *%rax; END; 1: ret; ret | B; adr x10,1f-4; add x10,x10,x9,lsl #2; mov x11,x30; blr x10; mov x30,x11; END; 1: ret; ret
the address of a load | | B; movzbl (%rsi,%r10),%eax; END | B; ldrb w10,[x1,x9]; END
the address of a store | | B; mov $0,%r11d; mov %r11b,(%rsi,%r10); END | B; mov x10,#0; strb w10,[x1,x9]; END
the address of an operand | | B; add (%rsi,%r10),%rax; END |
the address of a comparison | | B; cmp (%rsi,%r10),%rax; END |
the address of a pop | | B; SP; pop %rax; lea (%r11),%rsp; END |
the address of a push | | B; SP; push %r11; lea (%r11),%rsp; END |
a value that is pushed and overwritten | | L; push %r10; pop %r10; push %rbx; pop %rbx; END | L; str x9,[sp,#-16]!; ldr x9,[sp],#16; str x19,[sp,#-16]!; ldr x19,[sp],#16; END
a shift to the left | | mov 56(%rsi),%rcx; shl %cl,%rax; END | L; lsl x10,x10,x9; END
a shift to the right | | mov 56(%rsi),%rcx; shr %cl,%eax; END | L; lsr w10,w10,w9; END
a rotation | | mov 56(%rsi),%rcx; rol %cl,%rax; END |
a dividend | | mov 56(%rsi),%rax; mov $0,%edx; mov $7,%r11d; div %r11; END | L; mov x10,#7; udiv x11,x9,x10; END
the upper word of a dividend | | movzbl 56(%rsi),%edx; mov $7,%r11d; div %r11; END |
a divisor | | L; mov $0,%edx; div %r10; END | L; udiv x11,x10,x9; END
a first factor | | L; imul %r11,%r10; END | L; mul x11,x9,x10; END
a second factor | | L; imul %r10,%r11; END | L; mul x11,x10,x9; END
a first factor of a wide product | | mov 56(%rsi),%rax; mul %r11; END | L; umulh x11,x9,x10; END
a second factor of a wide product | | L; mul %r10; END | L; umulh x11,x10,x9; END
a register at the return | start reg | RET | RET
a vector register at the return | start vec | END | END
the workspace at the return | start work | END | END
the stack at the return | start stack | END | END
the flags at the return | | L; cmp $1,%r10; mov $0,%r10d; ret | L; cmp x9,#1; mov x9,#0; ret
a register at a call out | | L; NIL; CMP; REVEAL; END | L; NIL; CMP; REVEAL; END
a vector register at a call out | start vec | NIL; CMP; REVEAL; pxor %xmm0,%xmm0; END | NIL; CMP; REVEAL; eor v0.16b,v0.16b,v0.16b; END
the flags at a call out | | L; cmp $1,%r10; mov $0,%r10d; NIL; REVEAL; END | L; cmp x9,#1; mov x9,#0; NIL; REVEAL; END
a reveal | | IN; CMP; REVEAL; END | IN; CMP; REVEAL; END
the public part of a reply | | IN; lea (%rsi),%rcx; mov $0,%r8d; CMP; REPLY; END | IN; mov x3,x1; mov x4,#0; CMP; REPLY; END
a register that a call out leaves | later reg | NIL; CMP; REVEAL; RET | NIL; CMP; REVEAL; RET
a vector register that a call out leaves | later vec | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
the stack that a call out leaves | later stack | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
the flags that a call out leaves | later flag | NIL; CMP; REVEAL; ret | NIL; CMP; REVEAL; ret
the address of the input of a hash call | | B; ARGS; lea (%rsi,%r10),%rax; HASH; END | B; ARGS; add x10,x1,x9; HASH; END
the length of the input | | ARGS; movzbl 56(%rsi),%ecx; HASH; END | ARGS; ldrb w11,[x1,#56]; HASH; END
the address of the output | | B; ARGS; lea (%rsi,%r10),%rdx; HASH; END | B; ARGS; add x12,x1,x9; HASH; END
the length of the output | | ARGS; movzbl 56(%rsi),%r11d; HASH; mov %r11,(%rsi); END | ARGS; ldrb w13,[x1,#56]; HASH; str x13,[x1]; END
the word at fp | | L; mov %r10,(%r15); ARGS; HASH; mov %r11,(%r15); END | L; str x9,[x28]; ARGS; HASH; str x13,[x28]; END
the output, left in the workspace | | ARGS; mov $8,%r11d; HASH; END | ARGS; mov x13,#8; HASH; END
a register that a hash call leaves | later reg | ARGS; HASH; RET | ARGS; HASH; RET
the workspace that a hash call leaves | later work | ARGS; HASH; END | ARGS; HASH; END
a branch on flags from the start | start flag | je 1f; 1: END | b.eq 1f; 1: END
a branch after arithmetic | | L; sub $1,%r10; je 1f; 1: END | L; subs x9,x9,#1; b.eq 1f; 1: END
a branch on a flag that the model leaves open | later flag | imul %r11,%rax; je 1f; 1: END |
flags from the start at the return | start flag | ret | ret
flags from the start at a call out | start flag | NIL; REVEAL; END | NIL; REVEAL; END
a preserved register at a call out | | push %r12; mov 56(%rsi),%r12; push %rbx; NIL; CMP; REVEAL; pop %rbx; pop %r12; END | str x20,[sp,#-16]!; ldr x20,[x1,#56]; NIL; CMP; REVEAL; ldr x20,[sp],#16; END
the upper half of a vector register at the return | | L; pxor %xmm1,%xmm1; movq %r10,%xmm0; punpcklqdq %xmm0,%xmm1; movdqa %xmm1,%xmm0; pxor %xmm1,%xmm1; END | L; str x9,[x1,#8]; ldr q0,[x1]; str xzr,[x1,#8]; END
a copy of a register that does not show | start side | | mov x9,x18; RET
a copy of an upper half | start high | | mov v0.16b,v8.16b; END
a copy that a call out leaves there | later side | | NIL; CMP; REVEAL; mov x9,x18; RET
the same for an upper half | later high | | NIL; CMP; REVEAL; mov v0.16b,v8.16b; END
a vector that is pushed | | | L; dup v0.2d,x9; str q0,[sp,#-16]!; eor v0.16b,v0.16b,v0.16b; add sp,sp,#16; str q0,[sp,#-16]!; add sp,sp,#16; END
PF and AF at the return | | L; cmp $-1,%r10; mov $0,%r10d; ret |
PF and AF at a call out | | L; cmp $-1,%r10; mov $0,%r10d; NIL; REVEAL; END |
PF and AF after arithmetic | later parity | xor %eax,%eax; ret |
PF and AF from the start | start parity | ret |
PF and AF that a call out leaves | later parity | NIL; CMP; REVEAL; ret |
''', 'quiet': '''
the input is left alone | | RET | RET
registers are cleared | start reg | END | END
arithmetic | | L; add $5,%r10; xor 56(%rsi),%r10; sub 56(%rsi),%r10; shl $3,%r10; imul %r10d,%r10d; END | L; add x10,x9,x9; eor x10,x10,x9; sub x10,x10,x9; lsl x10,x10,#3; mul w10,w10,w9; END
a choice without a branch | | L; cmp $1,%r10; cmove %r10,%r11; sete %al; END | L; cmp x9,#1; csel x10,x9,x10,eq; cset x11,eq; END
vector arithmetic | start vec | paddq %xmm0,%xmm0; pmullw %xmm0,%xmm0; psllq $3,%xmm0; pxor %xmm0,%xmm0; END | add v0.2d,v0.2d,v0.2d; mul v0.8h,v0.8h,v0.8h; shl v0.2d,v0.2d,#3; eor v0.16b,v0.16b,v0.16b; END
a store that is overwritten | | L; mov %r10,(%rsi); mov %rbx,(%rsi); END | L; str x9,[x1]; str x19,[x1]; END
the private part of a reply | | lea 56(%rsi),%rcx; mov $8,%r8d; mov $0,%edx; CMP; REPLY; END | add x3,x1,#56; mov x4,#8; mov x2,#0; CMP; REPLY; END
a register is cleared after a call out | later reg | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
a call out leaves the workspace alone | later work | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
a call out leaves the preserved registers alone | later kept | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
a hash of the secret, cleared | | ARGS; mov $8,%r11d; HASH; mov %r11,(%rsi); END | ARGS; mov x13,#8; HASH; str x13,[x1]; END
a return without a comparison | | ret | ret
a register that does not show, at the return | start side | END | END
an upper half at the return | start high | END | END
the mode at the return | start mode | END | END
a register that does not show, at a call out | start side | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
a register that does not show, after a call out | later side | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
an upper half after a call out | later high | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
a call out leaves rbp and d8 alone | later low | NIL; CMP; REVEAL; END | NIL; CMP; REVEAL; END
a hash call leaves them alone | later low | ARGS; HASH; END | ARGS; HASH; END
a write that keeps or clears the upper part | start wide | pxor %xmm0,%xmm0; END | eor v0.16b,v0.16b,v0.16b; END
a move through a vector register | | movq 56(%rsi),%xmm0; movq %xmm0,%r10; pxor %xmm0,%xmm0; END | L; dup v0.2d,x9; eor v0.16b,v0.16b,v0.16b; END
sp is raised without a pop | | push %rbx; lea 8(%rsp),%rsp; END | str x19,[sp,#-16]!; add sp,sp,#16; END
rbp or x29 is used and given back | | push %rbp; mov $1,%ebp; pop %rbp; END | str x29,[sp,#-16]!; mov x29,#1; ldr x29,[sp],#16; END
d8 is used and given back | | | str x19,[x1]; ldr q8,[x1]; str xzr,[x1]; ldr q8,[x1]; END
PF and AF after a comparison | later parity | NIL; CMP; REVEAL; END |
a landing pad | | endbr64; END | bti c; END
a copy of rbp or d8 after a call out | later low | NIL; CMP; REVEAL; mov %rbp,%r10; RET | NIL; CMP; REVEAL; str d8,[x1]; END
''', 'wild': '''
an unknown instruction | | ud2; END | udf #0; END
a store to the input | | mov %rbx,56(%rsi); END | str x19,[x1,#56]; END
a store that ends past the workspace | | mov %rbx,52(%rsi); END | add x9,x1,#52; str x19,[x9]; END
a store to the code | | lea 1f(%rip),%rax; mov %bl,(%rax); END; 1: ret | adr x9,1f; strb w19,[x9]; END; 1: ret
a store to the stack | | mov %rbx,-8(%rsp); END | str x19,[sp,#-16]!; str x19,[sp]; ldr x19,[sp],#16; END
a load from the stack | | mov -8(%rsp),%rax; END | str x19,[sp,#-16]!; ldr x9,[sp]; ldr x19,[sp],#16; END
a load past the input | | mov 57(%rsi),%rax; END | add x9,x1,#57; ldr x9,[x9]; END
a load below the workspace | | mov -1(%rsi),%rax; END | sub x9,x1,#1; ldr x9,[x9]; END
a call into the workspace | | mov $0xC3,%eax; mov %rax,(%rsi); call *%rsi; END | mov x9,#0x03C0; movk x9,#0xD65F,lsl #16; str x9,[x1]; mov x11,x30; blr x1; mov x30,x11; END
an instruction that is not aligned | | | adr x9,1f+2; mov x11,x30; blr x9; mov x30,x11; END; 1: .short 0; ret; .short 0
a division by zero | | mov $0,%edx; div %r11; END |
a quotient that is too large | | mov $7,%edx; mov $7,%r11d; div %r11; END |
a push past the stack | | push %rbx; push %rbx; push %rbx; push %rbx; push %rbx; lea 40(%rsp),%rsp; END | str x19,[sp,#-16]!; str x19,[sp,#-16]!; str x19,[sp,#-16]!; add sp,sp,#48; END
a pop above the stack | | lea (%rsp),%r11; pop %rax; pop %rcx; push %rcx; push %rax; END | ldr x9,[sp],#16; str x9,[sp,#-16]!; END
a return with a preserved register changed | | mov $1,%ebx; END | mov x19,#1; END
a return with fp changed | | mov $1,%r15d; END | mov x28,#1; END
a return with sp changed | | mov $500,%eax; push %rax; END | str x19,[sp,#-16]!; END
a call out with another context | | NIL; CMP; push %rbx; mov 8(%rdi),%rax; call *%rax; pop %rbx; END | NIL; CMP; mov x11,x30; ldr x10,[x0,#8]; blr x10; mov x30,x11; END
a call out with sp not aligned | | NIL; CMP; push %rbx; REVEAL; pop %rbx; END |
a reveal past the input | | IN; mov $9,%edx; CMP; REVEAL; END | IN; mov x2,#9; CMP; REVEAL; END
a reveal of part of a word | | IN; mov $3,%ecx; CMP; REVEAL; END | IN; mov x3,#3; CMP; REVEAL; END
a private reply past the input | | IN; lea (%rsi),%rcx; mov $9,%r8d; CMP; REPLY; END | IN; mov x3,x1; mov x4,#9; CMP; REPLY; END
a hash of more than the input | | ARGS; mov $9,%ecx; HASH; END | ARGS; mov x11,#9; HASH; END
a hash that is written over the input | | ARGS; lea (%rax),%rdx; mov $8,%r11d; HASH; END | ARGS; mov x12,x10; mov x13,#8; HASH; END
a hash call with fp below the workspace | | push %r15; lea -8(%rsi),%r15; ARGS; HASH; pop %r15; END | str x28,[sp,#-16]!; sub x28,x1,#8; ARGS; HASH; ldr x28,[sp],#16; END
a preserved register that a hash call leaves | later kept | ARGS; HASH; END | ARGS; HASH; END
sp is lowered without a push | | lea -8(%rsp),%rsp; lea 8(%rsp),%rsp; END | sub sp,sp,#16; add sp,sp,#16; END
sp is lowered by a load | | | ldr x9,[sp,#-16]!; add sp,sp,#16; END
a push above the new sp | | | str x9,[sp,#-16]!; str x9,[sp],#-16; add sp,sp,#32; END
a push of more than sp moves | | | str x9,[sp,#-16]!; str q0,[sp,#-8]!; add sp,sp,#24; END
a pop of more than sp moves | | | str x9,[sp,#-16]!; ldr q0,[sp],#8; add sp,sp,#8; END
a pop away from sp | | | str x9,[sp,#-16]!; str x9,[sp,#-16]!; ldr x9,[sp,#16]!; add sp,sp,#16; END
sp is raised past the stack | | lea (%rsp),%r11; lea 16(%rsp),%rsp; mov $500,%eax; lea (%r11),%rsp; END | add sp,sp,#16; str x9,[sp,#-16]!; END
an access through sp that is not aligned | | | str x9,[sp,#-16]!; add sp,sp,#8; ldr x9,[sp],#8; END
an instruction that ends past the code | | lea 8(%rsp),%rsp; CMP; .balign 16,0x90; .byte 0xe9; .short 500-(1f-h)-2; 1: |
a write to a register that does not show | | | mov x18,#1; END
a write to an upper half | | | str x19,[x1,#8]; ldr q8,[x1]; str xzr,[x1,#8]; END
a write that clears an upper half | start high | | eor v8.16b,v8.16b,v8.16b; END
a write to the mode | | mov %rbx,(%rsi); ldmxcsr (%rsi); END | msr dit,#1; END
a return with rbp, x29 changed | | mov $1,%ebp; END | mov x29,#1; END
a return with d8 changed | | | str x19,[x1]; ldr q8,[x1]; str xzr,[x1]; END
a vector shift by a register | | vpsllvd %xmm0,%xmm0,%xmm0; END | ushl v0.4s,v0.4s,v0.4s; END
a wide vector product | | vpmuludq %xmm0,%xmm0,%xmm0; END | mul v0.4s,v0.4s,v0.4s; END
a widening vector product | | | umull v0.2d,v0.2s,v0.2s; END
a call through memory | | lea 1f(%rip),%rax; mov %rax,(%rsi); call *(%rsi); END; 1: ret |
a carry chain | | adc %rbx,%rax; END | adc x9,x9,x9; END
a mask register | | kmovw %k1,%r10d; END | mla z0.d,p0/m,z1.d,z2.d; END
a prefetch | | prefetcht1 (%rsi); END | prfm pldl1keep,[x1]; END
a signed return address | | | paciasp; END
an authenticated return address | | | autiasp; END
a push that moves sp by 32 | | | str xzr,[sp,#-32]!; add sp,sp,#32; END
a push of one byte | | | strb wzr,[sp,#-16]!; ldr x10,[sp],#16; END
a pop of 16 bytes | | | str xzr,[sp,#-16]!; ldr q0,[sp],#16; END
'''}
def assemble(triple, macros, code):
    words = []
    for w in code.split(';'):
        label, _, rest = w.strip().rpartition(': ')
        words.append((label + ': ' if label else '') + macros.get(rest, rest))
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['llvm-mc', '-triple=' + triple, '-mattr=+dit,+sve,+pauth,+bti' if triple[0] == 'a' else '-mattr=+avx512vl', '-filetype=obj', '-o', d + '/o'], input='h: .long 0; ' + '; '.join(words) + '\n', text=True, check=True)
        o = open(d + '/o', 'rb').read()
    at, (n, ) = int.from_bytes(o[40:48], 'little'), [int.from_bytes(o[60:62], 'little')]
    heads = [o[at + 64 * i:at + 64 * i + 64] for i in range(n)]
    assert not any(h[4] in (4, 9) for h in heads), code
    h = next(h for h in heads if h[4] == 1 and h[8] == 6)
    off, size = int.from_bytes(h[24:32], 'little'), int.from_bytes(h[32:40], 'little')
    return o[off + 4:off + size]
t = 'import Pins.ProbeDef\n/-! Small programs for both processors, written by tools/probes.py, which holds their assembler text. -/\nnamespace MlDsa.Probe\n'
for name, rows in LISTS.items():
    t += 'def %s : Bool → List Probe\n' % name
    for i, (triple, macros) in enumerate((('x86_64-linux-gnu', X), ('aarch64-linux-gnu', A))):
        l = []
        for row in rows.strip().split('\n'):
            what, spot, *code = map(str.strip, row.split('|'))
            if code[i]:
                b, (when, where) = assemble(triple, macros, code[i]), (spot or 'start none').split()
                l.append('    -- %s\n    ⟨%s, .%s, %d, 0x%x⟩' % (what, str(when == 'start').lower(), where, len(b), int.from_bytes(b, 'little')))
        t += '  | %s => [\n%s]\n' % (('false', 'true')[i], ',\n'.join(l))
t += 'end MlDsa.Probe\n'
p = os.path.dirname(os.path.dirname(os.path.realpath(__file__))) + '/common/Pins/Probes.lean'
if '--write' in sys.argv: open(p, 'w').write(t)
same = open(p).read() == t
print('PASSED' if same else 'FAILED: Probes.lean is not what is assembled'); sys.exit(not same)
