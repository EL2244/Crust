#!/usr/bin/env python3
"""Tests loads.awk: each form of instruction gives the same registers, flags and memory before and after, on random states, whichever
registers are free; loads.py accepts the result and refuses the original; forms that cannot be made safe stop the build."""
import os, subprocess as sp, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sized = lambda ops, text: [text.format(op=o + s, r=r) for o in ops.split() for s, r in zip('bwlq', ('%cl', '%cx', '%ecx', '%rcx'))]
FORMS = sized('mov add adc sub sbb and or xor cmp test', '{op}\t8(%rdi,%rsi,8), {r}') + sized('add adc sub sbb and or xor cmp', '{op}\t{r}, -8(%rdi)') \
    + sized('add and cmp test', '{op}\t$5, (%rdi)') + sized('inc dec neg not shl shr sar rol ror mul imul', '{op}\t(%rdi)') \
    + sized('shl shr sar rol', '{op}\t%cl, (%rdi)') + sized('shr', '{op}\t$3, (%rdi)') + sized('xchg', '{op}\t{r}, (%rdi)') \
    + [f'mov{k}{a}{b}\t3(%rdi), {r}' for k in 'sz' for a, b, r in (('b', 'w', '%r8w'), ('b', 'l', '%r8d'), ('b', 'q', '%rdx'), ('w', 'l', '%edx'), ('w', 'q', '%r9'))] \
    + [f'{o}{s}\t(%rdi), {r}' for o in 'popcnt tzcnt lzcnt cmova cmovne imul bsf'.split() for s, r in (('w', '%dx'), ('l', '%r9d'), ('q', '%r8'), ('', '%edx'), ('', '%r8'))] \
    + [f'{o}\t{r}, (%rdi), {t}' for o in 'sarx shrx shlx bzhi bextr'.split() for r, t in (('%ecx', '%ecx'), ('%rdx', '%r9'))] + '''movslq	(%rdi), %rdi
movq	(%rdi), %rdi
movzbl	(%rdi,%rsi), %esi
movb	(%rdi), %ah
addb	%dh, (%rdi)
imulq	$77, (%rdi), %rcx
imull	$77, (%rdi), %r8d
andn	(%rdi), %rcx, %rcx
rorx	$9, (%rdi), %edx
mulx	(%rdi), %rcx, %r8
pext	(%rdi), %rcx, %r8
movbeq	(%rdi), %rcx
btq	$40, (%rdi)
btcq	$63, (%rdi)
btsl	$3, (%rdi)
addq	$70, %rsi;btq	%rsi, (%rdi)
subq	%fs:40, %rcx
movq	%fs:40, %rax
movq	word(%rip), %rax
cmpl	$7, word+4(%rip)
movq	word@GOTPCREL(%rip), %rax
pushq	(%rdi);popq	%rcx
pushq	%rcx;pushq	(%rsp);popq	%rdx;popq	%r8
pushq	%rcx;popq	(%rdi)
pushq	%rbp;movq	%rsp, %rbp;subq	$40, %rsp;leave
xorl	%edx, %edx;orq	$1, (%rdi);divq	(%rdi);cmpq	%rax, %rdx
call	*entry(%rip)
jmp	*other@GOTPCREL(%rip)
lodsb
rep lodsb
pushfq;popfq
vptest	(%rdi), %xmm7
rep bsfq	(%rdi), %rdx
pushq	%rbp;popq	%rbp
1:	movq	(%rdi), %rdx
movq	8(%rdi), %rax	# a comment with (%rax)'''.split('\n')
KEPT = '''movq	%rcx, (%rdi)
movb	$1, (%rdi)
seta	(%rdi)
leaq	8(%rdi,%rsi,4), %rax
vmovq	(%rdi), %xmm1
vpextrb	$1, %xmm7, (%rdi)
orq	$0, (%rsp)
fstp	%st(0)
call	other@PLT'''.split('\n')
USES = {'fixed': '', 'free': '', 'r11': '\tmovq\t%r11, %r11\n', 'both': '\txchgq\t%r10, %r11\n', 'vector': '\tvmovdqa\t%xmm15, %xmm15\n'}
DRIVER = r'''#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint64_t r[16], flags, v[2], memory[8]; } state; /* rax rcx rdx rbx rsp rbp rsi rdi r8 .. r15 */
const uint64_t word = 0x123456789abcdef;
void other(void), (*entry)(void) = other, step(void *f, state *s);
#define EACH(m) m(rax, 0) m(rcx, 1) m(rdx, 2) m(rbp, 5) m(rsi, 6) m(rdi, 7) m(r8, 8) m(r9, 9) m(r10, 10) m(r11, 11)
#define IN(r, i) "mov " #i "*8(%rbx), %" #r ";"
#define OUT(r, i) "mov %" #r ", " #i "*8(%rbx);"
__asm__(".globl other; other: not %rcx; ret; step: push %rbx; push %rbp; push %r12; mov %rdi, %r12; mov %rsi, %rbx; vmovdqu 136(%rbx), %xmm15; vmovdqa %xmm15, %xmm7; push 128(%rbx); popf;"
        EACH(IN) "call *%r12; pushf; pop 128(%rbx); vmovdqu %xmm15, 136(%rbx); mov %rsp, 32(%rbx);" EACH(OUT) "pop %r12; pop %rbp; pop %rbx; ret");
extern void *before[], *after[];
int main(int argc, char **argv) {
  int bad = 0, n = atoi(argv[1]), r10 = atoi(argv[2]), r11 = atoi(argv[3]), v = atoi(argv[4]);
  static state s, a;
  for (int f = 0; f < n; f++)
    for (int i = 0; i < 300; i++) {
      state start;
      for (uint64_t *p = start.r; p < (uint64_t *)(&start + 1); p++) *p = ((uint64_t)rand() << 42 ^ (uint64_t)rand() << 21 ^ rand()) >> (rand() % 3 ? 0 : rand() % 64);
      start.flags = 0x202 | (start.flags & 0x8d5), start.r[6] = strstr(argv[5 + f], "lods") ? (uintptr_t)s.memory : start.r[6] % 3, start.r[7] = (uintptr_t)(s.memory + 2);
      if (strstr(argv[5 + f], "rep lods")) start.r[1] %= 9;
      s = start, step(before[f], &s), a = s, s = start, step(after[f], &s);
      if (!r10) s.r[10] = a.r[10];
      if (!r11 || strstr(argv[5 + f], "*")) s.r[11] = a.r[11];
      if (!v) s.v[0] = a.v[0], s.v[1] = a.v[1];
      if (memcmp(&a, &s, sizeof s)) { printf("differs: %s\n", argv[5 + f]), bad = 1; break; }
    }
  return bad;
}'''


def text(name, forms, uses):
    body = ''.join(f'{name}{i}:\n\t.cfi_startproc\n{uses}\t' + f.replace(';', '\n\t').replace('1:', '\n1:') + '\n\tret\n\t.cfi_endproc\n\t.size\t' + f'{name}{i}, .-{name}{i}\n' for i, f in enumerate(forms))
    return f'\t.text\n{body}\t.data\n\t.globl\t{name}\n{name}:\n' + ''.join(f'\t.quad\t{name}{i}\n' for i in range(len(forms))) + '\t.section\t.note.GNU-stack,"",@progbits\n'
rewrite = lambda s, fixed='': sp.run(['awk', '-v', f'fixed={fixed}', '-f', HERE + '/loads.awk'], input=s, capture_output=True, text=True)

bad = 0
with tempfile.TemporaryDirectory() as d:
    def assembled(name, s):
        sp.run(['cc', '-c', '-xassembler', '-o', f'{d}/{name}.o', '-'], input=s, text=True, check=True)
        r = sp.run([sys.executable, HERE + '/loads.py', f'{d}/{name}.o'], capture_output=True, text=True)
        assert r.returncode == bool(r.stdout) and not r.stderr, r.stderr  # also an object without code
        return r.stdout.splitlines()
    open(d + '/driver.c', 'w').write(DRIVER)
    for mode, uses in USES.items():
        found = assembled('before', text('before', FORMS + KEPT, uses)), assembled('after', rewrite(text('after', FORMS + KEPT, uses), mode == 'fixed' or '').stdout)
        missed = [f for i, f in enumerate(FORMS) if not any(f' before{i} ' in line for line in found[0])]
        sp.run(['cc', '-O1', '-o', d + '/driver', d + '/driver.c', d + '/before.o', d + '/after.o'], check=True)
        kept = [mode != 'r11', mode in ('r11', 'both'), mode == 'vector']
        wrong = sp.run([d + '/driver', str(len(FORMS + KEPT)), *(str(int(k)) for k in kept), *FORMS, *KEPT]).returncode
        print(f'{mode}: {len(FORMS + KEPT)} forms; loads.py finds {len(found[0])} loads before and {len(found[1])} after', *missed)
        bad |= wrong or len(found[1]) or len(missed)
    bad |= rewrite(text('k', KEPT, '')).stdout != text('k', KEPT, '')
    bad |= 'xmm' in rewrite(text('verify4', ['nop'] * 4 + FORMS[:1], '')).stdout or 'xmm' not in rewrite(text('verify4', ['nop'] * 5 + FORMS[:1], '')).stdout
    for f in 'jmp\t*(%rdi,%rsi,8)', 'notrack jmp\t*(%rdi)', 'nop\nk.cold:', ';'.join(f'vzeroall\t# %xmm{i}' for i in range(16)):
        bad |= not rewrite(text('k', [f], USES['both'])).returncode
    bad |= '%r11, %r11' in rewrite(text('k', ['cmpq\t%fs:112, %r11'], ''), 1).stdout
    planted = 'movq\t16, %rax', 'addq\t16, %rax', 'call\t*(%rax);lfence', 'movq\t(%rax), %rax;lfence', 'orq\t$0, (%rax)'
    bad |= len(assembled('planted', text('k', planted, ''))) != len(planted) or len(assembled('mended', rewrite(text('k', planted, '')).stdout))
sys.exit(bool(bad))
