#!/usr/bin/env python3
"""needs.py TOOL [FILE.S..]: tests Features.lean.  TOOL is the compiled NeedsTest.main (needs.sh builds it).
1. the places of the features against the cpuid.h of gcc and of clang, and against what the system says of this processor;
2. every listed form of the model's tests and every form of the files, vector forms also with {evex}: GNU as takes it with the needed features alone and
   makes the same bytes; neither GNU as nor LLVM encodes it by EVEX unless AVX-512 is needed;
3. this processor runs every form whose features it has.  SEED=mnemonic:feature drops a feature, as a control."""
import collections, os, re, subprocess, sys, tempfile
here, tool, files = os.path.dirname(os.path.abspath(__file__)), sys.argv[1], sys.argv[2:]
files = files or [here + '/../../../' + f for f in ('Small/X86/machine.S', 'GoSmall/Asm/ifma.S', 'GoSmall/Asm/avx2.S')]
run = lambda *a, **k: subprocess.run(a, capture_output=True, text=True, **k)
t, bad = tempfile.mkdtemp(), []
AS = dict(bmi1='bmi', ifma='avx512ifma', vbmi='avx512vbmi', vbmi2='avx512_vbmi2', avxifma='avxifma')
HEAD = dict(lzcnt='ABM', bmi1='BMI', ifma='AVX512IFMA', vbmi='AVX512VBMI', vbmi2='AVX512VBMI2', avxifma='AVXIFMA', prfchw='PRFCHW')
FLAG = dict(lzcnt='abm', prfchw='3dnowprefetch', ifma='avx512ifma', vbmi='avx512vbmi', vbmi2='avx512_vbmi2')

place = {l.split()[0]: tuple(map(int, l.split()[1:])) for l in run(tool).stdout.splitlines()}
leaf, reg, said = (1, 0), None, {}
for l in open(run('gcc', '-print-file-name=include/cpuid.h').stdout.strip()):
    if m := re.search(r'\(%eax == (\w+)(, %ecx == (\d))?\)', l): leaf = int(m[1], 0), int(m[3] or 0)
    if m := re.match(r'/\* %e([abcd])x \*/', l): reg = 'abcd'.index(m[1])
    if m := re.match(r'#define bit_(\w+)\s+\(1u? << (\d+)\)', l): said.setdefault(m[1], (*leaf, reg, int(m[2])))
if said['AVXIFMA'][0] == 1: said['AVXIFMA'] = (7, 1) + said['AVXIFMA'][2:]      # before gcc 14 the bits of leaf 7, subleaf 1 have no section of their own
bad += ['place of %s by gcc' % f for f, p in place.items() if said.get(HEAD.get(f, f.upper())) != p[:4]]
said = {}
for l in open(run('clang', '-print-resource-dir').stdout.strip() + '/include/cpuid.h'):
    if m := re.match(r'/\* Features in %e([abcd])x for leaf (\w+)( sub-leaf (\d))?', l): leaf, reg = (int(m[2], 0), int(m[4] or 0)), 'abcd'.index(m[1])
    if m := re.match(r'#define bit_(\w+)\s+(0x\w+)', l): said.setdefault(m[1], (*leaf, reg, int(m[2], 16).bit_length() - 1))
bad += ['place of %s by clang' % f for f, p in place.items() if said.get(HEAD.get(f, f.upper())) != p[:4]]
open(t + '/id.c', 'w').write('#include <cpuid.h>\n#include <stdio.h>\nint main(void) { unsigned r[4], x, d; __asm__("xgetbv" : "=a"(x), "=d"(d) : "c"(0));\n' + ''.join(
    'if (__get_cpuid_count(%du, %d, r, r + 1, r + 2, r + 3) && (r[%d] >> %d & 1) && (x & %d) == %d) puts("%s");\n' % (*p, p[4], f) for f, p in place.items()) + '}\n')
run('gcc', '-o', t + '/id', t + '/id.c', check=True)
has = set(run(t + '/id').stdout.split())
flags = set(re.search(r'^flags\s*: (.*)', open('/proc/cpuinfo').read(), re.M)[1].split())
bad += ['the system says otherwise of ' + f for f in place if (f in has) != (FLAG.get(f, f) in flags) and f != 'avxifma']      # which Linux does not list

forms = [l for s in ('scalar_forms.py', 'vector_forms.py') for l in run('python3', here + '/../../../../../../000015-processor-model/test/x86/' + s).stdout.splitlines()]
seen = {}
for p in files:
    for l in re.sub(r'/\*.*?\*/', '', open(p).read(), flags=re.S).split('\n'):
        l = re.sub(r'^[\w.$]+:', '', l.split('#')[0].strip()).strip()
        if not l or l[0] == '.' or l.startswith('FASTP_'): continue
        l = re.sub(r'[^\s,{}]*\(%rip\)', 'D(%rip)', re.sub(r'^(call\w*|j[a-z]+)\s+.*', r'\1 T', l))
        key = re.sub(r'%([xyz]mm)(\d+)', lambda m: m[1] + 'lh'[int(m[2]) > 15], re.sub(r'[-+*\w]*\(.*?\)|\$[-\w]+|%[re]\w+|%k\d', lambda m: m[0][0] if m[0][0] in '$%' else 'M', l))
        seen.setdefault(' '.join(key.split()), l)
used = set(seen.values())
forms = list(dict.fromkeys(forms + list(used) + ['endbr64', 'lfence']))
forms += ['{evex} ' + l for l in forms if l.startswith('v')]


def assemble(lines, march=None):
    """the bytes of each line, or None"""
    open(t + '/a.s', 'w').write(''.join(l + '\n' for l in lines) + 'D:\nT:\n')
    r = run('as', *(['-march=' + march] if march else []), '-al', '--listing-lhs-width=4', '-o', t + '/a.o', t + '/a.s')
    no = {int(x) for x in re.findall(r'a\.s:(\d+): Error', r.stderr)}
    got = {int(m[1]): m[2].replace(' ', '') for m in re.finditer(r'^ *(\d+) [0-9a-f?]{4,} ([0-9A-F? ]+?)\s*\t', r.stdout, re.M)}
    return [None if n in no else got.get(n) for n in range(1, len(lines) + 1)]


forms = [l for l, b in zip(forms, assemble(forms)) if b]
open(t + '/forms', 'w').write(''.join(l + '\n' for l in forms))
said = run(tool, t + '/forms').stdout.splitlines()
assert len(said) == len(forms)
bad += ['not listed: ' + l for l, s in zip(forms, said) if s in ('unlisted', 'unread') and l in used]      # the shared model has further forms
seed = os.environ.get('SEED', ':').split(':')
groups = collections.defaultdict(list)
for l, s in zip(forms, said):
    if s.startswith('needs'):
        n = [f for f in s.split()[1:] if not (l.split()[0] == seed[0] and f.startswith(seed[1]))]
        groups[tuple(n)].append(l)
march = lambda n: '+'.join(['generic64', 'ibt'] + [AS.get(f, f) for f in n])
evex = lambda b: re.match(r'(67|2E|64|65)*62', b.upper())
loose = collections.Counter()
for n, ls in groups.items():
    free, tight = assemble(ls), assemble(ls, march(n))
    lu = [l for l in ls if l in used]
    if 'avx512f' not in n and lu:      # the crate assembles the files by LLVM
        open(t + '/u.s', 'w').write(''.join(l + '\n' for l in lu) + 'D:\nT:\n')
        bad += ['EVEX by LLVM in the files, among the forms that need %s' % (n,)] * ('encoding: [0x62' in run('llvm-mc', '-triple=x86_64', '-show-encoding', t + '/u.s').stdout)
    bad += ['GNU as with %s: %s' % (march(n), l) for l, a, b in zip(ls, free, tight) if a != b]
    open(t + '/l.s', 'w').write(''.join(l + '\n' for l in ls) + 'D:\nT:\n')
    out = run('llvm-mc', '-triple=x86_64', '-show-encoding', t + '/l.s').stdout
    llvm = re.findall(r'encoding: \[(\w+)', out)
    if 'avx512f' not in n:
        bad += ['EVEX by GNU as: ' + l for l, a in zip(ls, free) if evex(a)] 
        notes = ['EVEX by LLVM: ' + ' '.join(l.split('#')[0].split()) for l in out.splitlines() if 'encoding: [0x62' in l]
        if notes: print(*notes, sep='\n')
    if n: loose[n] = sum(b is not None and a == b for a, b in zip(free, assemble(ls, march(n) + '+no' + AS.get(n[0], n[0]))))
    print('%6d forms (%d by LLVM) need %s; %d are taken without %s' % (len(ls), len(llvm), ' '.join(n) or 'nothing', loose[n], n[0] if n else '-'))

mine = [l for n, ls in groups.items() if set(n) <= has for l in ls if not re.match(r'j|call|ret|ud2|int3|leave|rep|pop|push|(\{evex\} )?v?ldmx', l) and not re.search(r'\bT\b|%[re]?sp\b', l)]
open(t + '/s.s', 'w').write('.text\n' + ''.join(
    's%d: lea B(%%rip),%%rsi; mov %%rsi,%%rdi; mov %%rsi,%%rbx; mov %%rsi,%%rbp; mov %%rsi,%%r12; mov %%rsi,%%r13; mov %%rsi,%%r10; mov %%rsi,%%r11; mov %%rsi,%%r14; mov %%rsi,%%r15; mov %%rsi,%%rsp; xor %%eax,%%eax; xor %%ecx,%%ecx;'
    ' xor %%edx,%%edx; xor %%r8d,%%r8d; xor %%r9d,%%r9d\n%s\nhlt\n' % (i, l) for i, l in enumerate(mine)) +
    '.section .rodata\n.globl stubs\nstubs: ' + ''.join('.quad s%d\n' % i for i in range(len(mine))) + '.bss\n.p2align 6\n.skip 1 << 20\nB:\nD: .skip 1 << 20\n.section .note.GNU-stack,"",@progbits\n')
open(t + '/r.c', 'w').write(r'''#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
extern void (*stubs[])(void);
static sigjmp_buf j; static char alt[65536];
static void h(int s) { siglongjmp(j, s); }
int main(void) {
  stack_t a = {alt, 0, sizeof alt}; struct sigaction s = {0}; sigaltstack(&a, 0);
  s.sa_handler = h; s.sa_flags = SA_ONSTACK | SA_NODEFER;
  sigaction(SIGILL, &s, 0); sigaction(SIGSEGV, &s, 0); sigaction(SIGFPE, &s, 0); sigaction(SIGBUS, &s, 0); sigaction(SIGTRAP, &s, 0);
  for (volatile int i = 0; i < N; i++) { int r = sigsetjmp(j, 1); if (!r) stubs[i](); else if (r == SIGILL) printf("%d\n", i); }
  puts("end");
}''')
r = run('gcc', '-no-pie', '-DN=%d' % len(mine), '-o', t + '/r', t + '/r.c', t + '/s.s')
assert not r.returncode, r.stderr[:2000]
out = run(t + '/r').stdout.split()
assert out[-1:] == ['end']
bad += ['this processor does not run ' + mine[int(i)] for i in out[:-1]]
print(re.search(r'^model name\s*: (.*)', open('/proc/cpuinfo').read(), re.M)[1], 'has', *sorted(has), '; ran', len(mine), 'forms')
print('%d forms, %d of them from the files; %d differences' % (len(forms), len(used), len(bad)), *bad[:40], sep='\n')
sys.exit(bool(bad))
