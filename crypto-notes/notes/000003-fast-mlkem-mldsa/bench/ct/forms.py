#!/usr/bin/env python3
"""forms.py [PROCESSES | FILE..]: does the time of an instruction of the assembly depend on its operands, on this core?

Each register form that computes on data is run in bursts of 16 between fences, in the mode that the library sets,
with operands of one class. Printed: the largest difference in cycles per burst between a class and random operands, its
standard error over processes, and the class. A form differs beyond 0.3 cycles and 6 standard errors. The control must differ.
DEFAULT_MXCSR=1 runs under the default MXCSR. RUN is a command prefix, such as taskset -c 3.
For another machine: FOR names its architecture and CPU flags (FOR='aarch64 sha3'), forms.py 0 writes code/build/forms.c,
and forms.py FILE.. judges the output of the program built from it, one file for each process."""
import glob, os, platform, re, statistics as st, subprocess as sp, sys

CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../code')
flags = os.environ.get('FOR') or platform.machine() + (open('/proc/cpuinfo').read() if sys.platform == 'linux' else ' sha3')
X86, args = flags.startswith('x86_64'), sys.argv[1:] or ['8']
CLASSES = ['random', 'random again', 'zero', 'ones', 'below 3329', 'below 2^23', 'signed small', 'top bits', 'one bit']
SKIP = r'v?mov(?!s[hl]dup|mskp)|kmov|j|call|ret|push|pop[q ]|lea|cmp|test|nop|lfence|v?ldmx|v?stmx|vzero|prefetch|xchg' if X86 else \
    r'ld|st|b\b|b\.|bl|cb|tb[nz]|ret|mrs|msr|isb|dsb|prfm|movi|movz|movk|nop|hint|FASTP|cmp|cmn|tst|cs|ccmp|adr'
NEEDS = {r'avx512\.|zen': 'avx512_vbmi2', 'avx512y': 'avx512vl', 'sha3|v2|apple': ' sha3', 'edge': 'no data'}  # CPU flag that each file needs


def form(line):
    """The instruction with R as the number of its destination register and fixed numbers for its sources."""
    op, _, rest = line.strip().partition(' ')
    if not op or re.match(SKIP, op) or not op[0].islower() or op.endswith(':') or 'sp' in rest.replace('%rsp)', ''):
        return None
    args = [a.strip() for a in re.split(r',(?![^(]*\))(?![^{]*})', rest.split('//')[0])]
    if X86:
        widths = re.findall(r'%([xyz])mm', rest)
        for i, a in enumerate(args):
            last = i == len(args) - 1
            if '(' in a:  # a register in place of memory
                if last or re.match(r'vpmov[sz]x|vp?broadcast|vinsert|vpinsr|vpexpand', op):
                    return None
                a = f'%{widths[0]}mm0' if widths else args[-1]
            a = re.sub(r'mm\d+', 'mmR' if last else f'mm{i}', a)
            a = re.sub(r'\{%k\d\}', '{%k1}', a) if '{' in a else re.sub(r'%k\d', '%kK' if last else '%k1', a)
            if re.fullmatch(r'%[re]?([abcd]x|[sd]i|bp)|%r\d+[dwb]?|%[a-d]l|%[sd]il', a):
                size = {'d': 'd', 'w': 'w', 'b': 'b', 'l': 'b'}.get(a[-1], '') if a[1] != 'e' else 'd'
                a = '%rR' + size if last else '%' + {'': 'r?x', 'd': 'e?x', 'w': '?x', 'b': '?l'}[size].replace('?', 'abcd'[i])
            args[i] = a
    else:
        for i, a in enumerate(args):
            if a.startswith('{'):
                n = len(re.findall(r'v\d+', a))
                a = '{' + ', '.join(f'v{k}.16b' for k in range(n)) + '}'
            else:
                a = re.sub(r'\b([vqdsbh])\d+', lambda m: m[1] + ('R' if i == 0 else str(i)), a)
                a = re.sub(r'\b([xw])\d+', lambda m: m[1] + ('R' if i == 0 else str(i + 3)), a)
            args[i] = re.sub(r'\[\d+\]', '[1]', a)
    # One immediate of each form is enough.
    return f'{op} {", ".join(args)}', re.sub(r'[$#]-?\w+', '#', f'{op} {", ".join(args)}')


forms, NEWLINE = {}, r'\n'
for path in glob.glob(f'{CODE}/asm/{"x86_64" if X86 else "aarch64"}/*.S'):
    runs = all(need in flags for p, need in NEEDS.items() if re.search(p, os.path.basename(path)))
    for line in sorted(set(open(path))) if runs else []:
        if f := form(line) if line.startswith('  ') else None:
            forms.setdefault(f[1], f[0])
forms = sorted(forms.values()) + (['CONTROL vsqrtpd %ymm0, %ymmR'] if X86 else ['CONTROL udiv xR, x4, x5'])

c = '#include "clock.h"\n#include "edge.h"\n#include "fastpq.h"\n#include <string.h>\n#include <unistd.h>\n'
for n, f in enumerate(forms):
    f = f.replace('CONTROL ', '')
    burst = lambda j: f.replace('R', str(8 + j % 8)).replace('K', str(2 + j % 6))
    if X86:
        w = 'z' if 'zmm' in f else 'y'
        load = [f'vmovdqu{"64" * (w == "z")} {64 * r}(%rdi), %{w}mm{r}' for r in range(16)] + \
            [f'movq {64 * i}(,%rdi,1), %{r}' for i, r in enumerate('rax rbx rcx rdx r8 r9 r10 r11 r12 r13 r14 r15'.split())] + \
            ['movl $0x5a5a5a5a, %esi; kmovd %esi, %k1'] * ('%k' in f)
        text = load + ['lfence'] + [burst(j) for j in range(16)] + ['lfence']
        kept = '"rax","rbx","rcx","rdx","rsi","r8","r9","r10","r11","r12","r13","r14","r15"'
        c += f'static void f{n}(void *p) {{ __asm__ volatile("{"; ".join(text).replace("%", "%%").replace("{", "%{").replace("}", "%}")}" : : "D"(p) : {kept}, "memory", "cc"); }}\n'
    else:
        load = [f'ldr q{r}, [x0, #{64 * r}]' for r in range(16)] + [f'ldr x{r}, [x0, #{64 * r}]' for r in range(4, 16)]
        text = ['.arch_extension sha3'] + load + ['dsb nsh', 'isb'] + [burst(j) for j in range(16)] + ['dsb nsh', 'isb']
        kept = ','.join([f'"v{r}"' for r in range(16)] + [f'"x{r}"' for r in range(4, 16)])
        c += f'static void f{n}(void *p) {{ register void *x0 __asm__("x0") = p; __asm__ volatile("{NEWLINE.join(text)}" : : "r"(x0) : {kept}, "memory", "cc"); }}\n'
c += 'static void (*const F[])(void *) = {' + ','.join(f'f{n}' for n in range(len(forms))) + r'''};
enum { CLASSES = 9, MEMBERS = 16, SAMPLES = 600, REPEAT = 100 };
static _Alignas(64) uint64_t pool[CLASSES][MEMBERS][128], now[128];
static uint64_t s;
static uint64_t rnd(void) { return s ^= s << 13, s ^= s >> 7, s ^= s << 17; }
static uint64_t word(int c) {
  uint64_t r = rnd(), x = 0;
  switch (c) {
  case 2: return 0;
  case 3: return ~0ull;
  case 4: for (int i = 0; i < 4; i++) x = x << 16 | rnd() % 3329; return x;
  case 5: return r & 0x007fffff007fffff;
  case 6: for (int i = 0; i < 4; i++) x = x << 16 | ((rnd() % 9 - 4) & 0xffff); return x;
  case 7: return 0x8000800080008000;
  case 8: return 1ull << r % 64;
  }
  return r;
}
int main(void) {
  static double t[CLASSES][SAMPLES];
  char *plain = getenv("DEFAULT_MXCSR");
  s = ticks() * 0x9e3779b97f4a7c15 | 1;
  for (int c = 0; c < CLASSES; c++) for (int m = 0; m < MEMBERS; m++) for (int i = 0; i < 128; i++) pool[c][m][i] = word(c);
#ifdef FASTPQ_X86
  fastpq_edge_enter_x86();
#else
  if (fastpq_cpu() & FASTPQ_DIT) fastpq_edge_enter_dit();
#endif
  for (unsigned f = 0; f < sizeof F / sizeof *F; f++) {
    int n[CLASSES] = {0};
    double scale = cycles_per_tick() / REPEAT;
    for (int left = CLASSES * SAMPLES; left;) {
      int c = rnd() % CLASSES;
      if (n[c] == SAMPLES) continue;
      memcpy(now, pool[c][rnd() % MEMBERS], sizeof now);
#ifdef FASTPQ_X86
      if (plain) __builtin_ia32_ldmxcsr(0x1f80);
#endif
      F[f](now);
      uint64_t a = ticks();
      for (int i = 0; i < REPEAT; i++) F[f](now);
      t[c][n[c]++] = (double)(ticks() - a) * scale, left--;
    }
    for (int c = 0; c < CLASSES; c++) { /* the mean of the lower three quarters */
      double sum = 0;
      qsort(t[c], SAMPLES, sizeof(double), by_value);
      for (int i = 0; i < SAMPLES * 3 / 4; i++) sum += t[c][i];
      printf("%f ", sum / (SAMPLES * 3 / 4));
    }
    puts("");
  }
}
'''
os.makedirs(f'{CODE}/build', exist_ok=True)
open(f'{CODE}/build/forms.c', 'w').write(c)
if args == ['0']:
    sys.exit()
if args[0].isdigit():
    sp.run('make -s -j4 && cc -O1 -w -Itools -Ic -Iinclude -o build/forms build/forms.c build/libfastpq.a', shell=True, check=True, cwd=CODE)
    texts = [sp.check_output(f'{os.environ.get("RUN", "")} build/forms', shell=True, text=True, cwd=CODE) for _ in range(int(args[0]))]
else:
    texts = [open(name).read() for name in args]
runs = [[list(map(float, l.split())) for l in text.splitlines()] for text in texts]
if len(runs) < 2 or any(len(r) != len(forms) for r in runs):
    sys.exit(f'two or more processes are needed, with {len(forms)} lines each')
print('form\tcycles a burst\tlargest difference\terror\tclass\tverdict')
for n, f in enumerate(forms):
    d = [[r[n][k] - r[n][0] for r in runs] for k in range(len(CLASSES))]
    m = [(st.mean(x), st.stdev(x) / len(x) ** .5, CLASSES[k]) for k, x in enumerate(d)][1:]
    shown = [x for x in m if abs(x[0]) > max(.3, 6 * x[1])]
    mean, error, name = max(shown or m, key=lambda x: abs(x[0]))
    print(f'{f}\t{st.median(r[n][0] for r in runs):.1f}\t{mean:.2f}\t{error:.2f}\t{name}\t{"differs" if shown else "same"}')
if not shown:
    sys.exit('the control does not differ')
