#!/usr/bin/env python3
"""run.py: the same calls in compiled code (gcc and clang, optimised, and with sanitizers) and in the interpreter of
Edge/Core.lean on Lean's reading of the text.  For small.py, fuzz.py and cerberus.py;
run alone, it tests shake256.h and the built-in functions.  Needs edgex."""
import concurrent.futures, glob, os, random, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.realpath(here + '/../../..'); code = os.path.realpath(root + '/../code'); inc = here + '/../include'
edgex = os.environ.get('EDGEX', root + '/.lake/build/bin/edgex')
FILES = [os.path.realpath(root + '/../examples/schnorr/shake256.h')]
BUILDS = [('gcc', '-O2'), ('clang', '-O2'), ('gcc', '-O1 -fsanitize=address,undefined -fno-sanitize-recover=all'),
          ('clang', '-O1 -fsanitize=undefined -fno-sanitize=object-size -fsanitize-trap=all')]
jobs = int(os.environ.get('JOBS', 16))
sh = lambda *a, **k: subprocess.run(a, capture_output=True, text=True, **k)
R = random.Random(1)
rnd = lambda n: bytes(R.choice([0, 255, R.randrange(256), R.randrange(256)]) for _ in range(n)).hex()


def interpret(switches, unit, calls, files=FILES, units=()):
    files = [*units, unit] + files + sorted(glob.glob(inc + '/*.h'))
    n = max(1, min(jobs, len(calls)))
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        r = list(pool.map(lambda k: sh('timeout', '1800', edgex, 'run', switches, *files, input=''.join(c + '\n' for c in calls[k::n])), range(n)))
    if r[0].returncode: sys.exit(r[0].stderr)
    text = {l.split()[1]: bytes(int(x[2:]) for x in l.split()[3:-1]).decode() for l in sh(edgex, 'exact', switches, *files).stdout.splitlines()
            if re.fullmatch(r'data \d+ 1( 1:(\d\d|1[01]\d|12[0-6]))* 1:0', l)}
    out = [None] * len(calls)
    for k in range(n): out[k::n] = [re.sub(r'<&(\d+)\S*?>', lambda m: '<"%s">' % text.get(m[1]), l.split(' #')[0]).rstrip() for l in r[k].stdout.splitlines()]
    return out


known = {}
def told(what, switches, args):
    key = what, switches, os.environ.get('UNITS'), *(open(f).read() for f in args)
    if key not in known: known[key] = sh(edgex, what, switches, *args).stdout
    return known[key]


def native(switches, unit, calls, d, files=FILES, mock=True, units=(), flags=None):
    """{build: lines}; what is declared and not defined gets an empty body.  Under skewK buffers begin K words before a cache line"""
    args = [*units, unit] + files + sorted(glob.glob(inc + '/*.h'))
    types = {l.split()[0]: l.split()[1:] for l in told('types', switches, args).splitlines()}
    have = re.findall(r'^func (\w+)', told('exact', switches, args), re.M)
    others = [f for f in types if f.startswith('fastp') and f not in have]
    c = ['#include <stdio.h>', '#include <stdlib.h>', '#include <string.h>', '#include <stdint.h>', 'unsigned alarm(unsigned);', 'static unsigned cpu[64][4], ncpu;',
         'static unsigned ask(unsigned a, unsigned b, unsigned c) { for (unsigned i = 0; i < ncpu; i++) if (cpu[i][0] == a && cpu[i][1] == b && cpu[i][2] == c) return cpu[i][3]; return 0; }',
         'unsigned __edge_cpuid(unsigned a, unsigned b, int c) { return ask(a, b == 0xffffffff ? 0 : b, c); }', '#include "%s"' % unit,
         'enum { PAD = %d };' % sum(64 - 8 * k for k in range(1, 8) if 'skew%d' % k in switches.split()),
         'static const struct { const char *n; void (*f)(void); } known[] = {%s{0, 0}};' % ''.join('{"%s", (void (*)(void))%s}, ' % (f, f) for f in others),
         'static int apply(const char *name, unsigned long long *a) {']
    for f in sorted({x.split()[0] for x in calls}):
        t, *ps = types[f]
        call = '%s(%s)' % (f, ', '.join('(void *)' * (p == 'ptr') + 'a[%d]' % (k + (t == 'struct')) for k, p in enumerate(ps)))
        c.append('  if (!strcmp(name, "%s")) { %s return %d; }' % (f, call + '; printf("unset");' if t == 'void' else
            '__typeof__(%s) r = %s; memcpy((void *)a[0], &r, sizeof r); printf("unset");' % (call, call) if t == 'struct' else
            'printf("%%llu", (unsigned long long)(uint%s_t)%s);' % (t[3:], call), t == 'struct'))
    c.append(r'''  abort(); }
static unsigned long long place(char *s, unsigned long long *a) { char *e; unsigned long long k = strtoull(s, &e, 0); return *e == '+' ? a[k] + strtoull(e + 1, 0, 0) : 0; }
int main(int argc, char **argv) { static char line[1 << 22]; long skip = atol(argv[1]);
  while (fgets(line, sizeof line, stdin)) { unsigned long long a[32], b[32]; long size[32]; int n = 0, m = 0, hide[32] = {0}; char *end, *f = strtok_r(line, " \n", &end), *w;
    if (skip-- > 0) continue;
    for (ncpu = 0; (w = strtok_r(0, " \n", &end));) { uint8_t *p; char *e, *x; unsigned u;
      if (!strncmp(w, "hide:", 5)) { hide[atoi(w + 5)] = 1; continue; }
      if (!strncmp(w, "cpu:", 4)) { cpu[ncpu][0] = strtoul(w + 4, &e, 0); cpu[ncpu][1] = strtoul(e + 1, &e, 0); cpu[ncpu][2] = *e == '.' ? strtoul(e + 1, &e, 0) : 99;
        cpu[ncpu++][3] = strtoul(e + 1, 0, 0); continue; }
      size[n] = -2;
      if (w[0] == '@') a[n] = place(w + 1, a);
      else if (w[1] != ':') a[n] = strtoull(w, 0, 0);
      else if (w[0] == 'p') { unsigned long long *q = malloc(8 * strlen(w)); a[n] = (uintptr_t)q; size[n] = -1; for (x = strtok_r(w + 2, ",", &e); x; x = strtok_r(0, ",", &e)) *q++ = place(x, a); }
      else { size[n] = w[0] == 'o' ? atol(w + 2) : (long)strlen(w + 2) / 2; posix_memalign((void **)&p, 64, PAD + size[n]); p += PAD; a[n] = (uintptr_t)p; memset(p, 0xa5, size[n]);
        for (long i = 0; w[0] == 'b' && i < size[n]; i++) { char h[3] = {w[2 + 2 * i], w[3 + 2 * i], 0}; p[i] = strtoul(h, 0, 16); } }
      n++; }
    for (int i = 0; i < n; i++) if (!hide[i]) b[m++] = a[i];
    alarm(3); int how = apply(f, b);
    for (int k = 0; k < n; k++) { const uint8_t *p = (void *)a[k]; if (size[k] == -2) continue;
      printf(size[k] < 0 ? " *" : " ");
      for (long i = 0; i < size[k]; i += how ? 8 : 1) { void *q; if (!how) { printf("%02x", p[i]); continue; }
        memcpy(&q, p + i, 8); if (k) printf("<\"%s\">", (char *)q); else for (int j = 0; known[j].n; j++) if ((void *)known[j].f == q) printf("<%s>", known[j].n); }
      free((void *)(p - (size[k] < 0 ? 0 : PAD))); }
    puts(""); fflush(stdout); }
  return 0; }''')
    open(d + '/main.c', 'w').write('\n'.join(c) + '\n')
    open(d + '/rest.c', 'w').write(''.join('int %s(void) { return %d; }\n' % (f, k) for k, f in enumerate(others)))
    os.makedirs(d + '/mock', exist_ok=True)
    if mock:      # CPUID answers from the call
        open(d + '/mock/cpuid.h', 'w').write(open(inc + '/cpuid.h').read())
    def build(b):
        exe = '%s/t%d' % (d, BUILDS.index(b))
        host = ['-fsigned-char'] * ('x86' in switches.split()) + ['--rtlib=compiler-rt'] * (b[0] == 'clang' and os.uname().machine == 'aarch64')
        r = sh(b[0], *b[1].split(), *host, '-w', '-I' + d + '/mock', *sorted({'-I' + os.path.dirname(f) for f in files}), *flags or ['-D' + x for x in switches.split() if not x[0].islower() and x[0] != '!'],      # the compiled code parks
               '-o', exe, d + '/main.c', d + '/rest.c', *units)
        if r.returncode: sys.exit(r.stderr[:3000])
        out = []
        while len(out) < len(calls):      # a call that a sanitizer stops counts as undefined
            r = sh('bash', '-c', 'ulimit -s 100000; ASAN_OPTIONS=detect_leaks=0 timeout 600 %s %d' % (exe, len(out)), input=''.join(x + '\n' for x in calls))
            out += r.stdout.split('\n')[:-1] + ['undefined'] * bool(r.returncode)
        return out
    with concurrent.futures.ThreadPoolExecutor(4) as pool: return dict(zip(BUILDS, pool.map(build, BUILDS)))


def same(mine, theirs):
    a, b = mine.split(' '), theirs.rstrip().split(' ')
    return len(a) == len(b) and all(y == '*' or x.replace('??', 'a5') == y for x, y in zip(a, b))


def compare(name, switches, text, calls, mock=True, expect=None, files=FILES, units=(), flags=None):
    os.environ['UNITS'] = str(len(units) + 1)
    with tempfile.TemporaryDirectory() as d:
        open(d + '/driver.c', 'w').write(text)
        mine, theirs = interpret(switches, d + '/driver.c', calls, files, units), native(switches, d + '/driver.c', calls, d, files, mock, units, flags)
    bad = [(c, m, b, t[k]) for k, (c, m) in enumerate(zip(calls, mine)) for b, t in theirs.items() if not same(m, t[k])]
    if not theirs: print('  (no compiled code here)')
    bad += [(c, m, 'vector', e) for c, m, e in zip(calls, mine, expect or []) if e not in m]
    print('%s: %d calls, %d builds, %d differences' % (name, len(calls), len(theirs), len(bad)), flush=True)
    for x in bad[:3]: print('  ', *[str(y)[:400] for y in x], sep='\n     ')
    return len(bad)


G = 'gcc13 x86 optimised __edge_generic '
SHAKE = '''#include "shake256.h"
static void pieces(uint8_t *out, size_t m, size_t a, const uint8_t *in, size_t len, size_t b) {
  shake256 h; shake256_init(&h); shake256_absorb(&h, in, b); shake256_absorb(&h, in + b, len - b); shake256_finish(&h);
  shake256_squeeze(&h, out, a); shake256_squeeze(&h, out + a, m - a); }
'''


def shake():
    import hashlib
    cases = [(n, R.randrange(n + 1), m, R.randrange(m + 1), rnd(n + 1)) for n in list(range(0, 300)) + [1000] for m in [R.randrange(1, 300)]]
    return compare('shake', G, SHAKE, ['pieces o:%d %d %d b:%s %d %d' % (m, m, a, x, n, b) for n, b, m, a, x in cases],
                   expect=[hashlib.shake_256(bytes.fromhex(x)[:n]).hexdigest(m) for n, b, m, a, x in cases])


def lanes():
    bad = 0
    for N in (4, 8):
        text = '#include "shake256.h"\nstatic void many(uint8_t *o, size_t m, uint8_t *in, size_t len) { uint8_t *a[%d], *b[%d];\n' % (N, N)
        text += '  for (int i = 0; i < %d; i++) a[i] = o + i * m, b[i] = in + i * (len + 136);\n  shake256_many(a, m, b, len); }\n' % N
        bad += compare('lanes %d' % N, G + 'SHAKE256_TARGET="avx2" SHAKE256_LANES=%d' % N, text,
                       ['many o:%d %d b:%s %d' % (N * m, m, rnd(N * (n + 136)), n) for n in range(0, 420, 7) for m in [R.randrange(1, 137)]])
    return bad


def builtin():
    w = lambda: R.choice([0, 1, 2 ** 64 - 1, 2 ** 63, R.getrandbits(64)])
    text = '''static unsigned long long f(unsigned long long *r, unsigned char c, unsigned long long a, unsigned long long b, unsigned long long d) {
  unsigned long long x = __builtin_ia32_addcarryx_u64(c, a, b, r);
#ifdef __clang__
  x = 2 * x + __builtin_ia32_subborrow_u64(c, a, b, r + 1);
  r[2] = __builtin_addcll(a, b, d, r + 3); r[4] = __builtin_subcll(a, b, d, r + 5);
#else
  x = 2 * x + __builtin_ia32_sbb_u64(c, a, b, r + 1);
#endif
  return a ? x + 4 * (unsigned)__builtin_ctzll(a) + 1024 * (unsigned)__builtin_clzll(a) : x; }\n'''
    calls, bad = ['f o:48 %d %d %d %d' % (R.choice([0, 1, 2, 255, 128]), w(), w(), w()) for _ in range(2000)], 0
    for cc, sw in (('gcc', G), ('clang', 'clang x86 optimised')):
        keep = BUILDS[:]; BUILDS[:] = [b for b in keep if b[0] == cc]
        bad += compare('builtin ' + cc, sw, text, calls); BUILDS[:] = keep
    return bad


def wide():
    """the state in vector registers (SHAKE256_WIDTH); compiled code only where the processor has AVX-512VL"""
    import hashlib
    avx = 'avx512vl' in open('/proc/cpuinfo').read()
    keep = BUILDS[:]
    if not avx: BUILDS[:] = []
    cases = [(n, R.randrange(n + 1), m, R.randrange(m + 1), rnd(n + 1)) for n in list(range(0, 300, 3)) + [1000] for m in [R.randrange(1, 300)]]
    bad = sum(compare('wide %d' % w, 'gcc13 x86Avx512 optimised SHAKE256_TARGET="avx512vl" SHAKE256_WIDTH=%d ' % w, SHAKE, ['pieces o:%d %d %d b:%s %d %d' % (m, m, a, x, n, b) for n, b, m, a, x in cases],
                      expect=[hashlib.shake_256(bytes.fromhex(x)[:n]).hexdigest(m) for n, b, m, a, x in cases]) for w in (256, 128))
    BUILDS[:] = keep
    return bad


if __name__ == '__main__':
    sys.exit(bool(shake() + lanes() + wide() + builtin()))
