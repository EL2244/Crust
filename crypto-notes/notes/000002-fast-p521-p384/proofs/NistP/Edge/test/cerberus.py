#!/usr/bin/env python3
"""cerberus.py [SET..]: the reader and semantics of C against Cerberus (see cerberus.sh), call by call.  Where the interpreter gives a result, Cerberus has to give it,
undefined bytes included, and to report nothing undefined.  Sets: numbers machine over routines methods further calls (those of small.py), forms, undefined, fuzz, mutants, seeded (the control).  Needs edgex and gcc."""
import collections, functools, concurrent.futures, glob, os, random, re, subprocess, sys, tempfile
import run, small, fuzz
MODEL = '--switches=PNVI_ae_udi,strict_pointer_arith,strict_pointer_relationals'
os.environ.setdefault('OCAMLRUNPARAM', 's=64M')      # its stack grows with the run, and each collection scans it
LIMIT = int(os.environ.get('LIMIT', 14400))
lists = {k: re.findall('"(.*?)"', v) for k, v in re.findall(r'def (\w+) : List String :=\s*\[(.*?)\]', open(run.here + '/../Switches.lean').read(), re.S)}
# Cerberus has no vectors of gcc
SCAN = '''static void scan(uint64_t *z, const uint64_t *t, int size, uint64_t digit) {
  uint64_t sum[LIMBS] = {0};
  for (int i = 0; i < size; i += 4) for (int j = 0; j < LIMBS; j++, t += 4) for (int k = 0; k < 4; k++) sum[j] |= t[k] & -(uint64_t)((uint32_t)(digit >> 1) == (uint32_t)(i + k));
  for (int j = 0; j < LIMBS; j++) z[j] = sum[j];
}
'''
START = '''#define __attribute__(x)
#define _Pragma(x)
#define __builtin_offsetof offsetof
#define __builtin_prefetch(p) ((void)(p))
#define __builtin_trap __builtin_unreachable
#define HAS(k, x) HAS_##k##x
void __builtin_unreachable(void); int __builtin_ctz(unsigned), printf(const char *, ...); void *malloc(unsigned long), free(void *), *memcpy(void *, const void *, unsigned long);
static inline int __builtin_clzll(unsigned long x) { int n = 0; if (!x) __builtin_unreachable(); while (!(x >> 63)) x <<= 1, n++; return n; }
static inline void *edge_set(void *d, int v, unsigned long n) { if (n) *(unsigned char *)d = v, memcpy((char *)d + 1, d, n - 1); return d; }      /* its memcpy goes upwards and takes overlaps */
static inline void *edge_copy(void *d, const void *s, unsigned long n) { if ((unsigned long)d - (unsigned long)s < n || (unsigned long)s - (unsigned long)d < n) __builtin_unreachable(); return memcpy(d, s, n); }
static inline void *edge_move(void *d, const void *s, unsigned long n) { void *t = malloc(n + 1); memcpy(d, memcpy(t, s, n), n); free(t); return d; }
''' + re.sub(r'(?m)^(void|int) .*;\n|^static inline int __builtin_ctz\(.*\n', '', open(run.inc + '/builtin.h').read())


def iso(t, empty=()):
    """long long stands for __int128"""
    t = re.sub(r'(?i)\b(0x[0-9a-f]+|\d+)(u?l)l\b', r'\1\2', t.replace('long long', 'long')).replace('__int128', 'long long')
    t = re.sub(r'__has_(builtin|attribute|feature)\(', r'HAS(\1, ', t)
    t = re.sub(r'(?ms)^typedef [^\n]*vector_size.*?^static void scan.*?^}\n', lambda _: SCAN, t)
    t = re.sub(r'__asm__( volatile)?\("[^;]*\);', '(void)0;', t)      # barriers, drain and DIT
    members = lambda m: '] = {%s}' % ', '.join('{%s.at, %s.n}' % (e, e) for e in re.findall(r'\w+(?:\(.*?\))?', m[1]))      # it takes no struct as the initial value of an element
    t = re.sub(r'(?m)^ +(const )?(vec|span) .*', lambda l: re.sub(r'\] = {(\w.*?)}', members, l[0]), t)
    if m := re.search(r'(?s)int (\w+)((?:\[\d\]){4}) = {(.*?)};', t):      # nor an array of four dimensions
        t = t[:m.start()] + 'int flat[] = {%s};' % re.sub('[{}]', '', m[3]) + re.sub(r'(?<![>.\w])%s\[' % m[1], '(*(const int (*)%s)flat)[' % m[2], t[m.end():])
    t = t.replace('''{'x', "ab",''', "{'x', {'a', 'b'},").replace('s[restrict 4]', '*restrict s').replace('*--p += 2;', '--p; *p += 2;')      # (it evaluates the left side of += twice) nor a string for a member, nor restrict in brackets
    for f in empty: t = re.sub(r'(?ms)(void %s\(void\) {\n).*?^}' % f, r'\1}', t)
    return t


def flags(switches):
    words = [x for w in ['anyTarget'] + switches.split() for x in lists.get(w, [w])]
    on = [re.sub(r'__has_(\w+)\((\w+)\)', r'HAS_\1\2', w) for w in words if w[0] not in '!' and not w[0].islower() and not re.fullmatch(r'__has_\w+', w)]
    return ['-D' + w for w in on], [w[6:] for w in words if w.startswith('empty:')], sum(64 - 8 * k for k in range(1, 8) if 'skew%d' % k in words)


def joined(texts):
    """it does not match structs of different units: one text, headers once, and names that several units define renamed"""
    seen, parts = set(), []
    for k, t in enumerate(texts):
        for f, at, x in ((m[2], m[1], m[3]) for m in re.finditer(r'(?ms)^# (\d+) "(.*?)"[^\n]*\n(.*?)(?=^# \d|\Z)', t)):
            own = f.endswith(('.c', 'words.h', 'chains.h', 'public.h'))
            new = [(f, int(at) + i, l) for i, l in enumerate(x.split('\n')) if not l.startswith('#pragma')]
            parts.append((k if own else None, ''.join(l[2] + '\n' for l in new if own or l not in seen))); seen.update(new)
    names = lambda k: {n for i, x in parts if i == k for n in re.findall(r'(?m)(?:^|[};] )static [^=;(\[]*?(\w+)\s*[(\[=;]|^typedef .*?(\w+)(?:\[.*\])?;$', x) for n in n if n} | {
        n for i, x in parts if i == k for e in re.findall(r'(?ms)^enum {(.*?)}', x) for n in re.findall(r'(?:^|,)\s*(\w+)', e)}
    defined = [names(k) for k in range(len(texts))]; twice = [n for n, c in collections.Counter(n for s in defined for n in s).items() if c > 1]
    return ''.join(re.sub(r'struct {[^{}\n]*}|(?<![>.\w"])(%s)\b|(?<=[^-]>)(%s)\b' % (('|'.join(twice) or '$^',) * 2), lambda m: '%s_%d' % (m[0], k) if m[0] in defined[k] else m[0], x) if k is not None else x for k, x in parts)


@functools.cache
def values(text, name, element):
    with tempfile.TemporaryDirectory() as d:
        open(d + '/v.c', 'w').write(text.replace('__builtin_', 'none_').replace('offsetof', '__builtin_offsetof') + 'int main(void) { for (unsigned long i = 0; i < sizeof %s / sizeof(%s); i++) printf("%%d,", ((const %s *)%s)[i]); }' % (name, element, element, name))
        run.sh('gcc', '-w', '-static', '-Wl,--unresolved-symbols=ignore-all', '-o', d + '/v', d + '/v.c')
        return run.sh(d + '/v').stdout


def flat(text, units):
    """nor tables of three dimensions or of unions: their values, as gcc lays them out, in one row"""
    for m in reversed(list(re.finditer(r'(?ms)^static const (int|unsigned char|chain) (others|sets|chains)((?:\[\w*\])+) = {.*?};', text))):
        e = m[1].replace('chain', 'short'); v = values(units, m[2], e)
        row = '(*(const %s (*)[sizeof %s_row / sizeof(%s%s)]%s)%s_row)' % (m[1], m[2], m[1], m[3][m[3].index(']') + 1:], m[3][m[3].index(']') + 1:], m[2])
        text = text[:m.start()] + 'static const %s %s_row[] = {%s};' % (e, m[2], v) + re.sub(r'(?<![>.\w])%s(?=\[| \+)|(?<=sizeof )%s\b|(?<=[*&])%s\b' % ((m[2],) * 3), row, text[m.end():])
    return text


def reached(text):
    """its time grows with the text: without the functions and objects that main does not reach"""
    items, depth, at = [], 0, 0
    for m in re.finditer(r'''"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'|[{};]''', text):
        depth += (m[0] == '{') - (m[0] == '}')
        if depth == 0 and (m[0] == ';' or m[0] == '}' and re.match(r'[^{=]*\)\s*{', text[at:])): items.append(text[at:m.end()]); at = m.end()
    names = lambda x: re.findall(r'(\w+)\s*\(', x)[:1] if x[-1] == '}' else re.findall(r'(\w+)(?:\[[^]]*\])* =', re.sub(r'(?s){[^;]*?}(?=[,;])', '', x)) if ' = {' in x and 'enum' not in x.split('=')[0] else []
    where = {n: x for x in items for n in names(x)}
    todo, seen = ['main'], set()
    while todo:
        if (n := todo.pop()) in where and n not in seen: seen.add(n); todo += re.findall(r'\w+', where[n])
    return ''.join(x for x in items if not names(x) or seen & set(names(x))) + '\n'


def prepare(d, switches, files, edit=None):
    """copies the files to d as Cerberus takes them; returns the preprocessor"""
    define, empty, _ = flags(switches)
    os.makedirs(d + '/src', exist_ok=True)
    for f in [*files, *glob.glob(run.inc + '/*.h')]:
        t = open(f).read()
        if f.endswith('string.h'): t = re.sub(r'void \*mem\w+\(.*\n', '', t) + '#define memcpy edge_copy\n#define memset edge_set\n#define memmove edge_move\n'
        open(d + '/src/' + os.path.basename(f), 'w').write(iso(t, empty))
    open(d + '/src/start', 'w').write(iso(START))
    def cpp(name):
        r = run.sh('gcc', '-E', '-undef', '-nostdinc', '-std=c11', '-funsigned-char', '-include', d + '/src/start', '-I' + d + '/src', *define, d + '/src/' + name)
        return r.stdout
    return cpp


step = lambda n: 8 if n < 1024 else 256      # long buffers are shown by a sum for each 32 words
def main(call, types, pad):
    f, *args = call.split(); t, *ps = types[f]; pre, given, post = '', [], ''
    for k, a in enumerate(args):
        if a[0] == '@': i, o = a[1:].split('+'); given.append('(void *)(b%s + %d + %s)' % (i, pad, o))
        elif a[1:2] != ':': given.append('0' if ps[k] == 'ptr' else a + 'ul')
        else:
            n = int(a[2:]) if a[0] == 'o' else len(a) // 2 - 1
            pre += '_Alignas(64) unsigned char b%d[%d];\n' % (k, pad + n + (pad + n == 0)); given.append('(void *)(b%d + %d)' % (k, pad))
            for i in range(0, n * (a[0] == 'b'), 2048): x = a[2 + 2 * i:2 + 2 * i + 4096]; pre += '(memcpy)(b%d + %d, "%s", %d);\n' % (k, pad + i, re.sub('(..)', r'\\x\1', x), len(x) // 2)
            post += ('printf(" "); for (int i = 0; i < %d; ) { unsigned long h = 0; do h = (h ^ h >> 29) * 0x9e3779b97f4a7c15 + *(unsigned long *)(b%d + %d + i), i += 8; while (i < %d && i %% %d); printf("%%lx.", h); }'
                     ' for (int i = %d; i < %d; i++) printf("%%x.", (unsigned)b%d[%d + i]);\n') % (n // 8 * 8, k, pad, n // 8 * 8, step(n), n // 8 * 8, n, k, pad)
    c = '%s(%s)' % (f, ', '.join(given))
    return '#undef memcpy\nint main(void) {\n%s%s\n%sprintf("\\n"); return 0; }\n' % (pre, c + '; printf("unset");' if t == 'void' else 'printf("%%lu", (unsigned long)(uint%s_t)%s);' % (t[3:], c), post)


def words(line):
    """a result of the interpreter in the form that main prints"""
    r, *bufs = line.split(' ')
    w = lambda x: 'UNSPEC.' if '?' in x else '%x.' % functools.reduce(lambda h, i: (h ^ h >> 29) * 0x9e3779b97f4a7c15 + int.from_bytes(bytes.fromhex(x[i:i + 16]), 'little') & 2 ** 64 - 1, range(0, len(x), 16), 0)
    parts = lambda b, n, s: ''.join(w(b[i:min(i + s, n)]) for i in range(0, n, s)) + ''.join(w(b[i:i + 2]) for i in range(n, len(b), 2))
    return ' '.join([r] + [parts(b, len(b) // 16 * 16, 2 * step(len(b) // 2)) for b in bufs])


def cerberus(*files):
    try: r = run.sh('cerberus', '--nolibc', '--nostdinc', '--exec', MODEL, *files, timeout=LIMIT)
    except subprocess.TimeoutExpired: return 'timeout', ''
    ub = re.search(r'undefined behaviour[:)] ?(.*)|null function pointer()', r.stdout + r.stderr)
    at = re.search(r'(\S+):(\d+):(\d+):', r.stdout + r.stderr)
    if ub: return 'undefined', ub[0][21:90] + (' at ' + open(at[1]).read().split('\n')[int(at[2]) - 1][int(at[3]) - 1:][:150] if at and os.path.exists(at[1]) else '')
    if r.returncode or 'OTHER ERROR' in r.stdout or not r.stdout.endswith('\n'): return 'unread', ' '.join((r.stdout + r.stderr).split())[:300]
    return 'result', r.stdout.strip('\n')


def judge(mine, kind, text):
    if kind in ('timeout', 'unread'): return kind
    if mine in ('stuck', 'refused', None): return ('both refuse' if kind == 'undefined' else 'stricter')
    return 'equal' if kind == 'result' and words(mine).rstrip() == text.rstrip() else 'DIFFERENT'


def compare(switches, driver, calls, files=(), units=(), pool=None, endless=False):
    """[(verdict, call, mine, theirs)]; endless: the text may loop for ever"""
    with tempfile.TemporaryDirectory() as d:
        open(d + '/driver.c', 'w').write(driver); os.environ['UNITS'] = str(len(units) + 1)
        every = [*units, d + '/driver.c', *files, *sorted(glob.glob(run.inc + '/*.h'))]
        r = subprocess.run([run.edgex, 'types', switches, *every], capture_output=True, text=True, env=dict(os.environ, UNITS=str(len(units) + 1)))
        if r.returncode: return [('not read by ours', calls[0], r.stderr[:200], '')]
        types = {l.split()[0]: l.split()[1:] for l in r.stdout.splitlines()}
        cpp = prepare(d + '/c', switches, [*units, *files])
        objects = [cpp(os.path.basename(u)) for u in units]
        def one(k):
            try: mine = subprocess.run([run.edgex, 'run', switches, *every], input=calls[k] + '\n', capture_output=True, text=True, timeout=LIMIT, env=dict(os.environ, UNITS=str(len(units) + 1))).stdout.split(' #')[0].strip('\n')
            except subprocess.TimeoutExpired: return 'timeout', calls[k], 'stuck' * endless, ''
            open(d + '/c/src/m%d.c' % k, 'w').write(iso(driver) + main(calls[k], types, flags(switches)[2]))
            text = flat(joined(objects + [cpp('m%d.c' % k)]), joined(objects)); open(d + '/c/m%d.c' % k, 'w').write((reached(text) if units else text) + 'const unsigned long fastp_text384[1], fastp_text521[1];\n' * ('fastp_text384' in text)); kind, text = cerberus(d + '/c/m%d.c' % k)
            return judge(mine or None, kind, text), calls[k], mine, text
        return list((pool.map if pool else map)(one, range(len(calls))))


def report(name, rows):
    n = collections.Counter(r[0] for r in rows)
    print('%s: %s' % (name, ', '.join('%d %s' % (v, k) for k, v in sorted(n.items()))), flush=True)
    for kind in ('DIFFERENT', 'unread', 'timeout') + ('not read by ours', 'stricter') * ('SHOW' in os.environ):
        for r in [r for r in rows if r[0] == kind][:int(os.environ.get('SHOW', 3))]: print('  ', kind, *[x[:int(os.environ.get('WIDE', 300))] for x in r[1:]], sep='\n     ')
    return n['DIFFERENT'] + sum(r[0] in ('unread', 'timeout') and r[2] not in ('stuck', 'refused') for r in rows) + (not rows)      # a result that was not compared is a failure


def of_small(name):
    """the code has to be read, defined and equal"""
    with concurrent.futures.ThreadPoolExecutor(run.jobs) as pool:
        todo = []; small.compare = lambda n, c, calls: todo.append((n, c, calls)) or 0
        getattr(small, name)()
        with concurrent.futures.ThreadPoolExecutor(len(todo)) as outer:
            rows = list(outer.map(lambda x: compare(x[1][0], small.STAND, x[2], small.HEADS, x[1][1], pool), todo))
    return sum(report('%s, %s' % (x[0], x[1][0].split(' !__A')[0]), r) + sum(y[0] != 'equal' for y in r) for x, r in zip(todo, rows))


def numbers(): return of_small('numbers')
def machine(): return of_small('machine')
def over():
    rows = small.over
    small.over = lambda: rows([(384, 2), (521, 2), (384, 579), (521, 163), (521, 34), (384, 34), (384, 8707), (521, 1539)], 2) + rows([(384, 4), (521, 4), (384, 268), (384, 2052), (521, 2052)], 3)
    try: return of_small('over')
    finally: small.over = rows
def routines(): return of_small('routines')
def methods(): return of_small('methods')
def further(): return of_small('further')
def calls(): return of_small('calls')


def forms():
    """forms/, but for f5, which has vectors"""
    d = run.here + '/forms/'
    with tempfile.TemporaryDirectory() as t, concurrent.futures.ThreadPoolExecutor(run.jobs) as pool:
        open(t + '/b.c', 'w').write(re.sub(r'(?ms)^typedef[^\n]*vector_size[^\n]*\n|^uint64_t f5.*?^}\n', '', open(d + 'b.c').read()))
        head = '#include "forms.h"\nuint64_t %s;\n' % ', '.join('f%d(uint64_t)' % i for i in range(9) if i != 5)
        rows = [r for k in range(8) for r in compare('gcc13 x86 optimised room192 empty:nothing skew%d' % k, head, ['fastp_line o:192'] + ['f%d %d' % (i, x) for i in range(9) for x in (0, 1, 2, 3, 1000, 2 ** 32 - 1, 2 ** 63, 2 ** 64 - 1) if i != 5 and k == 0],
                                                     [d + 'forms.h'], [d + 'a.c', t + '/b.c'], pool)]
    return report('forms', rows) + sum(r[0] != 'equal' for r in rows)


def undefined():
    """one line of undefined.txt is the body of a function; Cerberus or the standard calls each undefined"""
    head = fuzz.HEAD + 'static int *dead(void) { int x = 1, *p = &x; return p; }\nstatic int none(int x) { if (x > 1000) return 1; }\nstatic int two(int x, int y) { return x + y; }\n'
    lines = [l.rstrip('\n') for l in open(run.here + '/undefined.txt') if l[0] != '#']
    with concurrent.futures.ThreadPoolExecutor(run.jobs) as pool:
        rows = list(pool.map(lambda l: (lambda r: (r[0], l, *r[2:]))(compare(run.G, head + 'uint64_t f(uint8_t *o, uint64_t a, int m) { %s }\n' % l.removeprefix('ok '), ['f b:%s 1 2147483647' % ('01' * 32)])[0]), lines))
    wrong = [r for r in rows if (r[0] == 'equal') != r[1].startswith('ok ')]
    for r in wrong + rows * ('SHOW' in os.environ): print('  ', r[0], '|', r[1], '|', r[3])
    return report('undefined', rows) + len(wrong)


def fuzzed(seed, n=100):
    R = random.Random(seed); g = fuzz.Gen(R); made = [g.func('f').replace('case -1:', 'case 77:') for _ in range(n)]      # it does not convert labels to the type of the switch
    one = lambda f: compare(run.G, fuzz.HEAD + f, ['f b:%s %d %d %d' % (bytes(R.randrange(256) for _ in range(32)).hex(), a, b, R.randrange(256)) for a, b in ((0, 5), (2 ** 64 - 1, 2 ** 31), (R.getrandbits(64), R.getrandbits(32)))])
    with concurrent.futures.ThreadPoolExecutor(run.jobs) as pool: return [r[:1] + (r[1] + ' ' + f[150:],) + r[2:] for f, l in zip(made, pool.map(one, made)) for r in l]
def fuzz_(): return report('fuzz', [r for s in range(int(os.environ.get('SEEDS', 20))) for r in fuzzed(s)])


EDITS = [(r' < (\w+)', r' <= \1'), (r'\[(\w+)\]', r'[\1 + 1]'), (r'\[(\w+)\]', r'[\1 - 1]'), (r' \+ 1\b', ' + 2'), (r' - 1\b', ''), (r'\(uint64_t\)', ''), (r'\(uint64_t\)', '(int)'), (r'\(u128\)', ''), (r'<< (\d+)', r'<< (\1 + 32)'),
         (r'>> (\d+)', r'>> (\1 + 32)'), (r'\buint64_t (\w+) =', r'int \1 ='), (r'\buint64_t (\w+) =', r'int64_t \1 ='), (r' = 0;', ';'), (r'\+\+', '--'), (r' & ', ' | '), (r'\b9\b', '10'), (r'memcpy\((\w+)', r'memcpy(\1 + 1'), (r' \* ', ' / '), (r'sizeof (\S+)\)', r'sizeof \1 + 8)')]
def mutants(n=int(os.environ.get('MUTANTS', 600))):
    """the code with one edit, in short calls: undefined there has to be stuck here"""
    todo = []; small.compare = lambda name, c, calls: todo.append((c, calls)) or 0
    small.numbers(2); small.machine(2, small.FOUR[:1]); small.over([(384, 2), (521, 163), (384, 4)], 1); small.further([(384, 2)])
    R, where = random.Random(2), {0: ['modulus.c', 'machine.c'], 1: ['modulus.c', 'machine.c'], 2: ['p384.c', 'p521.c', 'words.h', 'machine.c'], 6: ['public.h']}
    def one(seed):
        R = random.Random(seed); k = R.randrange(len(todo)); c, calls = todo[k]; f = R.choice(where.get(k, ['curve.c', 'comb.c', 'formulas.c', 'curve.c', 'comb.c', 'modulus.c']))
        t = open(small.C + f).read(); a, b = R.choice(EDITS); at = [m for m in re.finditer(a, t) if '/*' not in t[t.rfind('\n', 0, m.start()):m.start()] and t[t.rfind('\n', 0, m.start()) + 1:][:2] not in (' *', '#i', '#d') and not (f == 'words.h' and m.start() < t.index('static void flip'))]
        if not at: return []
        m = R.choice(at)
        with tempfile.TemporaryDirectory() as d:
            open(d + '/' + f, 'w').write(t[:m.start()] + m.expand(b) + t[m.end():]); swap = lambda l: [d + '/' + f if x.endswith('/' + f) else x for x in l]
            what = '%s:%d %s -> %s ' % (f, t.count('\n', 0, m.start()) + 1, m[0], m.expand(b))
            return [r[:1] + (what + r[1][:40],) + r[2:] for r in compare(c[0], small.STAND, R.sample([x for x in calls if not re.match('fastp_(prepare|init|check_claims)', x)], {0: 12, 1: 12, 2: 4}.get(k, 2)), swap(small.HEADS), swap(c[1]), endless=True)]
    with concurrent.futures.ThreadPoolExecutor(run.jobs) as pool: return report('mutants', [r for l in pool.map(one, range(n)) for r in l])


def seeded():
    """the interpreter is given another text than Cerberus, and each such difference has to be reported"""
    body = 'uint64_t f(uint64_t *o, uint64_t a) { for (int i = 0; i < 256; i++) o[i] = a * i; %s return a + 1; }\n'
    faults = ['o[3] ^= 1ul << 63; o[4] ^= 1ul << 63;', 'o[0] ^= 1ul << 63; o[31] ^= 1ul << 63;', 'o[255] += 1;', 'uint64_t t = o[1]; o[1] = o[2]; o[2] = t;', 'a++;']
    real, missed = subprocess.run, 0
    for fault in [''] + faults:
        def other(a, **k):
            if a[0] != run.edgex or a[1] != 'run': return real(a, **k)
            f = next(x for x in a if x.endswith('driver.c')); os.makedirs(f + '.d', exist_ok=True); open(f + '.d/driver.c', 'w').write(fuzz.HEAD + body % fault)
            return real([f + '.d/driver.c' if x == f else x for x in a], **k)
        subprocess.run = other
        try: verdict = compare(run.G, fuzz.HEAD + body % '', ['f o:2048 7'])[0][0]
        finally: subprocess.run = real
        missed += verdict != ('DIFFERENT' if fault else 'equal')
    print('seeded: %d of %d reported, the unchanged text equal' % (len(faults) - missed, len(faults)) if not missed else 'seeded: %d missed' % missed)
    return missed


if __name__ == '__main__':
    sys.exit(bool(sum(globals()[s + '_' * (s == 'fuzz')]() for s in sys.argv[1:] or 'seeded forms undefined numbers machine over routines methods further calls fuzz mutants'.split())))
