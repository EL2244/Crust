#!/usr/bin/env python3
"""cerberus.py [SET..]: the parser and semantics of C against Cerberus (see cerberus.sh), call by call.  Where the interpreter gives a result, Cerberus has to give it,
undefined bytes included, and to report nothing undefined.  The interpreter reads Gen/Text, Cerberus the files of code/c after clang's preprocessor.
Sets: undefined fuzz api routines calls over mutants seeded.  Needs clang and the programs that seam.sh builds.  'record TARGET..' only runs the interpreter, with
the assembly routines on this processor, and keeps the calls in WORK, where 'over' finds them; TARGETS limits 'over'."""
import collections, functools, glob, hashlib, json, multiprocessing, os, random, re, shutil, subprocess, sys, tempfile
import fuzz
here = os.path.dirname(os.path.abspath(__file__))
lean, env = os.path.dirname(here), os.environ.get
code, work = lean + '/../code', os.path.abspath(env('WORK', lean + '/.lake/seam'))
seam, sigs = work + '/.lake/build/bin/seam', env('SIGS', work + '/sigs')
MODEL = '--switches=PNVI_ae_udi,strict_pointer_arith,strict_pointer_relationals'
LIMIT, JOBS = int(env('LIMIT', 10800)), int(env('JOBS', os.cpu_count()))
ARCH = dict.fromkeys('avx2 avx512y avx512 zen portable api_x86 init'.split(), 'x86_64') | dict.fromkeys('neon sha3 v2 apple api_a64'.split(), 'aarch64')
ROUTINES = ['keccak_portable.c', 'kem_portable.c', 'dsa_portable.c', 'dsa_sample_portable.c', 'api.c']
START = ''.join(open(f'{lean}/base/NistP/Edge/include/{h}.h').read() for h in ('stddef', 'stdint')) + '''
void __builtin_unreachable(void); int __builtin_ctz(unsigned), printf(const char *, ...), memcmp(const void *, const void *, unsigned long);
void *malloc(unsigned long), free(void *), *memcpy(void *, const void *, unsigned long);
static void *edge_set(void *d, int v, unsigned long n) { if (n) *(unsigned char *)d = v, (memcpy)((char *)d + 1, d, n - 1); return d; } /* its memcpy goes upwards and takes overlaps */
static void *edge_copy(void *d, const void *s, unsigned long n) { if ((unsigned long)d - (unsigned long)s < n || (unsigned long)s - (unsigned long)d < n) __builtin_unreachable(); return (memcpy)(d, s, n); }
static void *edge_move(void *d, const void *s, unsigned long n) { void *t = malloc(n + 1); (memcpy)(d, (memcpy)(t, s, n), n); free(t); return d; }
static int edge_ctz(unsigned long long x) { return (unsigned)x || !x ? __builtin_ctz(x) : 32 + __builtin_ctz(x >> 32); }
static void show(const unsigned char *p, int n) { /* a hash for each 32 words, then single bytes */
  for (int i = 0; i < n / 8; ) { unsigned long h = 0, w; do (memcpy)(&w, p + 8 * i++, 8), h = (h ^ h >> 29) * 0x9e3779b97f4a7c15 + w; while (i < n / 8 && i % 32); printf("%lx.", h); }
  for (int i = n / 8 * 8; i < n; i++) printf("%x.", (unsigned)p[i]);
}
'''
sh = lambda *a, **k: subprocess.run(a, capture_output=True, text=True, **k)
words = lambda t: set(re.findall(r'[A-Za-z_]\w*', t))


def unit(path, arch, root=code):
    """the declarations of a file, as Cerberus takes them: without attributes and empty assembly"""
    with tempfile.TemporaryDirectory() as d:
        for h in 'stddef stdint string'.split(): open(f'{d}/{h}.h', 'w')
        t = sh('clang', f'--target={arch}-linux-gnu', '-O2', '-nostdinc', '-I' + d, f'-I{root}/include', f'-I{root}/c', '-E', '-P', '-D__attribute__(x)=', path, check=True).stdout
    t = re.sub(r'__asm__( volatile)?\("[^;]*\);', '(void)0;', re.sub(r'(?m)^#pragma.*', '', t))
    for a, b in ('memcpy', 'edge_copy'), ('memset', 'edge_set'), ('memmove', 'edge_move'), ('__builtin_ctzll', 'edge_ctz'), ('__builtin_alloca', 'malloc'): t = re.sub(rf'\b{a}\(', b + '(', t)
    for m in re.finditer(r'(?m)^typedef (.*\*)(\w+);\n', t): t = re.sub(rf'\b{m[2]} (?=\w+[,)])|(?<=\(){m[2]}(?=\)\w)', m[1], t.replace(m[0], ''))      # in and out are also names of parameters
    return parts(t)


def parts(t):
    out, depth, start, body = [], 0, 0, False
    for m in re.finditer(r'"[^"\n]*"|[{};]', t):
        if m[0] == '{': body = body or depth == 0 and t[start:m.start()].rstrip().endswith(')'); depth += 1
        depth -= m[0] == '}'
        if depth == 0 and (m[0] == ';' or m[0] == '}' and body): out.append(t[start:m.end()].strip()); start, body = m.end(), False
    return out


def defined(d):
    """the names that a declaration defines"""
    d = re.sub(r'_Alignas\((?:[^()]|\([^()]*\))*\) *', '', d)
    if d.startswith('enum'): return re.findall(r'[{,]\s*(\w+)', d)
    if d.startswith('typedef'): return re.findall(r'(\w+)(?:\[.*\]|\(.*\))?;$', re.sub(r'{.*}', '', d, flags=re.S), re.S)[:1]
    if d.endswith('}'): return re.findall(r'(\w+)\s*\(', d)[:1]
    while (e := re.sub(r'{[^{}]*}|\[[^\[\]]*\]', '', d)) != d: d = e
    return re.findall(r'(\w+)\s*[=,;]', d) if d.startswith('static') and '(' not in d else []


def joined(units):
    """it does not match structures of different units: one text, equal declarations once, and names that several units define renamed"""
    out, known = {}, {}
    for k, u in enumerate(units):
        while twice := {n for d in u for n in defined(d) if known.get(n, d) != d}:
            u = [re.sub(r'(?<![.\w])(?<!->)(%s)\b' % '|'.join(twice), rf'\1_{k}', d) for d in u]
        known.update((n, d) for d in u for n in defined(d)); out.update(dict.fromkeys(u))
    return list(out)


class Program:
    def __init__(s, units, short=False):
        names = re.compile(r'\bfastpq_(dsa_sample|kem_sample|dsa_eta\d|dsa_challenge)_portable\b')
        if short: units = [[names.sub(r'failing_\1', d) for d in units[0]]] + units[1:]
        s.decls = joined([parts(re.sub(r'/\*.*?\*/', '', START, flags=re.S))] + units)
        tree = sh('clang', '-w', '-fsyntax-only', '-Doffsetof=__builtin_offsetof', '-fno-color-diagnostics', '-Xclang', '-ast-dump', '-x', 'c', '-', input='\n'.join(d.split('{')[0] + ';' if d.endswith('}') else d for d in s.decls)).stdout
        s.types = {m[1]: (m[2], re.split(r', (?![^()]*\))', m[3]) if m[3] != 'void' else []) for m in re.finditer(r"FunctionDecl .* (\w+) (?:'[^']*':)?'(.*?) ?\((.*)\)'", tree)}
        for f in [f for f in s.types if f.startswith('failing_')]:      # the samplers that fail, as in Seam.lean
            n = len(s.types[f][1]); real = 'fastpq_%s_portable(%s)' % (f[8:], ', '.join(f'a{i}' for i in range(n)))
            s.decls.append(s.head(f) + (' { size_t v = %s; return *a1 %% 8 ? v : 0; }' % real if 'challenge' in f else ' { return *a1 %% 8 ? %s : a%d; }' % (real, n - 1)))
        s.uses = [(d, words(d)) for d in s.decls]
        s.bodies = {n: w for d, w in s.uses if not d.startswith(('typedef', 'enum')) for n in defined(d)}

    def head(s, f):
        r, ps = s.types[f]
        return '%s %s(%s)' % (r, f, ', '.join(re.sub(r'\(\*(\w*)\)', rf'(*\1 a{i})', p, 1) if '(*' in p else f'{p} a{i}' for i, p in enumerate(ps)) or 'void')

    @functools.cache
    def text(s, f):
        """what f needs, and the external functions that it names"""
        seen, todo = set(), [f, 'show', 'edge_move']
        while todo:
            if (x := todo.pop()) not in seen: seen.add(x); todo += s.bodies.get(x, ())
        need = lambda d, w: d.startswith(('typedef', 'enum', '_Static_assert')) or (seen & {*defined(d)} if defined(d) else w & seen & s.types.keys())
        return '\n'.join(d for d, w in s.uses if need(d, w)), sorted(x for x in seen & s.types.keys() - s.bodies.keys() if x.startswith('fastpq_'))


cells = lambda t: re.findall(r'<\d+\+\d+>|..', t)
def runs(t):
    """(offset, kind, cells) for the stretches of bytes, of undefined bytes, and for the pointers"""
    kind = lambda c: c[0] if c[0] in '<.?' else 'b'
    out = []
    for i, c in enumerate(cells(t)):
        if out and out[-1][1] == kind(c) != '<': out[-1][2].append(c)
        else: out.append((i, kind(c), [c]))
    return out


def put(at, t, place):
    r = ''
    for o, k, c in runs(t):
        if k == 'b': r += ''.join('(memcpy)(%s + %d, "%s", %d);\n' % (at, o + i, ''.join('\\x' + x for x in c[i:i + 2048]), len(c[i:i + 2048])) for i in range(0, len(c), 2048))
        if k == '<' and (p := place(*map(int, c[0][1:-1].split('+')))): r += '*(void **)(%s + %d) = %s;\n' % (at, o, p)
    return r


def look(at, t, place):
    """C that prints the memory at a place, and what it prints if the memory holds t; of undefined stretches the first and last byte"""
    c_, e = '', ''
    for o, k, c in runs(t):
        if k == 'b':
            b = bytes.fromhex(''.join(c)); n = len(b) // 8 * 8; c_ += 'show(%s + %d, %d);\n' % (at, o, len(b))
            for i in range(0, n, 256): e += '%x.' % functools.reduce(lambda h, j: (h ^ h >> 29) * 0x9e3779b97f4a7c15 + int.from_bytes(b[j:j + 8], 'little') & 2 ** 64 - 1, range(i, min(i + 256, n), 8), 0)
            e += ''.join('%x.' % x for x in b[n:])
        if k == '?': c_ += 'show(%s + %d, 1), show(%s + %d, 1);\n' % (at, o, at, o + len(c) - 1); e += 'UNSPEC.UNSPEC.'
        if k == '<' and (p := place(*map(int, c[0][1:-1].split('+')))): c_ += 'printf("%%d.", *(void **)(%s + %d) == %s);\n' % (at, o, p); e += '1.'
    return c_ + 'printf(" ");\n', e + ' '


def driver(P, r):
    """the program for a record, and what it has to print. External calls are replayed: their arguments and inputs are printed, their results put in place."""
    text, outer = P.text(r['f'])
    low, high = {b[0]: b[1] for b in r['before']}, {b[0]: b[1] + len(cells(b[3])) for b in r['before']}
    place = lambda b, o: f'(void *)(b{b} + {o - low[b]})' if b in low and low[b] <= o <= high[b] else None
    t = text + '\nunsigned char *p[12], %s; unsigned long w[12], step;\nunsigned long (*const steps[%d])(int);\n' % (', '.join(['*none'] + [f'*b{b}' for b in low]), len(r['outer']) + 1)
    for i, f in enumerate(outer):
        ret, ps = P.types[f]
        t += '%s { %s %ssteps[step++](%d); }\n' % (P.head(f), ''.join(f'p[{k}] = (void *)a{k}; ' if '*' in p else f'w[{k}] = a{k}; ' for k, p in enumerate(ps)), 'return ' * (ret != 'void'), i)
    want = ''
    for n, x in enumerate(r['outer']):
        t += f'static unsigned long s{n}(int f) {{ printf("%d:", f);\n'; want += '%d:' % outer.index(x['f'])
        for k, (a, p) in enumerate(zip(x['args'], P.types[x['f']][1])):
            if '*' not in p: t += f'printf("%lu,", w[{k}]);\n'; want += f'{a},'
            elif a == 0 or a[0] in low: t += 'printf("%%d,", p[%d] == %s);\n' % (k, place(*a) if a else 0); want += '1,'
            elif j := [j for j, b in enumerate(x['args'][:k]) if isinstance(b, list) and b[0] == a[0]]:      # in the same object as an earlier argument
                t += f'printf("%ld,", (long)(p[{k}] - p[{j[0]}]));\n'; want += '%d,' % (a[1] - x['args'][j[0]][1])
        near = lambda b, o: next((f'(void *)(p[{k}] + {o - a[1]})' for k, a in reversed(list(enumerate(x['args']))) if isinstance(a, list) and a[0] == b), None)
        at = lambda w: f'p[{w[0]}]' if len(w) == 1 else f'(*(unsigned char **)(p[{w[0]}] + {w[1]}) + {w[2]})'
        for w, size, align, ins in x.get('areas', []):      # the area lies in an object and is aligned
            t += f'if ((unsigned long){at(w)} % {align}) __builtin_unreachable(); none = {at(w)} + {size};\n'
            for o, c in ins if 'value' in x else []: a, b = look(f'{at(w)} + {o}', c, lambda *_: None); t += a; want += b
        if 'edge_copy' in x['f']: t += 'if (w[2] < 32 || (unsigned long)p[1] - (unsigned long)p[0] < 32 || (unsigned long)p[0] - (unsigned long)p[1] < w[2]) __builtin_unreachable(); edge_move(p[0], p[1], w[2]);\n'
        for (w, *_), l in zip(x.get('areas', []), x.get('written', [])): t += ''.join(put(f'{at(w)} + {o}', c, near) for o, c in l)
        t += 'return %du; }\n' % (x['value'] or 0) if 'value' in x else 'return *(unsigned long *)"beyond"; }\n'
    t += 'static unsigned long last(int f) { return *(unsigned long *)"beyond"; }\nunsigned long (*const steps[])(int) = {%slast};\nint main(void) {\n' % ''.join(f's{n}, ' for n in range(len(r['outer'])))
    for b, lo, align, c in r['before']:      # aligned no more than the block is known to be
        pad = (align + lo) % 64; t += f'_Alignas(64) unsigned char m{b}[{pad + len(cells(c)) or 1}]; b{b} = m{b} + {pad};\n'
    t += ''.join(put(f'b{b}', c, place) for b, _, _, c in r['before'])
    ret = P.types[r['f']][0]
    call = '%s(%s)' % (r['f'], ', '.join(place(*a) if isinstance(a, list) else f'{a}u' if a else '0' for a in r['args']))
    t += call + ';\n' if ret == 'void' else 'printf("%%lu ", (unsigned long)(%s)%s);\n' % ('unsigned' if ret == 'int' else ret, call)
    if ret != 'void': want += '%s ' % ('UNSPEC' if r.get('value') is None else r['value'])
    for b, _, _, c in r.get('after', []): a, e = look(f'b{b}', c, place); t += a; want += e
    return t + 'printf("%lu\\n", step); return 0; }\n', want + str(len(r['outer']))


def cerberus(file):
    try: r = sh('bash', '-c', 'ulimit -s unlimited; OCAMLRUNPARAM=s=16M exec "$@"', '', 'cerberus', '--nolibc', '--nostdinc', '--rewrite', '--exec', MODEL, file, timeout=LIMIT)
    except subprocess.TimeoutExpired: return 'timeout', ''
    ub = re.search(r'undefined behaviour[:)] ?(.*)|null function pointer()', r.stdout + r.stderr)
    at = re.search(r'(\S+):(\d+):(\d+):', r.stdout + r.stderr)
    line = open(at[1]).read().split('\n')[int(at[2]) - 1] if at and os.path.exists(at[1]) else ''
    if ub: return ('result', 'a call that was not recorded') if '"beyond"' in line else ('undefined', ub[0][21:90] + ' at ' + line[int(at[3]) - 1 if at else 0:][:150])
    if r.returncode or 'OTHER ERROR' in r.stdout or not r.stdout.endswith('\n'): return 'unread', ' '.join((r.stdout[-300:] + r.stderr).split())[:300]
    return 'result', r.stdout.strip('\n')


def compare(P, r, name='', wraps=False):
    """(verdict, call, mine, theirs)"""
    t, want = driver(P, r)
    with tempfile.TemporaryDirectory() as d:
        open(d + '/m.c', 'w').write(t); kind, text = cerberus(d + '/m.c')
        if wraps and kind == 'undefined' and 'after' in r and re.match("an exceptional condition|the (value|left operand) of a '<<'", text):      # clang has to confirm the overflow
            sh('clang', '-w', '-Doffsetof=__builtin_offsetof', '-fsanitize=signed-integer-overflow,shift-base', '-fsanitize-trap=all', '-o', d + '/m', d + '/m.c', check=True)
            if sh(d + '/m').returncode in (-4, -5): kind = 'overflow'
    if kind in ('timeout', 'unread', 'overflow'): verdict = kind
    elif 'after' not in r: verdict = 'both refuse' if kind == 'undefined' else 'stricter'
    else: verdict = 'equal' if kind == 'result' and want == text else 'DIFFERENT'
    k = len(os.path.commonprefix([want, text])) if verdict == 'DIFFERENT' and kind == 'result' else 0
    return verdict, name or r['f'], want[max(k - 40, 0):] if 'after' in r else 'stuck', text[max(k - 40, 0):]


def report(name, rows, strict=False):
    n = collections.Counter(r[0] for r in rows)
    print('%s: %s' % (name, ', '.join('%d %s' % (v, k) for k, v in sorted(n.items()))), flush=True)
    for kind in ('DIFFERENT', 'unread', 'timeout', 'not read by ours', 'stricter'):
        for r in [r for r in rows if r[0] == kind and (env('SHOW') or r[2] not in ('stuck', ''))][:int(env('SHOW', 3))]: print('  ', kind, *[x[:int(env('WIDE', 300))] for x in r[1:]], sep='\n     ')
    return (not n['equal']) + (len(rows) - n['equal'] if strict else n['DIFFERENT'] + sum(r[0] in ('unread', 'timeout') and r[2] != 'stuck' for r in rows))


def item(k): return task[0](task[1][k])
def each(f, l):
    global task; task = f, list(l)
    with multiprocessing.get_context('fork').Pool(JOBS) as pool: return pool.map(item, range(len(task[1])), 1)


def interpret(*args, calls=None, limit=0, clean=True, **more):
    """the records of a run of the interpreter; None if it does not read the text"""
    with tempfile.TemporaryDirectory() as d:
        r = sh('bash', '-c', 'ulimit -s 1000000; exec timeout "$@"', '', str(limit), seam, *args, input=calls, cwd=lean, env=dict(os.environ, DUMP=d + '/out', **more))
        if 'uncaught exception' in r.stderr: return None
        assert r.returncode == 0 or not clean, f'{args[0]} does not run here: {r.stdout[:300]}'
        return [json.loads(l) for l in open(d + '/out') if l.endswith('}\n')]


def alone(text, calls, name):
    with tempfile.TemporaryDirectory() as d:
        open(d + '/t.c', 'w').write(text); rs = interpret(d + '/t.c', '--run', calls=''.join(c + '\n' for c in calls))
        if rs is None: return [('not read by ours', name, '', '')]
        assert len(rs) == len(calls)
        P = Program([unit(d + '/t.c', 'x86_64')])
    return [compare(P, r, name) for r in rs]


def undefined():
    """one line of undefined.txt is the body of a function; Cerberus or the standard calls each undefined"""
    head = fuzz.HEAD + 'typedef struct { uint64_t x[2]; } pair;\ntypedef struct { uint16_t k; inner n; } odd;\ntypedef struct { uint64_t x; uint8_t y; } tail;\nstatic const tail tails[2] = {{1, 2}, {3}};\nstatic int *dead(void) { int x = 1, *p = &x; return p; }\nstatic int none_(int x) { if (x > 1000) return 1; }\nstatic int two(int x, int y) { return x + y; }\n'
    lines = [l.rstrip('\n') for l in open(here + '/undefined.txt') if l[0] != '#']
    rows = each(lambda l: alone(head + 'uint64_t fastpq_f(uint8_t *o, uint64_t a, uint64_t m0) { int m = m0; %s }\n' % l.removeprefix('ok ').replace('none(', 'none_('), ['0 fastpq_f b:%s 1 2147483647' % ('01' * 32)], l)[0], lines)
    wrong = [r for r in rows if (r[0] != 'equal' if r[1].startswith('ok ') else r[2] not in ('stuck', ''))]
    for r in wrong + rows * bool(env('SHOW')): print('  ', r[0], '|', r[1], '|', r[3])
    return report('undefined', rows) + len(wrong)


def fuzz_():
    def one(seed):
        R = random.Random(seed); f = fuzz.Gen(R).func('fastpq_f')
        return alone(fuzz.HEAD + f, ['0 fastpq_f b:%s %d %d %d' % (R.randbytes(32).hex(), a, b, R.randrange(256)) for a, b in ((0, 5), (2 ** 64 - 1, 2 ** 31), (R.getrandbits(64), R.getrandbits(32)))], f[230:])
    return report('fuzz', [r for l in each(one, range(100 * int(env('SEEDS', 20)))) for r in l])


@functools.cache
def program(target, short=False, root=code):
    files = {'api_x86': ['api.c'], 'api_a64': ['api.c'], 'init': ['sha3.c'], 'portable': ['target_portable.c'] + ROUTINES}.get(target, [f'target_{target}.c'])
    return Program([unit(f'{root}/c/{f}', ARCH[target], root) for f in files], short)


def api():
    """api.c and sha3.c: every function for each target, with and without the other bits of cpu, and for both results of the target's function"""
    bad, R = 0, random.Random(1)
    for name, cpus in ('api_x86', [0, 1, 2, 3, 7, 4, 200]), ('api_a64', [0, 4 + 256, 5, 6 + 768, 8 + 512, 1 + 256]), ('init', [0, 3, 2 ** 32 - 1]):
        P = program(name); calls = []
        size = lambda p: 256 if 'sha3' in p else eval(re.search(r'\[([^\]]*)\]; } %s;' % p.split()[-2], '\n'.join(P.decls))[1]) if 'fastpq' in p else 32
        for f in [f for f in P.bodies if f.startswith('fastpq_') and 'edge' not in f]:
            for cpu in cpus:
                for v in 0, 1:
                    key = lambda p: 'b:' + ('00' * 200 * ('sha3' in p) + (cpu | (R.random() < .9 and 'sha3' not in p) << 31).to_bytes(4, 'little').hex()).ljust(2 * size(p), '0' if 'const' in p or 'sha3' in p else '?')
                    calls.append(f'{v} {f} ' + ' '.join(key(p) if '*' in p else str(cpu if k == 0 else R.randrange(99)) for k, p in enumerate(P.types[f][1])))
        rs = interpret(f'Gen/Text/{name}.c', '--run', calls='\n'.join(calls) + '\n'); assert len(rs) == len(calls)
        bad += report(name, each(lambda r: compare(P, r), rs), True)
    return bad


def record(target, short):
    """the calls of seam.sh, in a file named by a hash of what they depend on"""
    files = [sigs, here + '/Seam.lean', here + '/seam.c'] + [f for d in ('Gen/Text/*.c', 'base/NistP/Edge/*.lean', 'base/NistP/Edge/include/*', 'TCB/*.lean', '../code/asm/*/*') for f in sorted(glob.glob(f'{lean}/{d}'))]
    path = f'{work}/{target}{"-short" * short}-{hashlib.sha256(b"".join(open(f, "rb").read() for f in files if os.path.isfile(f))).hexdigest()[:12]}.json'
    if not os.path.exists(path):
        groups = each(lambda g: interpret(target, sigs, env('ROUNDS', '1'), str(g[0]), ONLY=g[1], **({'SHORT': '1'} if short else {})), enumerate('sha3 512 768 1024 44 65 87'.split()))
        assert len({r['f'] for g in groups for r in g if top(r)}) == 63
        json.dump([r for g in groups for r in g], open(path, 'w'))
    return json.load(open(path))


top = lambda r: re.match('fastpq_(mlkem|mldsa|sha3)', r['f'])
def over(name, targets, pick=lambda r, short: top(r)):
    todo = [(t, short, r) for t in targets for short in (False, True) for r in record(t, short) if pick(r, short)]
    for t in targets: program(t), program(t, t == 'portable')
    assert todo
    todo.sort(key=lambda x: ('sign' not in x[2]['f'], '87' not in x[2]['f'], '65' not in x[2]['f']))      # the longest first
    rows = each(lambda x: compare(program(x[0], x[1] and x[0] == 'portable'), x[2]), todo)
    return sum(report(f'{name}, {t} ({len({x[2]["f"] for x in todo if x[0] == t})} functions)', [r for r, x in zip(rows, todo) if x[0] == t], True) for t in targets)


def routines(): return over('routines', ['portable'], lambda r, short: not top(r))
def calls():
    """one call for each function and value; with failing samplers, signing with a prepared key is run for ML-DSA-44 alone"""
    seen = set()
    return over('calls', ['portable'], lambda r, short: top(r) and not (short and re.search('(65|87)_sign_prepared', r['f'])) and (k := (r['f'], r.get('value'), short)) not in seen and not seen.add(k))
def over_(): return over('over', env('TARGETS', 'avx2 avx512y avx512 zen neon sha3 v2 apple').split())


EDITS = [(r' < (\w+)', r' <= \1'), (r'\[(\w+)\]', r'[\1 + 1]'), (r'\[(\w+)\]', r'[\1 - 1]'), (r' \+ 1\b', ' + 2'), (r' - 1\b', ''), (r'\(u?int\d+_t\)', ''), (r'\(u?int64_t\)', '(int)'), (r'<< (\d+)', r'<< (\1 + 16)'),
         (r'>> (\d+)', r'>> (\1 + 16)'), (r'\b(size_t|uint\d+_t|unsigned) (\w+) =', r'int \2 ='), (r'\b(size_t|u?int\d+_t|unsigned|int) (\w+) =', r'int8_t \2 ='), (r' = 0;', ';'), (r'\+\+', '--'), (r' & ', ' | '), (r'\b32\b', '33'),
         (r'(memcpy|memset|edge_copy)\(([\w>-]+)', r'\1(\2 + 1'), (r' \* ', ' / '), (r'sizeof (\S+)\)', r'sizeof \1 + 8)'), (r' \+ ', ' - ')]
WHERE = [('kem_portable.c', '512'), ('keccak_portable.c', 'sha3 512'), ('dsa_portable.c', '44'), ('dsa_sample_portable.c', '44'), ('mlkem.inc', '512'), ('mldsa.inc', '44'), ('sha3.inc', 'sha3'), ('pool.h', '512 44'), ('kem.h', '512'), ('dsa.h', '44')]
def mutants():
    """the code with one edit, in calls that reach it: undefined there has to be stuck here. The files of routines are edited in the portable target, the others in avx2 or neon."""
    host = 'avx2' if os.uname().machine == 'x86_64' else 'neon'
    plain = functools.cache(lambda t, g: interpret(t, sigs, '1', ONLY=g))
    def one(seed):
        R = random.Random(seed); f, g = R.choice(WHERE); g = R.choice(g.split()); target = 'portable' if 'portable' in f else host
        t = open(f'{code}/c/{f}').read(); a, b = R.choice(EDITS)
        at = [m for m in re.finditer(a, t) if '/*' not in t[t.rfind('\n', 0, m.start()):m.start()] and t[t.rfind('\n', 0, m.start()) + 1:][:2] not in (' *', '#i')]
        if not at: return []
        m = R.choice(at); what = '%s:%d %s -> %s ' % (f, t.count('\n', 0, m.start()) + 1, m[0], m.expand(b))
        with tempfile.TemporaryDirectory() as d:
            for x in 'code/c', 'code/include', 'lean/tools': shutil.copytree(f'{lean}/../{x}', f'{d}/{x}')
            open(f'{d}/code/c/{f}', 'w').write(t[:m.start()] + m.expand(b) + t[m.end():]); os.makedirs(d + '/lean/Gen/Text')
            if sh('python3', d + '/lean/tools/expand.py').returncode: return [('not compiled', what, '', '')]
            rs = interpret(target, sigs, '1', limit=150, clean=False, ONLY=g, TEXT=f'{d}/lean/Gen/Text/{target}.c', FILES=d + '/lean/Gen/Text')
            if rs is None: return [('not read by ours', what, '', '')]
            P = program.__wrapped__(target, False, d + '/code')
        rs = [r for r in rs if bool(top(r)) != (target == 'portable') and P.text(r['f']) != program(target).text(r['f'])]
        new = [r for r in rs if r not in plain(target, g)]
        return [compare(P, r, what + r['f'], target == 'portable') for r in new[:1] + new[-1:][:len(new) - 1] + R.sample(rs, min(1, len(rs)))] or [('not reached', what, '', '')]      # Link.lean defines overflow
    for t, g in {('portable' if 'portable' in f else host, g) for f, l in WHERE for g in l.split()}: program(t); plain(t, g)
    return report('mutants', [r for l in each(one, range(int(env('MUTANTS', 300)))) for r in l])


FAULTS = [('Core', x) for x in [
    ('2 ^ t.bits ≤ 2 * n', '2 ^ t.bits < 2 * n'), ('if t.wraps ∨ t.val', 'if true ∨ t.val'), ('else t.fit ((t.val a).tdiv', 'else t.fit ((t.val a).fdiv'), ('(t.val a).tmod', '(t.val a).fmod'),
    ('else (t.fit ((t.val a).tdiv (t.val b))).map', 'else (some 0).map'), ('(t.wraps ∨ 0 ≤ t.val a)', 'True'), ('.shr => if b < t.bits', '.shr => if b ≤ t.bits'), ('t.pat (t.val a >>> b)', 'a >>> b'),
    ('t.val a < t.val b', 'a < b'), ('(List.range t.bits).find? a.testBit', 'some (((List.range t.bits).find? a.testBit).getD 64)'), ('&& p.off + n ≤ p.hi &&', '&& p.off ≤ p.hi &&'),
    ('∧ o ≤ p.hi', '∧ o ≤ p.hi + 8'), ('if p.lo ≤ o ∧', 'if (p.lo : Int) ≤ o + 8 ∧'), ('if over ||', 'if true ||'), ('if v.before b then v else .unset', 'if v.before b then v else v'),
    ('| .unset => none\n  | _ => some true', '| _ => some true'), ('t.pat (s.val a)', 't.pat a'), ('.replicate n .unset, true', '.replicate n (.byte 0), true'), ('if j = .cont then', 'if j = .cont ∨ j = .brk then')]] + [('ReadC', x) for x in [
    ('.bits < 32 then', '.bits < 16 then'), ('s.bits == t.bits && !s.signed', 's.bits == t.bits && s.signed'), ('(32, false, u || !dec)', '(32, false, true)'), ('("&", 5,', '("&", 7,'), ('("<<", 8,', '("<<", 9,'),
    ('let off := (l.size + a - 1) / a * a', 'let off := (l.size + 7) / 8 * 8'), ('size := (l.size + l.align - 1) / l.align * l.align', 'size := l.size'), ('let zeros := !whole && covered < size', 'let zeros := false && whole && covered < size'),
    ('(.obj y p.ty)\n        first', '(.obj x p.ty)\n        first'), ('if !old then', 'if !old || old then'), ('(← value a, ← value b)\n  unordered a.code b.code', '(← value a, ← value b)'),
    ('if y.writes.contains x then', 'if y.writes.contains (x + 99) then'), ('if o == .shl || o == .shr then', 'if o == .ctz then'), ('if b.isConst && !a.isConst then', 'if false then'), (' && a.align l ≤ b.align l', ''), ('  unpadded t\n  let zeros', '  let zeros'),
    ('let clear := [Item.code (.set slot .unset)]', 'let clear := [Item.code (.set slot (.num 0))]')]] + [('Cpp', ('then 8 else 10', 'then 10 else 10'))]
def seeded():
    """faults in the semantics and the parser, one at a time: undefined or fuzz has to report each"""
    def build(k):
        f, (a, b) = FAULTS[k]; d = f'{work}/seeded{k}'; shutil.rmtree(d, True)
        shutil.copytree(work, d, ignore=lambda at, l: [x for x in l if x.endswith('.json') and x != 'lake-manifest.json' or x.startswith('seeded') or at.endswith('NistP') and x not in ('Edge', 'Machine')])
        t = open(f'{d}/NistP/Edge/{f}.lean').read(); assert t.count(a) == 1, a
        open(f'{d}/NistP/Edge/{f}.lean', 'w').write(t.replace(a, b)); r = sh('lake', 'build', 'seam', cwd=d); assert r.returncode == 0, (a, r.stdout[-600:])
        return d
    run = lambda d: sh(sys.executable, __file__, 'undefined', 'fuzz', env=dict(os.environ, WORK=d, SEEDS='3'))
    assert run(work).returncode == 0
    missed = differ = 0
    for d, (f, (a, b)) in zip(each(build, range(len(FAULTS))), FAULTS):
        r = run(d); shutil.rmtree(d); differ += 'DIFFERENT' in r.stdout
        if r.returncode != 1 or r.stderr: missed += 1; print('   missed', f, a, r.stderr[-200:])
    print(f'seeded: {len(FAULTS) - missed} of {len(FAULTS)} reported, {differ} as a difference from Cerberus')
    return missed


if __name__ == '__main__':
    if sys.argv[1:2] == ['record']: [record(t, short) for t in sys.argv[2:] for short in (False, True)]
    else: sys.exit(bool(sum(globals()[s + '_' * (s in ('fuzz', 'over'))]() for s in sys.argv[1:] or 'undefined fuzz api routines calls over mutants seeded'.split())))
