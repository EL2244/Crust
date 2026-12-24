#!/usr/bin/env python3
"""build.py WORK [STEP...] [--sets 44,65,87] [--jobs N] [--only M,N] [--write]
Builds the proofs of each parameter set (lean/shared and lean/common with lean/SET) from source in the folder WORK, goes on where it stopped, and then runs the steps.
  reduce  Reductions.lean, and the counts of Counts.lean against SET/counts.txt
  print   the C in code/SET equals what is printed from the program under the theorems; its trees go to WORK for parse.py
  images  print, and then: the files in code/SET/x64 and a64 hold the binaries under the theorems, and the compiler and listing.py write them again
--only builds the modules M, N and what lies under them. --write writes counts.txt and code/SET.
It needs the Lean of lean-toolchain (on the path, or LEANROOT), Lake, which fetches the Mathlib of lake-manifest.json, Python 3, a C compiler, LLVM 18, and binutils for both processors. The last line is PASSED or FAILED."""
import collections, hashlib, os, re, resource, shutil, struct, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

args = sys.argv[1:]
if not args or args[0][0] == '-': sys.exit(__doc__)
opt = lambda n, d: args[args.index(n) + 1] if n in args else d
WORK, SETS, JOBS = os.path.realpath(args[0]), opt('--sets', '44,65,87').split(','), int(opt('--jobs', os.environ.get('JOBS', len(os.sched_getaffinity(0)))))
STEPS, WRITE = [a for a in args[1:] if a in ('reduce', 'print', 'images')], '--write' in args
LEAN = os.path.dirname(os.path.dirname(os.path.realpath(__file__))); CODE = os.path.dirname(LEAN) + '/code'
ROOT = os.environ.get('LEANROOT') or subprocess.run(['lean', '--print-prefix'], cwd=LEAN, capture_output=True, text=True).stdout.strip()
hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
resource.setrlimit(resource.RLIMIT_STACK, (min(1 << 30, hard % (1 << 63)), hard)); sys.setrecursionlimit(100000); sys.set_int_max_str_digits(0)
read = lambda p: open(p, encoding='utf8', newline='').read()
sha = lambda t: hashlib.sha256(t.encode()).hexdigest()
tree = lambda d: sorted(os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) for f in fs)
def write(p, t):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf8', newline='') as f: f.write(t)
failed, LIBRARY = [], ''
def fail(*a): failed.append(a[0]); print('FAILED', *a, flush=True)
def call(cmd, s, **env):
    env = dict(os.environ, LC_ALL='C.UTF-8', LEAN_SYSROOT=ROOT, LEAN_PATH='%s/%s:%s' % (WORK, s, LIBRARY), LEAN_NUM_THREADS='1', PATH=ROOT + '/bin:' + os.environ['PATH'], **env)
    p = subprocess.run(cmd, cwd=WORK, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace')
    return p.returncode, p.stdout
def pool(items, job, needs=lambda k: ()):
    todo, running, done = list(items), {}, set()
    with ThreadPoolExecutor(JOBS) as ex:
        while True:
            for k in [k for k in todo if all(d in done for d in needs(k))][:JOBS - len(running)]: todo.remove(k); running[ex.submit(job, k)] = k
            if not running: return done
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                k = running.pop(f)
                if f.result(): done.add(k)
os.makedirs(WORK + '/cache', exist_ok=True)
if read(LEAN + '/lean-toolchain').strip().split(':v')[1] + ',' not in call(['lean', '--version'], '')[1]: sys.exit('FAILED: another version of Lean')

# ---- build; a module whose text and imports are the same for two sets is built once
home, text, key, deps, PIN = {}, {}, {}, {}, read(LEAN + '/lake-manifest.json')
FLAGS = ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-Dlinter.all=false', '-DElab.async=false', '--tstack=262144']
OTHERS = {os.path.realpath(LEAN + '/../../000010-single-framework/lean'): ['-Dlinter.all=false'],
          os.path.realpath(LEAN + '/../../000014-standards/lean'): ['-DautoImplicit=false'],  # with the options of their lakefiles
          os.path.realpath(LEAN + '/../../000015-processor-model/lean'): ['-Dlinter.all=false', '-DElab.async=false', '-DmaxHeartbeats=4000000', '-DautoImplicit=false']}
def visit(s, m):
    if (s, m) in key: return
    t = text[s, m] = read('%s/%s.lean' % (home[s, m], m.replace('.', '/')))
    found = dict.fromkeys(re.findall(r'(?m)^(?:public |meta |private )*import (?:all )?([\w.]+)', t))
    deps[s, m] = [(s, d) for d in found if d.split('.')[0] not in ('Init', 'Std', 'Lean', 'Mathlib')]
    for d in deps[s, m]: visit(*d)
    key[s, m] = sha(m + sha(t) + ' '.join(OTHERS.get(home[s, m], FLAGS)) + ''.join(key[d] for d in deps[s, m]) + PIN * any(d.startswith('Mathlib') for d in found))
for s in SETS:
    found = lambda ds: [(f[:-5].replace('/', '.'), d) for d in ds for f in tree(d) if f.endswith('.lean') and f[0] != '.']
    mods = found((LEAN + '/shared', LEAN + '/common', LEAN + '/' + s))
    for m, d in mods + found(OTHERS):
        if (s, m) in home: sys.exit('FAILED: two files for ' + m)
        home[s, m] = d
    for m in opt('--only', ','.join(dict(mods))).split(','): visit(s, m)
first = {k: v for v, k in reversed(list(key.items()))}
if any('\nimport Mathlib' in t for t in text.values()):
    lake = lambda *a: subprocess.run([ROOT + '/bin/lake', *a], cwd=LEAN, env=dict(os.environ, PATH=ROOT + '/bin:' + os.environ['PATH']), stdout=subprocess.PIPE, text=True)
    if lake('exe', 'cache', 'get').returncode or not (LIBRARY := lake('env', 'printenv', 'LEAN_PATH').stdout.strip()): sys.exit('FAILED: Lake cannot fetch Mathlib')
PARTS = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig', '.ilean')
source = lambda s, m: [*OTHERS.get(home[s, m], FLAGS), '-R', home[s, m], '%s/%s.lean' % (home[s, m], m.replace('.', '/'))]
def build(k):
    o, c = '%s/%s/%s' % (WORK, k[0], k[1].replace('.', '/')), WORK + '/cache/' + key[k]
    os.makedirs(os.path.dirname(o), exist_ok=True)
    for x in PARTS:
        if os.path.lexists(o + x): os.remove(o + x)
    fresh = not os.path.exists(c + '.built')
    if fresh:
        code, log = call(['lean', '-j1', '-o', o + '.olean', '-i', o + '.ilean', *source(*k)], k[0])
        if code or 'declaration uses' in log: return fail('build', *k, log[:1500])
    for x in PARTS:
        a, b = (o + x, c + x) if fresh else (c + x, o + x)
        if fresh and os.path.exists(b): os.remove(b)
        if os.path.exists(a): os.link(a, b)
    write(c + '.built', ''); return True
height, t0 = dict.fromkeys(key, 0), time.time()
for k in reversed(list(key)):
    for d in deps[k]: height[d] = max(height[d], height[k] + 1)
built = pool(sorted(key, key=lambda k: -height[k]), build, lambda k: deps[k] + [first[key[k]]] * (first[key[k]] != k))
print('build: %d of %d modules (%d distinct) in %d s' % (len(built), len(key), len(first), time.time() - t0), flush=True)
if len(built) < len(key): sys.exit('FAILED')
files = {(home[k], k[1]): t.count('\n') for k, t in text.items()}
print('source: %d lines in %d files; modules of a set:' % (sum(files.values()), len(files)), *[sum(k[0] == s for k in key) for s in SETS], flush=True)

def same(step, made, there, names):
    if WRITE:
        for f in names: os.makedirs(os.path.dirname(there + '/' + f), exist_ok=True); shutil.copy(made + '/' + f, there + '/' + f)
    bad = [f for f in names if not os.path.exists(there + '/' + f) or open(made + '/' + f, 'rb').read() != open(there + '/' + f, 'rb').read()]
    return fail(step, there, *bad) if bad or not names else True

def reduce(s):
    code, log = call(['lean', '--run', LEAN + '/tools/Reductions.lean'], s)
    rows, out = log.strip().split('\n'), '%s/reduce-%s' % (WORK, s)
    if code: return fail('reduce', s, '\n'.join(x for x in rows if not x.startswith('at '))[-3000:])
    files = collections.defaultdict(set)
    for w in map(str.split, rows[:-1]): files[w[2]].update(range(int(w[3]), int(w[4]) + 1))
    shown = {m: [x for k, x in enumerate(text[s, m].split('\n'), 1) if k in l and x.strip()] for m, l in sorted(files.items()) if (s, m) in text and not m.startswith('OnBinary.Bin')}
    write(out + '/reductions.txt', ''.join('\n-- %s\n' % m + ''.join(x + '\n' for x in l) for m, l in shown.items()))
    code, log = call(['lean', LEAN + '/tools/Counts.lean'], s); write(out + '/counts.txt', log)
    if code: return fail('reduce', s, log[-800:])
    if same('reduce', out, LEAN + '/' + s, ['counts.txt']): print('reduce %s: %s; %d lines in %s' % (s, rows[-1], sum(map(len, shown.values())), os.path.basename(out)), flush=True)

def native(s, tool):
    """tools/TOOL.lean and the modules under it, compiled"""
    out, mods = '%s/%s-%s' % (WORK, tool, s), set()
    def below(k):
        if k not in mods: mods.add(k); [below(d) for d in deps[k]]
    for m in re.findall(r'(?m)^import ([\w.]+)', read('%s/tools/%s.lean' % (LEAN, tool))):
        if (s, m) in key: below((s, m))
    def cc(k):
        o = WORK + '/cache/' + (key[k] if k else sha(read('%s/tools/%s.lean' % (LEAN, tool)) + ''.join(sorted(key[x] for x in mods))))
        if not os.path.exists(o + '.o'):
            t = '%s.%s.%s' % (o, tool, s)
            code, log = call(['lean', '-c', t + '.c', *(source(*k) if k else [*FLAGS, '-R', LEAN + '/tools', '%s/tools/%s.lean' % (LEAN, tool)])], s)
            if not code: code, log = call(['cc', '-O1', '-fPIC', '-DNDEBUG', '-w', '-I' + ROOT + '/include', '-c', t + '.c', '-o', t + '.o'], s)
            if code: return fail(tool, k, log[:800])
            os.replace(t + '.o', o + '.o')
        return o + '.o'
    with ThreadPoolExecutor(max(1, JOBS // 3)) as ex: objs = list(ex.map(cc, [None, *mods]))
    code, log = call(['cc', '-o', out, *filter(None, objs), '-L%s/lib/lean' % ROOT, '-Wl,--no-as-needed', '-lleanshared', '-lleanshared_1', '-lleanshared_2', '-lInit_shared',
                      '-Wl,-rpath,%s/lib/lean' % ROOT, '-Wl,-rpath,%s/lib' % ROOT, '-Wl,--allow-shlib-undefined'], s)
    return fail(tool, log[:800]) if code else out

def printed(s):
    out = '%s/printed-%s' % (WORK, s); shutil.rmtree(out, ignore_errors=True)
    code, log = call([native(s, 'Print') or 'false', out, '%s/trees-%s.json' % (WORK, s)], s)
    if code: return fail('print', s, log[-800:])
    extra = {f for f in tree('%s/%s' % (CODE, s)) if f.split('/')[0] not in ('x64', 'a64')} - set(tree(out))
    if extra: fail('print', s, 'files that are not printed:', *extra)
    if same('print', out, '%s/%s' % (CODE, s), tree(out)): print('print %s: %d files equal the printed program' % (s, len(tree(out))), flush=True)

# ---- binaries: target triple, ELF machine, property of the note (IBT and SHSTK, BTI), macro
TARGET = {'x64': ('x86_64-linux-gnu', 62, 0xc0000002, '__x86_64__'), 'a64': ('aarch64-linux-gnu', 183, 0xc0000000, '__aarch64__')}
def assembly(b, prop):
    t, at, names = '/* The image: these bytes and nothing else. */\n\t.text\n\t.balign 64\n\t.globl mldsa_image\nmldsa_image:\n', 0, {e[0]: n for n, e in b['entry'].items()}
    for part in b['parts']:
        if at in names: t += '\t.globl {0}\n\t.type {0}, %function\n{0}:\n'.format('mldsa_' + names[at])
        t += ''.join('\t.byte ' + ','.join(map(str, part[i:i + 32])) + '\n' for i in range(0, len(part), 32)); at += len(part)
    return t + '\t.section .note.GNU-stack,"",%%progbits\n\t.section .note.gnu.property,"a"\n\t.balign 8\n\t.long 4, 16, 5\n\t.asciz "GNU"\n\t.long 0x%x, 4, %d, 0\n' % (prop, 1 + (prop & 2))
def declarations(b):
    arr = lambda n, out, k: ('' if out == 'true' else 'const ') + ('uint8_t *%s, uint64_t %s_len' % (n, n) if k == '-' else 'uint8_t %s[%s]' % (n, k))
    return ['typedef union mldsa_work { uint64_t align_; uint8_t bytes[%d]; } mldsa_work;\n' % max(e[1] for e in b['entry'].values()), '#define MLDSA_STACK_BYTES %d\n' % b['stack']] + [
        'void mldsa_%s(const mldsa_io *io, mldsa_work *work, %s);\n' % (n, ', '.join(arr(*x.split(':')) for x in e[2].split(','))) for n, e in b['entry'].items()]
def elf(d):
    """machine, sections (name: type, flags, alignment, content) and global symbols (name, section, value)"""
    at, (size, n, names) = struct.unpack_from('<Q', d, 40)[0], struct.unpack_from('<HHH', d, 58)
    raw = [struct.unpack_from('<IIQQQQIIQQ', d, at + size * i) for i in range(n)]
    body = lambda x: d[x[4]:x[4] + x[5]] if x[1] != 8 else bytes(x[5])
    name = lambda t, k: t[k:t.index(b'\0', k)].decode()
    secs = [(name(body(raw[names]), x[0]), x) for x in raw]
    syms = [(name(body(raw[x[6]]), y[0]), secs[y[3]][0] if y[3] < n else '?', y[4]) for _, x in secs if x[1] == 2 for y in struct.iter_unpack('<IBBHQQ', body(x)) if y[1] >> 4]
    return struct.unpack_from('<H', d, 18)[0], {k: (x[1], x[2], x[8], body(x)) for k, x in secs}, sorted(syms)
def images(s):
    code, log = call(['lean', '--tstack=1000000', '--run', LEAN + '/tools/Image.lean'], s)
    if code or not log.endswith('\nend\n'): return fail('images', s, log[-800:])
    B, tool = {t: {'entry': {}} for t in TARGET}, native(s, 'Compile') or 'false'
    for w in map(str.split, log.split('\n')[:-2]):
        if w[0] == 'entry': B[w[1]]['entry'][w[2]] = (int(w[3]), int(w[4]), w[5])
        elif w[0] == 'bytes': B[w[1]]['parts'] = [(int(v) % 256 ** int(n)).to_bytes(int(n), 'little') for n, v in (x.split(':') for x in w[2].split(','))]
        else: B[w[1]][w[0]] = int(w[2]) if w[0] == 'stack' else w[2]
    for t, b in B.items():
        d, made, data, (triple, machine, prop, _), before = '%s/%s/%s' % (CODE, s, t), '%s/compiled-%s-%s' % (WORK, s, t), b''.join(b['parts']), TARGET[t], len(failed)
        code, log = call([tool, made, t, 'nocheck'], s)
        if code: fail('images', s, t, log[-800:]); continue
        code, log = call([sys.executable, '-I', '-B', LEAN + '/tools/listing.py', made, '%s/%s/c/mldsa.c' % (CODE, s), made + '/listing.s'], s)
        if code: fail('images', s, t, log[-800:]); continue
        same('images', made, d, ['image.s', 'image.bin', 'image.spec', 'image.map', 'listing.s', 'mldsa.h'])
        if len(tree(d)) != 6: fail('images', d, 'holds other files')
        name = 'Bin' + t.upper()
        for m in (name, name + 'Data'):
            bare = lambda x: re.sub(r'(?s)/-.*?-/', '', x)
            if bare(read('%s/%s.lean' % (made, m))) != bare(text[s, 'OnBinary.Bin.' + m]): fail('images', s, m, 'is not what the compiler writes')
        if re.sub(r'(?m)^m_\w+:\n', '', read(d + '/image.s'), flags=re.A) != assembly(b, prop): fail('images', d, 'image.s is not the text of the image')
        if not all(x in read(d + '/mldsa.h') for x in declarations(b)): fail('images', d, 'mldsa.h does not declare the entries, workspace and stack')
        if open(d + '/image.bin', 'rb').read() != data: fail('images', d, 'image.bin differs')
        spec = 'stack %d\n' % b['stack'] + ''.join('entry %s %d %d\n' % (n, *e[:2]) for n, e in sorted(b['entry'].items(), key=lambda x: x[1]))
        if read(d + '/image.spec') != spec + ''.join('hook %s\n' % x.replace(':', ' ') for x in b['hooks'].split(',')): fail('images', d, 'image.spec differs')
        code, log = call(['llvm-mc', '-triple=' + triple, '-filetype=obj', d + '/image.s', '-o', made + '/image.o'], s)
        if code or log: fail('images', d, log[:300]); continue
        m, secs, syms = elf(open(made + '/image.o', 'rb').read())
        kind, flags, align, got = secs['.text']
        if (m, kind, flags, got) != (machine, 1, 6, data) or align % 16 or not align: fail('images', d, '.text is not the image')
        if any(x[0] in (4, 9) or x[3] and k not in ('.text', '.note.gnu.property', '.symtab', '.strtab', '.shstrtab') for k, x in secs.items()): fail('images', d, 'relocations or further sections')
        if syms != sorted([('mldsa_' + n, '.text', e[0]) for n, e in b['entry'].items()] + [('mldsa_image', '.text', 0)]): fail('images', d, 'the symbols are not the entries')
        if len(failed) == before: print('images %s %s: %d bytes, %d entries, workspace %d, stack %d' % (s, t, len(data), len(b['entry']), max(e[1] for e in b['entry'].values()), b['stack']), flush=True)
pool([(f, s) for f in STEPS for s in SETS], lambda w: {'reduce': reduce, 'print': printed, 'images': lambda s: (printed(s), images(s))}[w[0]](w[1]))
print('FAILED' if failed else 'PASSED'); sys.exit(bool(failed))
