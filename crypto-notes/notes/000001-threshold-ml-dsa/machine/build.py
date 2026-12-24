#!/usr/bin/env python3
"""usage: build.py FOLDER WORK [--jobs N] [--seed DONE]... [--generated] [--run] [--compile] [--only MODULE]...
Builds the proofs of FOLDER in WORK/FOLDER, outside this tree: the modules that claims.txt names for it, with all below them.
It goes on where it stopped. FOLDER/orders.txt lists what the further steps take.
  --generated  the C and Rust in the tree equal what is printed from the program, and the binaries equal those under the theorems; the compiler
               writes these binaries, their maps and the modules with bytes and hints again, and the listings assemble to them
  --run        printed code and the binaries for this processor sign, and a stock verifier judges
  --compile    builds the compiler alone and takes its step; files and listings are left in WORK/FOLDER/compiled
  --only       builds the named modules and stops
Objects and printers are taken from the other folders in WORK, and in each DONE, for modules whose source, options and Lean, and those of all modules below, are equal.
It needs Lean 4.34.1 (on the path, or LEANROOT), gcc, LLVM 18 and binutils for both processors, and for bridge/ Mathlib's files in ../lean; README.md names what --run needs.
The last line starts with PASSED if all steps held."""
import glob, hashlib, json, os, re, resource, shutil, subprocess, sys, time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

args = sys.argv[1:]
def option(name): return [args[i + 1] for i, a in enumerate(args[:-1]) if a == name]
if len(args) < 2 or args[0][0] == '-' or args[1][0] == '-' or not re.fullmatch(r'(--jobs\n[1-9]\d*\n|--seed\n[^-].*\n|--generated\n|--run\n|--compile\n|--only\n[\w.]+\n)*', ''.join(a + '\n' for a in args[2:])): sys.exit(__doc__)
HERE = os.path.dirname(os.path.realpath(__file__))
folder, top, jobs = os.path.realpath(args[0]), os.path.realpath(args[1]), int((option('--jobs') or [4])[0])
if (top + '/').startswith(HERE + '/'): sys.exit('WORK must lie outside this tree')
name = os.path.relpath(folder, HERE); work = os.path.join(top, name)
seeds = [os.path.dirname(d) for t in [top, *option('--seed')] for p in ('/*/mark', '/*/*/mark') for d in glob.glob(os.path.realpath(t) + p) if d != work + '/mark']
W = lambda *p: os.path.join(work, *p)
L = os.environ.get('LEANROOT') or subprocess.run(['lean', '--print-prefix'], cwd=HERE, capture_output=True, text=True).stdout.strip() or sys.exit('no lean')
sys.setrecursionlimit(100000)
resource.setrlimit(resource.RLIMIT_STACK, (min(1 << 30, resource.getrlimit(resource.RLIMIT_STACK)[1] % (1 << 63)), resource.getrlimit(resource.RLIMIT_STACK)[1]))
read = lambda p: open(p, encoding='utf8', newline='').read()
sha = lambda t: hashlib.sha256(t.encode()).hexdigest()
rel = lambda m: m.replace('.', '/')
tree = lambda d: sorted(os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) for f in fs)
def write(p, t):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf8', newline='') as f: f.write(t)
def copy(a, b, link=False):
    os.makedirs(os.path.dirname(b), exist_ok=True)
    if os.path.lexists(b): os.remove(b)
    try: os.link(a, b) if link else shutil.copy(a, b)
    except OSError: shutil.copy(a, b)
failed, packages = [], []
def fail(step, *a): failed.append(step); print('FAILED', step, *a, flush=True)
def call(cmd, cwd, **env):
    os.makedirs(cwd, exist_ok=True)
    env = dict({k: os.environ[k] for k in ('PATH', 'HOME') if k in os.environ}, LC_ALL='C.UTF-8', LEANROOT=L, LEAN_SYSROOT=L, LEAN_PATH=':'.join([W('obj')] + packages), LEAN_NUM_THREADS='1', TMPDIR=cwd, PYTHONDONTWRITEBYTECODE='1', **env)
    p = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace')
    return p.returncode, p.stdout
LEAN = L + '/bin/lean'
VERSION = call([LEAN, '--version'], W('out'))[1]
if 'version 4.34.1,' not in VERSION: sys.exit('another version of Lean')

# ---- sources and modules, from the folder's part of claims.txt
part = re.search(r'(?ms)^part %s .*?(?=^part |\Z)' % re.escape(name), read(HERE + '/claims.txt')) or sys.exit('claims.txt has no part ' + name)
said, order, root, src = defaultdict(list), defaultdict(list), folder, {}
for table, lines in (said, part[0].replace('%', name)), (order, read(folder + '/orders.txt') if os.path.exists(folder + '/orders.txt') else ''):
    for w in map(str.split, lines.split('\n')):
        if w and w[0][0] != '#': table[w[0]].append(w[1:])
if set(order) - {'print', 'compile', 'images', 'play'}: sys.exit('FAILED orders')
flat = lambda table, k: [x for w in table[k] for x in w]
BESIDE = 'Common Fips204 Machine Small OnLists Keccak Base Standards Forms Isa'.split()  # what is taken from ../lean and from other notes
for d in said['part'][0][2:]:
    for f in tree(os.path.join(HERE, d)) if d[:2] != '..' else ['%s/%s' % (p, f) for p in BESIDE for f in tree(os.path.join(HERE, d, p))]:
        m = f[:-5].replace('/', '.')
        if not f.endswith('.lean'): continue
        if m in src: sys.exit('FAILED: two files for ' + m)
        src[m] = os.path.join(HERE, d, f)
listed = said['claim'] + said['witness']
if any(m.split('.')[0] in ('Init', 'Std', 'Lean', 'Mathlib', 'Batteries', 'Aesop') for m in src): sys.exit('FAILED: a module bears the name of a library')
outer, pins = ['Init', 'Std', 'Lean'], ''
if '$MATHLIB' in said['part'][0][1]:  # the compiled files that 'lake exe cache get' left in ../lean, at the revisions of the manifest
    outer.append('Mathlib'); pins = read(HERE + '/../lean/lake-manifest.json')
    for p in (p for p in json.loads(pins)['packages'] if 'rev' in p):
        d = HERE + '/../lean/.lake/packages/' + p['name']; packages.append(d + '/.lake/build/lib/lean')
        if call(['git', '-C', d, 'rev-parse', 'HEAD'], W('out')) != (0, p['rev'] + '\n'): sys.exit('FAILED: no %s at the revision of the manifest in ../lean' % p['name'])
flags = lambda m: (['-Dlinter.all=false', '-DmaxHeartbeats=4000000'] if m[:4] == 'Isa.' else flat(said, 'options')) + ['--tstack=262144']
text, deps, key = {}, {}, {}
bare = lambda t: re.sub(r'(?s)/-.*?-/|--[^\n]*', ' ', t)
def visit(m):
    if m in key: return
    if m not in src: sys.exit('FAILED: no module ' + m)
    text[m] = read(src[m])
    if re.search(r'\b(axiom|sorry|native_decide|bv_decide)\b', bare(text[m])): fail('words', m)
    found = dict.fromkeys(re.findall(r'(?m)^(?:public |meta |private )*import (?:all )?([\w.]+)', text[m]))
    deps[m] = [d for d in found if d.split('.')[0] not in outer]
    for d in deps[m]: visit(d)
    key[m] = sha(VERSION + ' '.join(flags(m)) + m + sha(text[m]) + ''.join(key[d] for d in deps[m]) + pins * any(d.split('.')[0] == 'Mathlib' for d in found))
    write(W('src', rel(m) + '.lean'), text[m])
ALONE = '--compile' in args
if ALONE and ({'--generated', '--run'} & set(args) or not order['compile']): sys.exit('--compile stands alone and needs a folder with binaries')
if {w[2] for w in order['compile']} != {os.path.relpath(d, folder) for d in glob.glob(folder + '/moulin/binary/gen*')}: sys.exit('FAILED orders: a folder of binaries is not compiled')
for m in option('--only') or [w[0] for w in order['compile']] + ([w[0] for w in listed] + [p.split('/lean/')[1].replace('/', '.') for p in flat(said, 'modules')]) * (not ALONE): visit(m)
unlisted = {n for w in listed * (not ALONE and '--only' not in args) for n in re.findall(r'(?m)^(?:#guard_msgs in )?#print axioms (\S+)', text[w[0]])} - {n for w in listed for n in w[1:]}
if unlisted: fail('claims.txt lacks', *sorted(unlisted))
def below(m, seen):
    if m not in seen:
        seen.add(m)
        for d in deps[m]: below(d, seen)
    return seen

# ---- build
PARTS = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')
def marked(d, m, what): p = os.path.join(d, 'mark', m + '.' + what); return os.path.exists(p) and read(p).split()[:2] == [key[m], what]
count = defaultdict(int)
def build(m):
    o = W('obj', rel(m))
    if not marked(work, m, 'built') and os.path.exists(W('mark', m + '.built')): os.remove(W('mark', m + '.built'))  # no mark outlives its object
    for d in [work] + seeds:
        if marked(d, m, 'built') and os.path.exists(os.path.join(d, 'obj', rel(m) + '.olean')):
            for x in PARTS if d != work else ():
                if os.path.exists(os.path.join(d, 'obj', rel(m) + x)): copy(os.path.join(d, 'obj', rel(m) + x), o + x, True)
            count['kept' if d == work else 'seeded'] += 1; break
    else:
        os.makedirs(os.path.dirname(o), exist_ok=True)
        for x in PARTS:
            if os.path.lexists(o + x): os.remove(o + x)
        code, log = call([LEAN, '-j1', *flags(m), '-R', W('src'), '-o', o + '.olean', W('src', rel(m) + '.lean')], W('out'))
        if code or 'declaration uses' in log: return fail('build', m, log[:1500])
        count['built'] += 1
    write(W('mark', m + '.built'), key[m] + ' built'); return True
def pool(items, job, needs=lambda m: ()):
    todo, running, done = list(items), {}, set()
    with ThreadPoolExecutor(jobs) as ex:
        while True:
            for m in [m for m in todo if all(d in done for d in needs(m))][:jobs - len(running)]: todo.remove(m); running[ex.submit(job, m)] = m
            if not running: return done
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                m = running.pop(f)
                if f.result(): done.add(m)
height, t0 = dict.fromkeys(key, 0), time.time()
for m in reversed(list(key)):
    for d in deps[m]: height[d] = max(height[d], height[m] + 1)
built = pool(sorted(key, key=lambda m: -height[m]), build, lambda m: deps[m])
print('build: %d of %d modules (%s) in %d s' % (len(built), len(key), ', '.join('%s %d' % x for x in sorted(count.items())), time.time() - t0), flush=True)
if len(built) < len(key): sys.exit('FAILED build')
if '--only' in args: print('PASSED, the named modules alone'); sys.exit()

# ---- compiled tools: a module with all below it, and the text of main if the module has none
LIBS = ['-L' + L + '/lib/lean', '-Wl,--no-as-needed', '-lleanshared', '-lleanshared_1', '-lleanshared_2', '-lInit_shared',
        '-Wl,-rpath,' + L + '/lib/lean', '-Wl,-rpath,' + L + '/lib', '-Wl,--allow-shlib-undefined']
def native(module, main=''):
    out = W('printer', sha(main + key[module])[:16])
    for d in [work] + seeds:
        if os.path.exists(os.path.join(d, os.path.relpath(out, work), 'print')): return os.path.join(d, os.path.relpath(out, work), 'print')
    write(out + '/Print.lean', main)
    def cc(m):
        kept = os.path.join(top, 'objects', key.get(m, '-') + '.o')  # shared by the tools of all folders
        if os.path.exists(kept): return copy(kept, out + '/' + m + '.o', True) or True
        lean = [*flags(m), '-R', W('src'), W('src', rel(m) + '.lean')] if m in key else ['Print.lean']
        code, log = call([LEAN, '-c', m + '.c', *lean], out)
        if not code: code, log = call(['gcc', '-O2', '-fPIC', '-DNDEBUG', '-w', '-I' + L + '/include', '-c', m + '.c', '-o', m + '.o'], out)
        if code: return fail('print', m, log[:600])
        if m in key: copy(out + '/' + m + '.o', kept + str(os.getpid()), True); os.replace(kept + str(os.getpid()), kept)
        return True
    call(['gcc', '-o', 'print'] + [m + '.o' for m in pool(['Print'] * bool(main) + [*below(module, set())], cc)] + LIBS, out)
    return out + '/print'
if not ALONE and '--generated' not in args: order.update(compile=[], print=[], images=[])
compiler = {module: native(module) for module in {w[0] for w in order['compile']}}
def compiled(t, module, arg, there, source, data):
    out, there, data = W('compiled', there, t), '%s/%s/%s' % (root, there, t), data + t.upper()
    shutil.rmtree(out, ignore_errors=True)
    code, log = call([compiler[module], out, t, arg], W('out'))
    if not code: code, log = call([sys.executable, '-I', '-B', HERE + '/tools/listing.py', out, root + '/' + source, out + '/listing.s'], W('out'))
    if code: return fail('compile', there, log[-600:])
    bad = [f for f in tree(out) if f[:6] == 'image.' or f[-2:] == '.h']
    bad = [f for f in bad if not os.path.exists(there + '/' + f) or open(there + '/' + f, 'rb').read() != open(out + '/' + f, 'rb').read()]
    bad += [m for m in (data, data + 'Data') if read(src[m]) != read('%s/%s.lean' % (out, m.split('.')[-1]))]
    if bad: fail('compile', there, *bad)
    else: print('compile: %s again; listing of %d lines' % (os.path.relpath(there, root), read(out + '/listing.s').count('\n')), flush=True)
pool([(t, *w) for w in order['compile'] for t in ('x64', 'a64')], lambda w: compiled(*w))
if ALONE: print('FAILED compile' if failed else 'PASSED, the compiler alone'); sys.exit(bool(failed))

# ---- printed programs: the term is read from the objects by the kernel, and only the printers run as compiled code
def printer(module): return native(module, read(HERE + '/tools/Print.lean').replace('MoulinProg.Keep', module).replace('Keep.main', module.split('.')[-1] + '.main'))
made = {module: printer(module) for module in {w[0] for w in order['print']}}
def printed(module, prefix, program, more, tops, there):
    out, there = W('printed', there + '.%d' % time.time_ns()), root + '/' + there
    code, log = call([made[module], prefix, program, 'Threshold.Lang.Proc.link', out + '/files', more, '-'] + tops.split(','), out)
    mine = tree(out + '/files')
    bad = [f for f in set(mine) | set(tree(there)) if f not in mine or not os.path.exists(there + '/' + f) or read(there + '/' + f) != read(out + '/files/' + f)]
    if code or bad or not mine: fail('print', there, *bad, log[-600:])
    else: print('print: %d files in %s equal the printed program' % (len(mine), os.path.relpath(there, root)), flush=True)

# ---- binaries: the scripts share one folder, so they run in turn, beside the prints
def images():
    for orders, *script in order['images']:
        code, log = call([sys.executable, '-I', '-B', root + '/' + script[0] if script else HERE + '/tools/image.py', root + '/' + orders, work, root], W('image'))
        if code or not log.endswith('\nimages: equal\n'): fail('images', orders, log[-1500:])
        else: print('images: %d binaries equal those under the theorems of %s' % (len(re.findall(r'(?m)^image ', log)), orders), flush=True)
pool([(images,)] + [(printed, *w) for w in order['print']], lambda w: w[0](*w[1:]))

# ---- runs
def play(script):
    out = W('run.%d' % time.time_ns())
    code, log = call([sys.executable, '-I', '-B', root + '/' + script, out], out, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', NUMBA_CACHE_DIR=out)
    write(out + '/log.txt', log)
    if code or not log.endswith('signed\n'): fail('run', script, log[-800:])
    else: print('run:', log.strip().split('\n')[-1], flush=True)
if '--run' in args: pool(flat(order, 'play'), play)
print('FAILED ' + ' '.join(sorted(set(failed))) if failed else 'PASSED', flush=True)
sys.exit(bool(failed))
