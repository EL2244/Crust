#!/usr/bin/env python3
"""again.py: the compiled evaluations (native_decide, bv_decide) once more, in ways that trust less.  Run it under lake env, on a complete build.
  interpret [I N]  by Lean's interpreter, without the shared libraries of the package (Interpret.lean)
  evaluate [I N]   from the terms that the kernel has checked, by a program that has nothing of Lean's compiler (../tools-eval; needs rustc)
  controls [M..]   true and false equations, and evaluations of some modules with one literal changed, through both
  verdict          is every evaluation of the build in a record of each of the two (but for some long ones, which it names, in one)?
I N: the I-th of N parts of the modules.  Records (.lake/record/again.*) have a line for each evaluation that came out true, with the hash
of its module and of all below it (stages.py) and the hash of the program; they can be copied between machines."""
import collections, concurrent.futures, glob, hashlib, os, re, shutil, subprocess, sys, threading

os.chdir(os.path.join(os.path.dirname(os.path.realpath(__file__)), '..'))
D, R = '.lake/again/', '.lake/record/'
SOURCES = dict(interpret=['tools-machine/Interpret.lean', 'tools-machine/symbols.c'], evaluate=sorted(glob.glob('tools-eval/*.rs')))
version = {t: hashlib.sha256(b''.join(open(f, 'rb').read() for f in fs + ['tools-machine/again.py', 'tools-machine/stages.py'])).hexdigest()[:12] for t, fs in SOURCES.items()}
run = lambda *a, **k: subprocess.run(a, capture_output=True, text=True, **k)
from fresh import NOTES, home
LIB = '.lake/build/lib/lean/'
env = dict(os.environ, LEAN_STACK_SIZE_KB='16000000', LEAN_NUM_THREADS='1', LEAN_PATH=LIB + ':' + os.environ.get('LEAN_PATH', ''))
compiled = lambda: {f: (s.st_mtime_ns, s.st_size, s.st_ino) for d in (LIB + 'NistP', LIB + 'Fastp', *(home(r) + LIB + r for r in NOTES)) for f in glob.glob(d + '/**/*.olean', recursive=True) for s in [os.stat(f)]}


def program(t):
    p = D + t + '.' + version[t]
    if not os.path.exists(p):
        os.makedirs(D, exist_ok=True)
        for c in ([['lean', '-c', p + '.c', '--root=tools-machine', SOURCES[t][0]], ['leanc', '-O2', '-rdynamic', '-Wl,--wrap=dlsym', '-o', p + '.new', p + '.c', SOURCES[t][1]]] if t == 'interpret'
                  else [['rustc', '-O', '-C', 'debug-assertions', '--edition', '2021', '-o', p + '.new', 'tools-eval/main.rs']]): subprocess.run(c, check=True)
        os.rename(p + '.new', p)
    return p


def build():
    """The hash of each module, and its evaluations."""
    subprocess.run([sys.executable, 'tools-machine/stages.py', 'record', 'now'], check=True)
    key = {l.split()[3]: l.split()[0] for l in open(R + 'now')}
    every = {f[:-5].replace('/', '.') for d in ('NistP', 'Fastp') for f in glob.glob(d + '/**/*.lean', recursive=True) if '/test/' not in f}
    if not every == {m for m in key if not home(m)} == {f[len(LIB):-6].replace('/', '.') for f in compiled() if f.startswith(LIB)} or glob.glob(LIB + 'NistP/**/*.olean.*[re]', recursive=True):
        sys.exit('sources and compiled modules are not the same, or a module is in several parts')
    out = run(program('interpret'), '--list', *sorted(key), env=env).stdout
    if not re.fullmatch(r'((LIST|IMPORT) \S+ \S+\n)+END\n', out) or len(set(re.findall('^LIST .*', out, re.M))) != out.count('LIST '): sys.exit('a list of another form')
    for m, i in re.findall(r'^IMPORT (\S+) ((?:NistP|Isa|Standards|Forms|Theorems)\S*)', out, re.M):      # the hashes follow the imports as stages.py reads them
        if not re.search(r'^(public )?import\s+%s\s' % re.escape(i), re.sub(r'/-.*?-/', '', open(home(m) + m.replace('.', '/') + '.lean').read(), flags=re.S), re.M): sys.exit('an unusual import in ' + m)
    axioms = collections.defaultdict(list)
    for m, a in re.findall(r'^LIST (\S+) (\S+)', out, re.M): axioms[m].append(a)
    return key, axioms


LONG = r'NistP\.Inversion\.Exact384\.'      # searches of billions of states: left to evaluate alone, unless ALL is set
asked = lambda t, m: t == 'evaluate' or 'ALL' in os.environ or not re.match(LONG, m)
records = lambda: [l.split() for f in glob.glob(R + 'again.*') for l in open(f)]      # hash, program, module, axiom, milliseconds
done = lambda t: {(k, a) for k, v, m, a, _ in records() if v == t + '.' + version[t]}


def one(t, m, i, n, e=env, count=None):
    """Verdicts by axiom, what else the program has told, and a complaint."""
    r = run(program(t), m, str(i), str(n), env=e)
    lines = re.findall(r'^AXIOM (\S+) (\d+) (.*)', r.stdout, re.M); found = {a: (v, ms) for a, ms, v in lines}
    if len(found) != len(lines) or not re.fullmatch(r'(MODULE .*\n(AXIOM .*\n)*((USED|CODE) .*\n)*(END\n)?)?', r.stdout): return {}, set(), 'output of another form'
    notes = set(re.findall(r'^(?:USED|CODE) .*', r.stdout, re.M) + re.findall(r'^NATIVE .*', r.stderr, re.M))
    bad = [x for x in notes if re.match(r'CODE (?!\S*/(lib(c|m|dl|rt|pthread|gcc_s|stdc\+\+|c\+\+|c\+\+abi|unwind|gmp|uv)|ld-linux[\w-]*)\.so[.\d]*$|\[v|%s$)|NATIVE (?!l_|initialize_(Init|Std|Lean)(_|$))|NATIVE .*(NistP|nistp|Isa|isa_|Mathlib)' % re.escape(os.path.realpath(program(t))), x)]      # code of a package
    if count is not None and not re.match(r'MODULE %s %d ' % (re.escape(m), count), r.stdout): return {}, notes, 'another number of evaluations: ' + r.stderr[-300:]
    if bad: return {}, notes, 'machine code of a package: ' + bad[0]
    whole = r.returncode == 0 and r.stdout.endswith('END\n')
    return found if whole or r.returncode in (-9, -15) else {}, notes, '' if whole else 'ended with %d: %s' % (r.returncode, re.sub(r'NATIVE .*\n', '', r.stderr)[-300:])


def again(t, i=1, n=1):
    files, (key, axioms), have, lock, failed = compiled(), build(), done(t), threading.Lock(), []
    cost = {a: int(ms) * (1 if v.startswith(t) else 5) for _, v, _, a, ms in sorted(records(), key=lambda r: r[1].startswith(t))}      # from earlier runs: long modules go first, in parts
    todo = []
    for m in [m for m in sorted(axioms) if asked(t, m)][i - 1::n]:
        total = sum(cost.get(a, 100000) for a in axioms[m]); k = min(len(axioms[m]), 1 + total // 1800000) if all(a in cost for a in axioms[m]) else 1
        todo += [(total / k, m, j + 1, k) for j in range(k) if any((key[m], a) not in have for a in axioms[m][j::k])]
    out, seen = open(R + 'again.%s.%d.%d' % (t, i, n), 'a'), open(R + 'used.%s.%d.%d' % (t, i, n), 'a+')
    seen.seek(0); told = set(seen.read().splitlines())

    def check(job):
        _, m, j, k = job
        found, notes, complaint = one(t, m, j, k, env, len(axioms[m]))
        if not set(found) <= set(axioms[m][j - 1::k]) or compiled() != files: found, complaint = {}, 'other evaluations, or the build has changed'
        with lock:
            for a in axioms[m][j - 1::k]:
                v, ms = found.get(a, (complaint or 'not found', 0))
                if v == 'true': out.write('%s %s.%s %s %s %s\n' % (key[m], t, version[t], m, a, ms))
                else: failed.append(a); print('%s %s: %s' % (m, a, v), flush=True)
            seen.write(''.join(x + '\n' for x in notes - told)); told.update(notes); out.flush(); seen.flush()
    program(t)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', len(os.sched_getaffinity(0))))) as pool: list(pool.map(check, sorted(todo, reverse=True)))
    print('part %d of %d: %d runs, %d evaluations not true' % (i, n, len(todo), len(failed)))
    return bool(failed)


def verdict():
    key, axioms = build(); left = 0
    for t in SOURCES:
        if any(k == key.get(m) and v == t + '.' + version[t] and re.match(LONG, m) for k, v, m, _, _ in records()): os.environ['ALL'] = '1'
        have = done(t); want = [(m, a) for m in axioms if asked(t, m) for a in axioms[m]]; miss = [a for m, a in want if (key[m], a) not in have]; left += len(miss)
        ms = {a: int(x) for k, v, m, a, x in records() if v == t + '.' + version[t] and key.get(m) == k}
        print('%s: %d left of %d evaluations, %d not asked for, %.1f hours' % (t, len(miss), len(want), sum(map(len, axioms.values())) - len(want), sum(ms.values()) / 3.6e6), *miss[:20],
              *['not asked: ' + m for m in sorted(axioms) if not asked(t, m)], sep='\n')
    if not os.path.exists(R + 'audit') or set(open(R + 'audit')) != set(open(R + 'now')): left += 1; print('not the build of the record audit')
    return left > 0


CHANGED = '''Edge.Time.Leaks Models.P521Avx2.VtModel Models.P521Avx2.VtRuns Models.Vartime.P384Witnesses Models.Vartime.P521Ifma256Net Models.Vartime.P521Ifma512HalfNet
Models.Vartime.P521Ifma512Net Models.Vartime.P521Witnesses'''.split()


def controls(*mods, n=24):
    def both(d, m):
        e = dict(env, LEAN_PATH=d + ':' + env['LEAN_PATH'])
        (a, _, x), (b, _, y) = (one(t, m, 1, 1, e) for t in SOURCES)
        return {k: (x or a.get(k, '?')[0], y or b.get(k, '?')[0]) for k in sorted(set(a) | set(b))}

    def changed(m):
        d = D + 'changed.' + m; shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
        made = run('lean', '--run', 'tools-eval/Mutate.lean', 'NistP.' + m, str(n), '1', d + '/Mutants.olean', env=env).stdout.count('MUTANT ')
        r = both(d, 'Mutants'); c = collections.Counter(r.values())
        print('%s: %d changed, %d false in both, %d true in both' % (m, made, c['false', 'false'], c['true', 'true']), *['%s %s' % x for x in r.items() if x[1][0] != x[1][1]], flush=True)
        return c['false', 'false'] if made == len(r) == c['false', 'false'] + c['true', 'true'] > 0 else None
    for t in SOURCES: program(t)
    mods = mods or CHANGED
    os.makedirs(D + 'test', exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        rest = pool.map(changed, mods)
        subprocess.run(['lean', '--root=tools-eval', '-o', D + 'test/Test.olean', 'tools-eval/Test.lean'], check=True)
        r = both(D + 'test', 'Test'); wrong = [k for k, v in r.items() if v != (str('.yes.' in k).lower(),) * 2]
        print("equations checked by the kernel and their false twins: %d, %d wrong" % (len(r), len(wrong)), *wrong)
        loaded = one('interpret', 'Test', 1, 99, dict(env, LEAN_PATH=D + 'test:' + env['LEAN_PATH'], LD_PRELOAD=os.path.realpath(glob.glob('.lake/build/lib/*Inversion__Divstep.so')[0])))[2]
        print('with a library of the package loaded:', loaded or 'accepted')
        subprocess.run(['lean', '--root=tools-eval', '-o', D + 'test/Trees.olean', 'tools-eval/Trees.lean'], check=True, env=env)
        trees = both(D + 'test', 'Trees'); print('small cases of the long searches:', *trees.values())
        rest = list(rest) + [None] * (set(trees.values()) != {('true', 'true'), ('false', 'false')})
        return None in rest or not sum(rest) or len(r) != 2 * open('tools-eval/Test.lean').read().count('\nagree ') or bool(wrong) or not loaded.startswith('machine code')


op, *args = sys.argv[1:] or ['']
if op in SOURCES: sys.exit(again(op, *map(int, args)))
elif op == 'controls': sys.exit(controls(*args))
elif op == 'verdict': sys.exit(verdict())
else: sys.exit(__doc__)
