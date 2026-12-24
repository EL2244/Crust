#!/usr/bin/env python3
"""build.py [-j JOBS] [FOLDER | FILE.lean ..]    compiles folders named in builds.txt (default: all), or single files with their imports
build.py [-j JOBS] --run | --exe FILE.lean [ARG ..]     runs the main of a file in the interpreter, or as native code kept in _build/bin/FOLDER
build.py --standards     prints the files of note 000014 that are imported, as paths from the note's folder

A line of builds.txt is  FOLDER [| BASE..].  Import names start at the FOLDER or a BASE; the first one that has a module wins.
The last bases of every line are shared/standards and the Lean folder of note 000014.
A single file can stand in the place of FOLDER, and is then left out of its folder's line.
Objects are kept in _build/obj under a hash of the source, its imports and the pins, so folders share their common modules.
The modules in heavy.txt need 10 to 20 GB of memory, so few of them run at a time.
A build of folders also writes _build/claims.txt, which is claims.txt with the search path and the modules of every folder, for tools/lean/check.py."""
import os, re, sys, time, heapq, fcntl, hashlib, functools, subprocess as sp
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(100000)
B = os.path.abspath('_build'); OBJ = B + '/obj'
SHARED = ['shared/standards', '../../000014-standards/lean']
UNITS = {n: [n] + r[1:] + [x for x in SHARED if x != n] for n, *r in map(str.split, open('builds.txt'))}
LIB = ('Mathlib', 'Init', 'Std', 'Lean', 'Batteries', 'Aesop', 'Qq', 'Plausible')
STATIC = [x + ':static' for x in 'mathlib/Mathlib plausible/Plausible LeanSearchClient/LeanSearchClient importGraph/ImportGraph proofwidgets/ProofWidgets aesop/Aesop Qq/Qq batteries/Batteries'.split()]
HEAVY = set(open('heavy.txt').read().split())
PINS = open('lean-toolchain').read() + open('lake-manifest.json').read()
read = functools.cache(lambda p: open(p, encoding='utf8').read())
out = lambda unit: f"{B}/{unit.replace('/', '.')}/out"

@functools.cache
def modules(root):
    "Module name (with slashes) -> file, for one folder without the folders inside it that are units of their own."
    M = {os.path.basename(root)[:-5]: root} if root.endswith('.lean') else {}
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(z for z in ds if d + '/' + z not in UNITS and z not in ('build', 'target'))
        M.update({(d + '/' + f)[len(root) + 1:-5]: d + '/' + f for f in sorted(fs) if f.endswith('.lean') and d + '/' + f not in UNITS})
    return M

def strays():
    "The Lean files of the note that belong to no line of builds.txt."
    known = {os.path.abspath(p) for u in UNITS for p in modules(u).values()}; lost = []
    for d, ds, fs in os.walk('..'):
        ds[:] = [z for z in ds if z not in ('_build', '.lake', 'build', 'target')]
        lost += [os.path.relpath(p) for f in fs if f.endswith('.lean') and (p := os.path.abspath(d + '/' + f)) not in known]
    return sorted(lost)

def plan(targets):
    "Returns {key: (unit, root, module, keys of its imports, places for its object)} and {target: keys of its own modules}."
    G = {}; tops = {}
    for t in targets:
        unit = t if t in UNITS else max((u for u in UNITS if t.startswith(u + '/')), key=len)
        root = {}; K = {}
        for x in UNITS[unit]:
            for m in modules(x): root.setdefault(m, x)
        def key(m, by=None):
            if m not in root: raise LookupError(f'{unit}: no module {m}, imported by {by}')
            if m not in K:
                s = read(modules(root[m])[m])
                d = [key(i.replace('.', '/'), m) for i in re.findall(r'^import ([\w.]+)', s, re.M) if i.split('.')[0] not in LIB]
                k = K[m] = hashlib.sha1((PINS + m + s + ''.join(d)).encode()).hexdigest()
                G.setdefault(k, (unit, modules(root[m])[m][:-len(m) - 6], m, d, set()))[4].add(f'{out(unit)}/{m}.olean')
            return K[m]
        tops[t] = []
        for m in modules(unit) if t in UNITS else [t[len(unit) + 1:-5]]:
            try: tops[t].append(key(m))
            except LookupError as e: print(e); tops[t].append(None)
    return G, tops

@functools.cache
def lake():
    "Lean's own folder and the search path of the libraries."
    return sp.run("lake env sh -c 'lean --print-prefix; printenv LEAN_PATH'", shell=True, capture_output=True, text=True, check=True).stdout.split()

tool = lambda name: f'{lake()[0]}/bin/{name}'
LEAN = lambda: tool('lean') + ' -j4 -M 24000 --tstack=400000 -DmaxHeartbeats=800000 -Dlinter.all=false'
log = lambda k: ''.join(open(f).read() for x in ('olean', 'o') if os.path.exists(f := f'{OBJ}/{k}.{x}.log'))

def step(G, k, ext, cmd):
    "Makes obj/KEY.ext by a command, once; its output, seconds and peak memory go beside it."
    o = f'{OBJ}/{k}.{ext}'
    with open(o + '.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not os.path.exists(o):
            t = time.time(); env = dict(os.environ, LEAN_PATH=out(G[k][0]) + ':' + lake()[1])
            p = sp.Popen(f'ulimit -s 1000000; ({cmd.format(o + ".tmp")}) > {o}.log 2>&1', shell=True, executable='/bin/bash', env=env)
            _, status, use = os.wait4(p.pid, 0); p.returncode = status
            open(o + '.time', 'w').write(f'{time.time() - t:.1f} {use.ru_utime + use.ru_stime:.1f} {use.ru_maxrss >> 10}\n')
            if status == 0: os.rename(o + '.tmp', o)
    return os.path.exists(o)

def compile(G, k):
    _, root, m, _, places = G[k]; o = f'{OBJ}/{k}.olean'
    if not step(G, k, 'olean', f'{LEAN()} -R {root} -o {{}} {root}/{m}.lean'): return False
    for p in places:
        if not (os.path.exists(p) and os.path.samefile(o, p)):
            os.makedirs(os.path.dirname(p), exist_ok=True); t = f'{p}.{os.getpid()}'; os.link(o, t); os.replace(t, p)
    return True

def prune(G):
    "Removes objects of other versions from the units of G, since leanchecker also replays the modules under a module's name."
    want = {p: f'{OBJ}/{k}.olean' for k in G for p in G[k][4]}
    for u in {g[0] for g in G.values()}:
        for d, _, fs in os.walk(out(u)):
            for p in (f'{d}/{f}' for f in fs):
                if not (os.path.exists(want.get(p, '')) and os.path.samefile(p, want[p])): os.remove(p)

def native(G, k):
    _, root, m, _, _ = G[k]
    return step(G, k, 'o', f'{LEAN()} -R {root} -c {{0}}.c {root}/{m}.lean && {tool("leanc")} -c -O2 -DNDEBUG -o {{0}} {{0}}.c && rm {{0}}.c')

def execute(G, k, how, args):
    "Runs the main of module k, once G is compiled."
    unit, root, m, _, _ = G[k]; cmd = [tool('lean'), '--tstack=400000', '--run', f'{root}/{m}.lean']
    if how == '--exe':
        uses = lambda lib: any(re.search(f'^import ({lib})', read(f'{G[x][1]}/{G[x][2]}.lean'), re.M) for x in G)
        libs = STATIC if uses('Mathlib|Aesop|Qq|Plausible') else STATIC[-1:] if uses('Batteries') else []
        with open(os.path.realpath('.lake') + '/static.lock', 'w') as lock:   # two builds of these libraries at once damage each other
            fcntl.flock(lock, fcntl.LOCK_EX)
            libs = sp.run(['lake', '-q', 'query', *libs], stdout=sp.PIPE, text=True, check=True).stdout.split() if libs else []
        cmd = [f'{B}/bin/{unit}/{m}']; os.makedirs(os.path.dirname(cmd[0]), exist_ok=True); t = f'{cmd[0]}.{os.getpid()}'
        sp.run(['leanc', '-rdynamic', '-o', t, *(f'{OBJ}/{x}.o' for x in G), *libs], check=True); os.replace(t, cmd[0])
    return sp.run(['bash', '-c', 'ulimit -s 1000000; exec "$@"', '-', *cmd, *args], env=dict(os.environ, LEAN_PATH=out(unit) + ':' + lake()[1])).returncode

def claims():
    "Writes _build/claims.txt, and stops if claims.txt lacks a name that lean-index.md gives."
    short = {'.'.join(p[i:]) for l in read('claims.txt').split('\n') if l.startswith(('claim ', 'witness ')) for n in l.split()[2:] for p in [n.split('.')] for i in range(len(p))}
    if lost := [n for n in re.findall('`([^`]+)`', read('../lean-index.md').split('\n## The files')[0]) if n not in short]: sys.exit('not in claims.txt: ' + ' '.join(lost))
    head, *parts = re.split(r'^part (\S+)\n', read('claims.txt'), flags=re.M); said = dict(zip(parts[::2], parts[1::2]))
    if len(said) < len(parts) / 2 or said.keys() - UNITS.keys(): sys.exit('claims.txt: a part that is named twice, or is in no line of builds.txt')
    head += 'heavy ' + ' '.join(sorted(HEAVY)).replace('/', '.') + '\n'
    for u, roots in UNITS.items():
        roots = roots[1:] + [os.path.dirname(u)] if u.endswith('.lean') else roots
        head += f"part {u} {os.path.relpath(out(u))} {' '.join(roots)}\nmodules {' '.join(f[:-5] for f in modules(u).values())}\n{said.get(u, '')}"
    t = f'{B}/claims.{os.getpid()}'; open(t, 'w', encoding='utf8').write(head); os.replace(t, B + '/claims.txt')

def run(G, jobs, after=()):
    "Compiles G, longest chains first, and applies each function in after to each compiled key. Returns the failures."
    os.makedirs(OBJ, exist_ok=True); lake()
    users = {k: [] for k in G}; need = {k: len(set(G[k][3])) for k in G}; failed = []; live = {}
    for k in G:
        for d in set(G[k][3]): users[d].append(k)
    height = functools.cache(lambda k: len(read(f'{G[k][1]}/{G[k][2]}.lean')) + 4000 + max(map(height, users[k]), default=0))
    ready = [(-height(k), 0, k) for k in G if not need[k]]; heapq.heapify(ready); steps = [compile, *after]
    held = []; heavy = lambda k: G[k][2] in HEAVY
    with ThreadPoolExecutor(jobs) as ex:
        while ready or live:
            while ready and len(live) < jobs:
                _, i, k = x = heapq.heappop(ready)
                if heavy(k) and sum(heavy(y) for _, y in live.values()) > jobs // 6: held.append(x)
                else: live[ex.submit(steps[i], G, k)] = i, k
            for f in wait(live, return_when=FIRST_COMPLETED)[0]:
                i, k = live.pop(f)
                while held and heavy(k): heapq.heappush(ready, held.pop())
                if not f.result(): failed.append((steps[i].__name__, k)); print(f'failed to {steps[i].__name__} {G[k][1]}/{G[k][2]}.lean\n{log(k)[:6000]}', flush=True)
                elif i == 0:
                    for j in range(1, len(steps)): heapq.heappush(ready, (0, j, k))
                    for u in users[k]:
                        need[u] -= 1
                        if not need[u]: heapq.heappush(ready, (-height(u), 0, u))
    return failed

if __name__ == '__main__':
    a = sys.argv[1:]; jobs = 8; how = ''
    if a == ['--standards']: sys.exit(print(*sorted({f'{r[3:]}/{m}.lean' for _, r, m, *_ in plan(list(UNITS))[0].values() if r == SHARED[1]}), sep='\n'))
    if a[:1] == ['-j']: jobs = int(a[1]); a = a[2:]
    if a[:1] in (['--run'], ['--exe']): how = a.pop(0)
    G, tops = plan(a[:1] if how in ('--run', '--exe') else [t.rstrip('/') for t in a] or list(UNITS))
    if not a and strays(): sys.exit('in no line of builds.txt: ' + ' '.join(strays()))
    folders = not how and tops.keys() <= UNITS.keys()
    if folders: prune(G)
    failed = run(G, jobs, [native] * (how == '--exe')) or any(None in ks for ks in tops.values())
    if how in ('--run', '--exe'): sys.exit(1 if failed else execute(G, tops[a[0]][0], how, a[1:]))
    for t, ks in tops.items():
        if t.endswith('.lean') and os.path.exists(f'{OBJ}/{ks[0]}.olean'): print(open(f'{OBJ}/{ks[0]}.olean.log').read(), end='')
        print(t, 'compiled', sum(os.path.exists(f'{OBJ}/{k}.olean') for k in ks), 'of', len(ks), flush=True)
    if folders: claims()
    sys.exit(bool(failed))
