#!/usr/bin/env python3
"""build.py UNIT MAIN.lean OUT [-j JOBS] [--clmul]: compiles MAIN.lean, with all that it imports, to the native program OUT.

UNIT is a line of lean/builds.txt; imports are looked up beside MAIN, in this folder, and then as lean/build.py does.
The modules must not import Mathlib. Objects are kept in build/ here, under a hash of the source and its imports.
With OUT given as -, it compiles the imports and prints what Lean prints on MAIN.lean.
--clmul links the processor's carry-less product in place of the compiled HoleProducts.mulK."""
import os, re, sys, hashlib, shutil, subprocess as sp
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
a = sys.argv[1:]; jobs = os.cpu_count()
if '-j' in a: i = a.index('-j'); jobs = int(a[i + 1]); del a[i:i + 2]
clmul = '--clmul' in a; a = [x for x in a if x != '--clmul']
unit, main, out = a[0], os.path.abspath(a[1]), a[2] != '-' and os.path.abspath(a[2])
here = os.path.dirname(os.path.abspath(__file__)); lean = os.path.normpath(here + '/../../../lean'); os.chdir(lean)
units = {l.split()[0]: l.split()[2:] for l in open('builds.txt')}
roots = set(units) | {x for b in units.values() for x in b}
mods = {}
def mount(r):
    for d, ds, fs in os.walk(r):
        ds[:] = [z for z in ds if d + '/' + z not in roots]
        for f in fs:
            if f.endswith('.lean'): mods.setdefault((d + '/' + f)[len(r) + 1:-5].replace('/', '.'), os.path.realpath(d + '/' + f))
for r in [os.path.dirname(main), here, unit] + units[unit] + ['shared/standards', '../../000014-standards/lean']: mount(r)
top = os.path.basename(main)[:-5]; key = {}; deps = {}
def visit(m):
    if m not in key:
        s = open(mods[m], encoding='utf8').read()
        deps[m] = [i for i in re.findall(r'^import ([\w.]+)', s, re.M) if i.split('.')[0] not in ('Init', 'Std', 'Lean')]
        key[m] = hashlib.sha1((m + s + ''.join(map(visit, deps[m]))).encode()).hexdigest()
    return key[m]
visit(top)
obj = here + '/build'; view = f'{obj}/view-{key[top]}'; os.makedirs(obj, exist_ok=True); shutil.copy('lean-toolchain', obj)
for m in key:
    p = f'{view}/{m.replace(".", "/")}'; os.makedirs(os.path.dirname(p), exist_ok=True)
    shutil.copy(mods[m], p + '.lean')
    if not os.path.lexists(p + '.olean'): os.symlink(f'{obj}/{key[m]}.olean', p + '.olean')
def sh(c): return sp.run(c, shell=True, executable='/bin/bash', cwd=view, env=dict(os.environ, LEAN_PATH=view), capture_output=True, text=True)
LEAN = 'ulimit -s 1000000 2> /dev/null; lean --tstack=400000 -DmaxHeartbeats=800000 -Dlinter.all=false -R .'
def one(m):
    o = f'{obj}/{key[m]}'
    if not os.path.exists(o + '.olean'):
        r = sh(f'{LEAN} -o {o}.tmp -c {o}.c {m.replace(".", "/")}.lean')
        if r.returncode: sys.stderr.write(r.stdout + r.stderr); raise SystemExit('failed: ' + mods[m])
        os.rename(o + '.tmp', o + '.olean')
def cc(m):
    swap = clmul and m.endswith('.Clm'); o = f'{obj}/{key[m]}' + '-clmul' * swap + '.o'
    if not os.path.exists(o):
        src = f'{obj}/{key[m]}.c'
        if swap:      # the definition of mulK is renamed, so that its callers bind to the one in native.c
            s = re.sub(r'(\w*HoleProducts_mulK)(\([^;{]*\{)', r'\1_unused\2', open(src).read()); src = o + '.c'; open(src, 'w').write(s)
        r = sh(f'leanc -c -O3 -DNDEBUG -w {src} -o {o}.tmp && mv {o}.tmp {o}')
        if r.returncode: raise SystemExit(r.stderr)
    return o
todo, done, run, objs = set(key) - ({top} if not out else set()), set(), {}, []
with ThreadPoolExecutor(jobs) as ex:
    while todo or run:
        for m in [m for m in todo if done.issuperset(deps[m])]: todo.remove(m); run[ex.submit(one, m)] = m
        for f in wait(run, return_when=FIRST_COMPLETED)[0]: f.result(); m = run.pop(f); done.add(m); objs += [ex.submit(cc, m)] if out else []
    objs = [f.result() for f in objs]
if not out: r = sh(f'{LEAN} {top}.lean'); print(r.stdout, end=''); raise SystemExit(r.returncode)
r = sh(f'leanc -O3 -mpclmul -msse4.1 {"-DCLMUL" * clmul} {here}/native.c {" ".join(objs)} -o {out}')
if r.returncode: raise SystemExit(r.stderr)
