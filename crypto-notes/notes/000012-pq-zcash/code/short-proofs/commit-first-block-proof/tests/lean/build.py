#!/usr/bin/env python3
# build.py OUT : compiles Agreement.lean and the Lean modules that it imports (none needs Mathlib) into the program OUT/agreement.
# Modules are found as lean/build.py finds them, through builds.txt. Needs lean and leanc.
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(here + '/../../../../../lean')
out = os.path.abspath(sys.argv[1])
units = {l.split()[0]: [l.split()[0]] + l.split()[2:] for l in open(root + '/builds.txt') if l.strip()}
all_roots = {f'{root}/{d}' for v in units.values() for d in v}
source = {'Agreement': (here, 'Agreement.lean')}
for base in (f'{root}/{d}' for d in units['short-proofs/commit-first-block-proof'] + ['shared/standards', '../../000014-standards/lean']):
    for d, subdirs, files in os.walk(base):
        subdirs[:] = [s for s in subdirs if f'{d}/{s}' not in all_roots]
        for f in files:
            if f.endswith('.lean'):
                rel = os.path.relpath(f'{d}/{f}', base)
                source.setdefault(rel[:-5].replace('/', '.'), (base, rel))

level, imports = {}, {}
def visit(m):
    if m not in level:
        text = open('/'.join(source[m])).read()
        imports[m] = [i for i in re.findall(r'^import ([\w.]+)', text, re.M) if i in source]
        level[m] = 1 + max(map(visit, imports[m]), default=0)
    return level[m]
visit('Agreement')

def compile_module(m):
    base, rel = source[m]
    stem = f'{out}/{rel[:-5]}'
    os.makedirs(os.path.dirname(stem), exist_ok=True)
    inputs = [f'{base}/{rel}'] + [os.path.join(out, i.replace('.', '/') + '.o') for i in imports[m]]
    if os.path.exists(stem + '.o') and os.path.getmtime(stem + '.o') > max(map(os.path.getmtime, inputs)):
        return
    env = dict(os.environ, LEAN_PATH=out)
    run = lambda *c: subprocess.run(c, cwd=root, env=env, check=True, stdout=open(stem + '.log', 'a'))
    run('lean', '--tstack=400000', '-R', base, '-o', stem + '.olean', '-c', stem + '.c', f'{base}/{rel}')
    run('leanc', '-c', '-O2', '-DNDEBUG', '-o', stem + '.o', stem + '.c')

with ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as pool:
    for n in sorted(set(level.values())):
        list(pool.map(compile_module, [m for m in level if level[m] == n]))
subprocess.run(['leanc', '-o', out + '/agreement'] + [f'{out}/{source[m][1][:-5]}.o' for m in level], cwd=root, check=True)
