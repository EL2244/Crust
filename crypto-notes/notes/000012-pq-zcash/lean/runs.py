#!/usr/bin/env python3
"""runs.py [-j JOBS] [--write] [NAME ..]: runs the programs of runs.txt (default: all) and compares what they print with runs/NAME.out.

A line of runs.txt is a name and the arguments of build.py. With --write the outputs are recorded instead."""
import os, shlex, sys, time, subprocess as sp
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.dirname(os.path.abspath(__file__))); a = sys.argv[1:]; jobs = 8
if a[:1] == ['-j']: jobs = int(a[1]); a = a[2:]
write = a[:1] == ['--write']; a = a[write:]
runs = [l.split(' ', 1) for l in open('runs.txt').read().splitlines() if not a or l.split()[0] in a]
if lost := [n for n in a if n not in dict(runs)]: sys.exit('not in runs.txt: ' + ' '.join(lost))
if sp.run([sys.executable, 'build.py', '-j', str(jobs), *sorted({c.split()[1] for _, c in runs})], stdout=sp.DEVNULL).returncode: sys.exit('the programs do not compile')
sp.run('lake -q query batteries/Batteries:static', shell=True, check=True, stdout=sp.DEVNULL)
def one(r):
    name, cmd = r; t = time.time(); f = f'runs/{name}.out'
    p = sp.run(f'{shlex.quote(sys.executable)} build.py -j 2 {cmd}', shell=True, stdin=sp.DEVNULL, stdout=sp.PIPE, text=True)
    if write and not p.returncode: open(f, 'w').write(p.stdout)
    ok = not p.returncode and p.stdout == open(f).read()
    print(name, 'ok' if ok else 'DIFFERS', f'{time.time() - t:.0f} s', flush=True)
    return ok
with ThreadPoolExecutor(jobs) as ex: sys.exit(not all(list(ex.map(one, runs))))
