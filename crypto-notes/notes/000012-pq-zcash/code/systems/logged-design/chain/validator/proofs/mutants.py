"""mutants.py CHAIN.. : switches off the tests of the code in this folder, one at a time, and counts those that test_proofs or the chain files notice.
FILES as for validate. The first chain is the one that test_proofs reads."""
import glob, os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); tests = []
def closing(s, i):
    d = 1
    while d: d += (s[i] == '(') - (s[i] == ')'); i += 1
    return i
def mutate(name):
    s = open(name).read(); out = ''; i = 0
    for m in re.finditer(r'(?<!define )\b(REFUSE_UNLESS|STOP_UNLESS|ADMITS)\(|\bif \(', s):
        if m.start() < i: continue
        e = closing(s, m.end()); holds = m.group(1)
        if not holds and not s.startswith(' NO(', e): continue
        parts = []
        for c in s[m.end():e - 1].split(' && ' if holds else ' || '):
            tests.append((os.path.basename(name), c)); parts.append(('((%s) || MU == %d)' if holds else '((%s) && MU != %d)') % (c, len(tests)))
        out += s[i:m.end()] + (' && ' if holds else ' || ').join(parts) + ')'; i = e
    return out + s[i:]
os.makedirs('mu/proofs', exist_ok=True)
for f in glob.glob(glob.escape(here) + '/../*.h') + glob.glob(glob.escape(here) + '/../*.cpp'): shutil.copy(f, 'mu')
for f in sorted(glob.glob(glob.escape(here) + '/*.h')): open('mu/proofs/' + os.path.basename(f), 'w').write(mutate(f))
open('mu/mu.h', 'w').write('#include <stdlib.h>\nstatic const int MU = atoi(getenv("MU"));\n')
for p in 'validate', 'test_proofs': assert not os.system('g++ -O2 -D_GLIBCXX_ASSERTIONS -march=x86-64-v3 -mpclmul -w -fno-strict-aliasing -std=c++17 -include mu/mu.h mu/%s.cpp -o mu/%s' % (p, p))
def fails(n, program, f):
    o = subprocess.run(['timeout', '300', program, f], env=dict(os.environ, MU=str(n), QUIET='1'), capture_output=True)
    return o.returncode != 0
def noticed(n): return fails(n, 'mu/test_proofs', sys.argv[1]) or any(fails(n, 'mu/validate', f) for f in sys.argv[1:])
assert not noticed(0)
r = list(ThreadPoolExecutor(int(os.environ.get('J', 2))).map(noticed, range(1, len(tests) + 1))); print('noticed', sum(r), 'of', len(tests))
for x, t in zip(r, tests):
    if not x: print('missed', *t)
