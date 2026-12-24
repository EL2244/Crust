"""mutants.py [FILE ..]: switches off the verifier's tests and the equations of slots, one at a time, and prints the first test that then fails.
A line of mutants.txt gives a file in src/, the programs to try, a piece of source and its replacement, in which @ is true when that line is chosen. J sets the number of jobs."""
import os, resource, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); os.makedirs('build/mutants/src', exist_ok=True); os.makedirs('build/mutants/tests', exist_ok=True)
resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
lines = [l.rstrip('\n').split('\t') for l in open('tests/mutants.txt') if l.strip() and l[0] != '#']
text = {d + f: open(d + f).read() for d in ('src/', 'tests/') for f in os.listdir(d) if f.endswith(('.h', '.cpp'))}
for n, (f, _, old, new) in enumerate(lines, 1):
    assert text['src/' + f].count(old) == 1, (f, old)
    text['src/' + f] = text['src/' + f].replace(old, new.replace('@', '(MU == %d)' % n))
for f, s in text.items(): open('build/mutants/' + f, 'w').write(s)
open('build/mutants/mu.h', 'w').write('#include <stdlib.h>\nstatic const int MU = atoi(getenv("MU"));\n')
chosen = [(n, l) for n, l in enumerate(lines, 1) if l[0] in sys.argv[1:] or len(sys.argv) < 2]
def build(p):      # NAME is tests/NAME_test.cpp, and NAME- the same in the variant without sizes
    subprocess.run([os.environ.get('CXX', 'g++'), *'-std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -I../../shared/tower-kernels -include build/mutants/mu.h'.split(),
                    'build/mutants/tests/%s_test.cpp' % p.rstrip('-'), '-o', 'build/mutants/' + p] + ['-DUNSIZED'] * (p[-1] == '-'), check=True)
    assert not fails(p, 0), p
def fails(p, n):
    r = subprocess.run(['timeout', '900', 'build/mutants/' + p], env=dict(os.environ, MU=str(n), STOP='1'), capture_output=True, text=True, errors='replace')
    return r.returncode and p + ': ' + next((l[7:] for l in r.stdout.split('\n') if l.startswith('FAILED ')), 'fails' if 0 < r.returncode < 124 else 'crashes')
with ThreadPoolExecutor(int(os.environ.get('J', 4))) as pool:
    list(pool.map(build, sorted({p for _, l in chosen for p in l[1].split()})))
    by = list(pool.map(lambda x: next(filter(None, (fails(p, x[0]) for p in x[1][1].split())), 'missed'), chosen))
for (n, l), p in zip(chosen, by): print(p, l[0], l[3].replace(l[2], '') if l[3].startswith(l[2]) else l[2], sep='\t')
print('noticed', sum(p != 'missed' for p in by), 'of', len(by))
