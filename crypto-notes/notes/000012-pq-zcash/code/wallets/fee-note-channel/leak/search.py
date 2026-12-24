# Runs the term model over profiles, mutants of the code and dropped leak items, and sums the counts.
import collections, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
D = os.path.dirname(os.path.abspath(__file__))
J = [('-', '-', l, p, 200) for l in '420' for p in 'chain loss hold srv liar keys job seed all'.split()]
J += [('keys', '-', '3', p, 120) for p in 'srv liar all seed'.split()]
J += [(m, '-', '4', p, 45) for m in 'pubcl pltk seal0 ctkey kdcls nocls skipcel vmin best dedupe nozero statnk statnk,statr statr sweep at0all tryown oldall'.split() for p in ('srv,hold', 'job,keys')]
J += [('-', o, '4', p, 45) for o in 'cls arr place x watch cap ev'.split() for p in ('hold,keys', 'job,all')]
run = lambda j: subprocess.run([sys.executable, D + '/term_model.py', str(j[4]), '24', j[0], j[2], j[1], j[3]], capture_output=True, text=True, check=True).stdout
T = collections.OrderedDict()
with ThreadPoolExecutor(int(os.environ.get('JOBS', 1))) as ex:
    for j, o in zip(J, ex.map(run, J)):
        for l in o.splitlines():
            v = [int(x) for x in re.findall(r' (\d+)', l)[:10]]
            T[j[:3]] = [a + b for a, b in zip(T.get(j[:3], [0] * 10), v)]
print('mutant dropped lambda: plays short pairs MISS DIFF over values BAD orders BAD')
for k, v in T.items(): print(*k, ':', *v)
