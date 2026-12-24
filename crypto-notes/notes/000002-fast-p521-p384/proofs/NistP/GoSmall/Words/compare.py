#!/usr/bin/env python3
"""compare.py PACKAGE go|lean: `go` runs each job's function, compiled, on random arguments and writes calls.txt; `lean` runs the same calls in the
reading for the same architecture (wordx run) and compares values, written objects and panics.  Results also take the place of operands where the job allows it."""
import glob, os, shutil, subprocess, sys, tempfile
os.chdir(os.path.dirname(os.path.realpath(__file__)))
arch = subprocess.check_output(['go', 'env', 'GOARCH'], text=True).strip() if sys.argv[2] == 'go' else open('calls.txt').readline().strip()
src, jobs = sys.argv[1], sorted(glob.glob('[!v]*.jobs')) + [f'v{arch}.jobs']
lines = {j: [l.split() for l in open(j) if l.strip() and l[0] != '#'] for j in jobs}
for l in [l for j in jobs for l in lines[j] if 'over' in l]:
    j = next(j for j in jobs if l in lines[j])
    lines[j] += [l[:k] + ['=0'] + l[k + 1:] for k in range(len(l)) if l[k] == 'i']
names = [l.split()[0] for l in open('planes.wanted')]
lines['planes.wanted'] = [[n, n, 'i', 'i'] for n in names]
jobs.append('planes.wanted')
if sys.argv[2] == 'go':
    def value(k):
        f, _, g = k.partition('@')
        if f.startswith('pairs.'):      # the words of pairs that are read
            return f'func(w *[12785]uint64, t *[{2 * int(f.split("_")[-1]) * (8 if "384" in g else 10)}]uint64) {{ (&pairs{{w: *(*space)(unsafe.Pointer(w)), pairing: &{g}}}).{f[6:]}(t) }}'
        return f'{g}.{f.split(".")[1]}' if g else f'(*{f.replace(".", ").")}' if '.' in f else f
    rows = ''.join('\t{"%s", "%s", %s, "%s"},\n' % (j, l[1], value(l[1]), ' '.join(x for x in l[2:] if x not in ('over', 'fault'))) for j in jobs for l in lines[j])
    with tempfile.TemporaryDirectory() as t:
        shutil.copytree(src, t, dirs_exist_ok=True, ignore=shutil.ignore_patterns('*_test.go', '.git', 'testdata'))
        for f in glob.glob('*.go'): open(f'{t}/{f}', 'w').write(open(f).read().replace('package fastp\n', 'package fastp\n' + 'import "math/bits"\n' * (f == 'parts.go' and 'math/bits' not in open(f).read()), 1))
        open(t + '/z_test.go', 'w').write(open('compare.go.txt').read().replace('\t// jobs\n', rows))
        r = subprocess.run(['go', 'test', '-vet=off', '-count=1', '-v', '-run', 'TestCalls', '.'], cwd=t, capture_output=True, text=True)
        if r.returncode: sys.exit((r.stdout + r.stderr)[-3000:])
        open('calls.txt', 'w').write(subprocess.check_output(['go', 'env', 'GOARCH'], text=True) + ''.join(l + '\n' for l in r.stdout.split('\n') if '|' in l))
else:
    (arch,), *calls = [l.rstrip('\n').split('|') for l in open('calls.txt')]
    bad = 0
    for j in jobs:
        c = [x for x in calls if x[0] == j]
        r = subprocess.run(['bash', '-c', 'ulimit -s 1000000; exec wordx "$@"', 'wordx', 'run', arch + '.json', j], input=''.join(x[1] + '\n' for x in c), capture_output=True, text=True)
        out = r.stdout.split('\n')[:-1]
        d = [x[1][:60] for x, o in zip(c, out) if x[2] != o]
        print(j, len(c), 'calls,', len(out), 'run,', sum(o == 'stuck' for o in out), 'panics,', len(d), 'differ', d[:3]); bad |= bool(d) or len(c) != len(out) or not c
    sys.exit(bad)
