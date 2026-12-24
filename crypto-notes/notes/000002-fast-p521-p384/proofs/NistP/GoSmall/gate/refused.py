#!/usr/bin/env python3
"""refused.py PACKAGE [PATTERN] (in the Lean package, after check.sh report): the faulty changes in mutants.txt have to be refused as it says, and the package itself has to pass."""
import collections, concurrent.futures, os, re, shutil, subprocess, sys, tempfile
from mutate import builds, change, rows
here = os.path.dirname(os.path.realpath(__file__))
rows = [r for r in rows(here + '/mutants.txt') if re.search((sys.argv + [''])[2], r[0] + ' ' + r[1])]
subprocess.run(['go', 'build', '-o', '.lake/lint', here + '/lint.go'], check=True)
expected = {l.split('  # ')[0].strip() for l in open(here + '/lint.txt')}
expected = {l for l in expected if not l.startswith('dead ')}

def refuses(pkg, stage, what):
    if stage == 'lint':
        found = set(subprocess.run(['.lake/lint', pkg, '.lake/read.txt'], capture_output=True, text=True, check=True).stdout.splitlines())
        return sorted(l for l in found ^ expected if l.startswith(what))
    r = subprocess.run([sys.executable, here + '/../Trace/' + os.environ.get('TRY', 'try.py'), pkg, *what.split()], capture_output=True, text=True)
    if stage == 'dead':
        count = lambda out: collections.Counter(b.split('#')[0] for b in out.split()[1:]) if out else sys.exit('no run')
        return [] if pkg == sys.argv[1] else list(count(r.stdout) - count(subprocess.run([*r.args[:2], sys.argv[1], what], capture_output=True, text=True).stdout))
    return [l for l in r.stderr.splitlines() if l.startswith('refused')] or ['failed: ' + r.stderr[-300:]] * bool(r.returncode)

def one(row):
    with tempfile.TemporaryDirectory() as t:
        shutil.copytree(sys.argv[1], t + '/p', ignore=shutil.ignore_patterns('*_test.go', 'testdata'))
        try: change(t + '/p', row[2])
        except (ValueError, IndexError) as e: return [(row[0], row[1], [f'failed: {e}'])]
        if said := builds(t + '/p', 'amd64') + builds(t + '/p', 'arm64'): return [(row[0], row[1], ['failed: ' + ' '.join(said.split())])]
        return [(row[0], s, refuses(t + '/p', *s.split(None, 1))) for s in map(str.strip, row[1].split(';'))]

tried = sorted({s.split()[1] for _, r, _ in rows for s in r.split(';') if s.split()[0] == 'trace'})
refuses(sys.argv[1], 'trace', 'P384Words:Parse')      # Lake builds what is missing, once
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', max(1, os.cpu_count() // 3)))) as pool:
    control = [pool.submit(refuses, sys.argv[1], *x) for x in [('lint', '')] + [('trace', x) for x in tried]]
    done = sum(pool.map(one, rows), [])
for name, stage, why in done: print(name, stage, why[0][:200] if why else 'PASSES', sep=': ')
bad = [n for n, _, why in done if not why or why[0].startswith('failed')] + sum((c.result() for c in control), [])
print('%d changes; not refused: %s' % (len(rows), bad))
sys.exit(bool(bad))
