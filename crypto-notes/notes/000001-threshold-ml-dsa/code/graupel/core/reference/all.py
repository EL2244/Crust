"""Prints pass, fail or not run for each line of the five vector files, then runs the controls.
   python3 all.py              the lines and the controls (planted changes; each must make a line fail)
   python3 all.py --lines      the lines alone, or those of one file with its path as the next argument
   python3 all.py --readings   other readings of the text at the places where it leaves a choice
Values are formed by vec_core, vec_run and vec_fhe, which open no vector file. A control or a reading is a text change
in a copy of this folder. At most JOBS (6) processes run at once."""
import os, sys, json, shutil, subprocess, tempfile, traceback
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); JOBS = min(6, int(os.environ.get('JOBS', 6)))
FILES = {'core/parts.txt': ('vec_core', 'lines'), 'core/run.txt': ('vec_run', 'lines'), 'core/table.txt': ('vec_core', 'whole_table'), 'fhe/parts.txt': ('vec_fhe', 'parts'), 'fhe/readouts.txt': ('vec_fhe', 'readouts')}
CP, CR, CT, FP, FR = FILES
from changes import CONTROLS, READINGS

def emit(f):
    import importlib
    mod, fn = FILES[f]; fn = getattr(importlib.import_module(mod), fn); g = {}
    try: g = fn(g) if f == CR else fn()
    except Exception: g['(stopped)'] = traceback.format_exc().strip().splitlines()[-1]
    print(json.dumps(g))
def compute(f, change=None):
    d = HERE
    if change:
        held = tempfile.TemporaryDirectory(prefix='graupel-reference-'); d = held.name
        for n in os.listdir(HERE):
            if n.endswith('.py'): shutil.copy(os.path.join(HERE, n), d)
        for src, old, new in change:
            s = open(os.path.join(d, src)).read(); assert s.count(old) == 1, (src, old, s.count(old))
            open(os.path.join(d, src), 'w').write(s.replace(old, new))
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    r = subprocess.run([sys.executable, 'all.py', '--emit', f], cwd=d, env=env, capture_output=True, text=True, timeout=1500)
    if change: held.cleanup()
    return json.loads(r.stdout) if r.returncode == 0 else {'(stopped)': r.stderr.strip().splitlines()[-1]}
def wanted(f):
    out = []
    for n, l in enumerate(open(os.path.join(HERE, '..', '..', *f.replace('/', '/vectors/').split('/'))), 1):
        if not l.startswith('#'): out.append((n, *l.rstrip('\n').rsplit(' = ', 1)))
    return out
def judge(f, g): return [(n, k, 'not run' if k not in g else 'pass' if g[k] == w else 'fail') for n, k, w in wanted(f)]
def span(ns):
    out = []
    for n in ns:
        if out and out[-1][1] == n - 1: out[-1][1] = n
        else: out.append([n, n])
    return ', '.join(str(a) if a == b else '%d-%d' % (a, b) for a, b in out)

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == '--emit': return emit(sys.argv[2])
    changes = READINGS if mode == '--readings' else [] if mode == '--lines' else CONTROLS
    files = [f for f in FILES if mode != '--lines' or not sys.argv[2:] or sys.argv[2].endswith(f.replace('/', '/vectors/'))]
    with ThreadPoolExecutor(JOBS) as ex:
        base = {f: ex.submit(compute, f) for f in (CT, CR, FP, CP, FR) if f in files}
        jobs = [(nm, [(f, ex.submit(compute, f, ch)) for f in fs]) for nm, fs, ch in changes]
        passed = {}; bad = int(not files)
        for f in files:
            g = base[f].result(); res = judge(f, g); passed[f] = {n for n, k, v in res if v == 'pass'}
            if mode != '--readings':
                for n, k, v in res: print('%-7s %s:%d %s' % (v, f, n, k))
            if '(stopped)' in g: print('stopped', f, g['(stopped)'])
            for k in set(g) - {k for n, k, v in res} - {'(stopped)'}: print('formed, but no such line:', f, k)
            c = {x: sum(v == x for n, k, v in res) for x in ('pass', 'fail', 'not run')}; print('COUNT', f, c)
            bad += c['fail'] + len(set(g) - {k for n, k, v in res}) + sum(v == 'not run' and (f, k) != (FP, 'certificate steps') for n, k, v in res)
        hit = {f: set() for f in FILES}
        for nm, js in jobs:
            out = []
            for f, j in js:
                g = j.result(); res = judge(f, g)
                fl = [n for n, k, v in res if n in passed[f] and v == 'fail']; gone = [n for n, k, v in res if n in passed[f] and v == 'not run']
                hit[f] |= set(fl)
                if fl or gone: out.append('%s lines %s fail' % (f, span(fl) or 'none') + (', %s not formed' % span(gone) if gone else '') + (' (stopped: %s)' % g['(stopped)'] if '(stopped)' in g else ''))
            if mode == '--readings': print('READING', nm, '->', '; '.join(out) or 'all lines pass as well')
            else:
                caught = any(' none fail' not in x for x in out)
                print('CONTROL', 'caught' if caught else 'MISSED', nm, '->', '; '.join(out)); bad += not caught
        if mode == '':
            for f in FILES: print('passing lines that no control made fail:', f, span(sorted(passed[f] - hit[f])) or 'none')
    sys.exit(1 if bad else 0)
if __name__ == '__main__': main()
