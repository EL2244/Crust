# Bytes and one-core times of the proofs listed in sizes.sh, and the cost of merging them.
#   python3 times.py [prove] [merge] [NAME ...]     after sh sizes.sh has built bench
# Each figure is the median of RUNS runs of bench (default 5, and 3 for merging); a run of bench averages 10 proofs.
# PIN is a prefix for each run, such as "taskset -c 2". Merging is of 128 proofs, or of 16 for the two slowest shapes.
import os, re, subprocess, sys
from statistics import median
text = open('sizes.sh').read()
rows = [l.split(' ', 3) for l in text.split('<<T\n')[1].splitlines() if l != 'T']
inner = re.search(r'INNER=(\S+)', text)[1]
bench = os.environ.get('CARGO_TARGET_DIR', 'target') + '/release/bench'
def run(ml, checks, shape, extra=()):
    env = dict(os.environ, ML=ml, INNER=inner, RAYON_NUM_THREADS='1'); env.pop('ONE', None)
    if checks == '1': env['ONE'] = '1'
    for _ in range(8):
        p = subprocess.run(os.environ.get('PIN', '').split() + [bench, 'S', '2', '2', shape, *extra], env=env, capture_output=True, text=True)
        if 'NOISY' not in p.stderr: break   # a pinning tool may report a disturbed run, which is repeated
    return p.returncode, p.stdout + p.stderr
def med(outs, pat, fmt): return fmt % median(float(re.search(pat, o)[1]) for o in outs)
what = [a for a in sys.argv[1:] if a in ('prove', 'merge')] or ['prove', 'merge']
names = [a for a in sys.argv[1:] if a not in what]
for ml, checks, shape, name in rows:
    if 'prove' not in what or names and name not in names: continue
    o = [run(ml, checks, shape)[1] for _ in range(int(os.environ.get('RUNS', 5)))]
    if ml.endswith(',3'):
        print(f"{name}: inner {med(o, r'inner \d+ ms, (\d+) B', '%d')} B, prove {med(o, r'inner (\d+) ms', '%d')} ms; outer {med(o, r'outer \d+ ms, (\d+) B', '%d')} B, prove {med(o, r'outer (\d+) ms', '%d')} ms,",
              f"verify {med(o, r'verify ([\d.]+)', '%.1f')} ms, of which decide {med(o, r'decide ([\d.]+)', '%.1f')}; pair node {med(o, r'pair node (\d+)', '%d')} calls", flush=True)
    else: print(f"{name}: {med(o, r'ms, (\d+) B', '%d')} B, prove {med(o, r'prove (\d+) ms', '%d')} ms, verify {med(o, r'verify ([\d.]+) ms', '%.1f')} ms", flush=True)
for ml, checks, shape, name in rows:
    if 'merge' not in what or names and name not in names or 'second' in name or 'detached' in name: continue
    n = '16' if 'shorter' in name or 'wrapped, stock' in name else '128'
    o = run(ml, checks, shape, ['wide', n])[1]
    if 'out of blocks' in o: print(f'merge, {name}: the verifier does not fit the merge circuit', flush=True); continue
    o = [o] + [run(ml, checks, shape, ['wide', n])[1] for _ in range(int(os.environ.get('RUNS', 3)) - 1)]
    print(f"merge {n}, {name}: {med(o, r'([\d.]+) per tx', '%.0f')} ms each, merged proof {med(o, r'height \d+, (\d+) B', '%d')} B, final stamp {med(o, r'stamp (\d+) B', '%d')} B", flush=True)
