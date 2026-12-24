#!/usr/bin/env python3
"""families_seeded.py [MODULE..], in the Lake directory: the commands that check that a family is whole refuse a missing member, members that say nothing, and another number."""
import concurrent.futures, glob, os, re, subprocess, sys
faults = {'Text/Mulx384AllCases': None, 'Text/C384AllCases': None, 'Clang/Mulx384AllCases': None, 'Steady/LeftMulx384': None, 'Whole/Mulx384All': [(' 2\n', ' 1\n'), (' 2\n', ' 8\n')], 'Whole/Neon521All': [(' 9\n', ' 8\n')], 'Whole/Joined': None, 'Listed/DetectedIfma384': None}
seen = {re.search(r'(?m)^all_\w+', open(f'NistP/Small/{m}.lean').read())[0] for m in faults}
for f in sorted(glob.glob('NistP/Small/**/*.lean', recursive=True), key=lambda f: ('Mulx384' not in f, f)):      # one caller of each other command
    if re.search('All|Listed/', f) and (c := re.search(r'(?m)^all_\w+', open(f).read())) and c[0] not in seen: seen.add(c[0]); faults[f[12:-5]] = None
def cases(m):
    t = open(f'NistP/Small/{m}.lean').read()
    last = re.findall(r'(?m)^import (\S+)\n', t)[-1]; member = open(last.replace('.', '/') + '.lean').read(); less = t.replace(f'import {last}\n', ''.join(re.findall(r'(?m)^import .*\n', member)))
    space = re.search(r'(?m)^namespace (\S+)', member)[1]; void = ''.join(f'theorem _root_.{space}.{x} : True := trivial\n' for x in re.findall(r'(?m)^theorem (\S+)', member))
    yield m, 0, 'unchanged', t
    yield m, 1, f'without {last}', less
    yield m, 2, f'True for the theorems of {last}', re.sub(r'(?m)^all_', lambda x: void + x[0], less)
    for k, (a, b) in enumerate(faults[m] or []): yield m, 3 + k, f'number{b.rstrip()}', t.replace(a, b)
def run(case):
    m, k, what, text = case; f = f'.lake/family-{m.replace("/", "-")}-{k}.lean'; open(f, 'w').write(text)
    r = subprocess.run(['timeout', '1800', 'lake', 'lean', f], capture_output=True, text=True)
    at = text[:re.search(r'(?m)^all_', text).start()].count('\n') + 1; e = re.findall(r':(\d+):\d+: error', r.stdout)
    ok = r.returncode == 1 and e == [str(at)] if k else r.returncode == 0      # the one error is the command's
    print(m, what + ':', ('refused' if k else 'passes') if ok else 'ACCEPTED' if r.returncode == 0 else f'NO VERDICT {r.returncode} {r.stdout[:200]}', flush=True)
    return not ok
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('J', 4))) as p: sys.exit(any(list(p.map(run, [c for m in sys.argv[1:] or faults for c in cases(m)]))))
