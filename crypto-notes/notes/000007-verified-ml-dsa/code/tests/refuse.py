#!/usr/bin/env python3
"""refuse.py: in the note's folder, after the Lean build. The mutants of the listings that mutants-survivors.txt leaves to the validator (class elsewhere)
are assembled, and the modules that validate the binary are compiled on their bytes. Each has to be refused, and the unchanged bytes accepted.
A mutant of another length does not fit the table of parts. With RECORD set, the verdicts are stored in results/mutants-validator.txt."""
import collections, glob, os, re, subprocess as sp, sys, tempfile, tomllib
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, '../../tools/mutate'); sys.path.insert(0, '../../tools/check'); import mutate, record
sets = {k: v for k, v in tomllib.load(open('mutants.toml', 'rb')).items() if k[1:3] == '64'}
edits = {m.name: m.edits for c in sets.values() for m in mutate.mutants(c)}
survived = [l[9:-1] for k in sets for l in open(f'results/mutants-{k}.txt') if l.startswith('survived\t')]
todo = [c['mutate'][0] for c in sets.values()] + sorted(n for n, c in mutate.classed(survived)[0].items() if c == 'elsewhere')
FLAGS = '-DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DElab.async=false --tstack=262144'.split()
def judge(name):
    file = name.split(' ')[0]; _, s, a, _ = file.split('/'); text, B, built = open(file).read(), 'OnBinary/Bin/Bin' + a.upper(), os.path.realpath(f'lean/build/{s}')
    for _, start, end, new in edits.get(name, []): text = text[:start] + new + text[end:]
    with tempfile.TemporaryDirectory() as W:
        tool = {'a64': 'aarch64', 'x64': 'x86_64'}[a] + '-linux-gnu-'; open(W + '/b.s', 'w').write(text)
        sp.run([tool + 'as', W + '/b.s', '-o', W + '/b.o'], check=True); sp.run([tool + 'objcopy', '-O', 'binary', '-j', '.text', W + '/b.o', W + '/b'], check=True)
        code, source, at = open(W + '/b', 'rb').read(), open(f'lean/{s}/{B}.lean').read(), 0
        for n, p in re.findall(r'\((\d+), (p\d+)\)', source):
            v = int.from_bytes(code[at:at + int(n)], 'little'); at += int(n); source = re.sub(rf'(def {p} : Nat := )0x\w+', lambda x: x[1] + hex(v), source)
        if at != len(code): return 'length'
        os.makedirs(W + '/OnBinary/Bin'); open(f'{W}/{B}.lean', 'w').write(source)
        for f in glob.glob(built + '/OnBinary/*.*'): os.symlink(f, W + f[len(built):])
        for m in '', 'Data', 'A1', 'A2', 'A3', 'B', 'C', 'Ok':
            root = os.path.realpath(W if not m else f'lean/{s}' if m[0] in 'DA' else 'lean/common')
            r = sp.run(['lean', *FLAGS, '-R', root, '-o', f'{W}/{B}{m}.olean', f'{root}/{B}{m}.lean'], cwd='lean', env=dict(os.environ, LEAN_PATH=f'{W}:{built}'), capture_output=True, text=True)
            if r.returncode: return 'refused' if re.search(r'application type mismatch|proved that', r.stdout) else 'error'
        return 'accepted'
def under(s, m, seen):
    """The folders of this note and the files of others under the module m."""
    for d in f'lean/shared lean/common lean/{s} ../000010-single-framework/lean ../000014-standards/lean ../000015-processor-model/lean'.split():
        f = f'{d}/{m.replace(".", "/")}.lean'
        if f not in seen and os.path.exists(f):
            seen[f] = f if d[0] == '.' or '.' not in m else d + '/' + m.split('.')[0]
            for i in re.findall(r'(?m)^(?:public |meta )*import (?:all )?([\w.]+)', open(f).read()): under(s, i, seen)
    return seen.values()
files = sorted({f for s in ('44', '65', '87') for a in ('X64', 'A64') for f in under(s, f'OnBinary.Bin.Bin{a}Ok', {})})
files += ['code/tests/refuse.py', 'mutants.toml', 'mutants-survivors.txt', *todo[:len(sets)], *(f'results/mutants-{k}.txt' for k in sets)]
before, room = record.digest(files), os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE') // (7 << 29)      # 3.5 GB a job
with ThreadPoolExecutor(max(1, min(room, int(os.environ.get('JOBS', os.cpu_count()))))) as pool: found = dict(zip(todo, pool.map(judge, todo)))
wrong = [f'{v}\t{n}' for n, v in found.items() if v not in (('refused', 'length') if n in edits else ('accepted',))]
if os.environ.get('RECORD'): record.write('results/mutants-validator.txt', 'mutants', 'FAIL' if wrong else 'PASS', files, ''.join(f'{v}\t{n}\n' for n, v in found.items()), before)
print(*wrong, f'COUNT {dict(collections.Counter(found.values()))}', sep='\n'); sys.exit(bool(wrong))
