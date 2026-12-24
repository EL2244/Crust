#!/usr/bin/env python3
"""relink.py [sha3|kem|dsa].. links kemvectors and dsavectors again with the C code under MUTANT_ROOT, which tools/lean writes
for changed definitions, and runs them on these vectors up to the first that fails. The vectors go in batches of 8, 16, 32 and
so on, one of each kind first. Exit code 137 is no verdict: a batch has not ended in 15 minutes, the program was not linked or was stopped by a signal, or this script failed."""
import collections, glob, os, re, subprocess, sys, tempfile
sys.excepthook = lambda *e: (sys.__excepthook__(*e), os._exit(137))
root = os.environ['MUTANT_ROOT']
os.environ['LEAN_NUM_THREADS'] = '8'


def tool(*command):
    if subprocess.run(command).returncode:
        sys.exit(137)


def batches(kinds):
    seen, lines = collections.Counter(), ([], [])
    for path in sorted(p for k in kinds for p in glob.glob(f'../vectors/*_{k}.txt')):
        for line in open(path):
            kind = (path, *(f for f in line.split() if len(f) < 16))
            seen[kind] += 1
            lines['sign' in line[:9]].append((seen[kind], line))
    other, signing = ([''.join(x[1] for x in sorted(l)[8 * 2 ** i - 8:16 * 2 ** i - 8]) for i in range(8)] for l in lines)
    assert 0 < max(map(len, lines)) < 2040
    return filter(None, other[:1] + [b for pair in zip(other[1:] + [''], signing) for b in pair])  # signing may not end


with tempfile.TemporaryDirectory() as d:
    def compiled(built, module):
        c, o = f'{root}/{module}.c', f'{d}/{module.replace("/", ".")}.o'
        if not os.path.exists(c):
            return built
        if not os.path.exists(o):
            tool('leanc', '-c', '-O2', '-DNDEBUG', '-o', o, c)
        return o

    for program, kinds in ('kemvectors', ['sha3', 'kem']), ('dsavectors', ['dsa']):
        kinds = [k for k in kinds if k in (sys.argv[1:] or kinds)]
        built = re.findall(r'"([^"]*/ir/([^"]*)\.c\.o\.export)"', open(f'.lake/build/bin/{program}.rsp').read())
        objects = [compiled(*b) for b in built]
        if not kinds or os.environ['MUTANT_MODULES'] and not any(o.startswith(d) for o in objects):
            continue
        tool('leanc', '-o', f'{d}/{program}', *objects)
        for batch in batches(kinds):
            open(f'{d}/batch', 'w').write(batch)
            if code := subprocess.run(['timeout', '-s', 'KILL', '900', f'{d}/{program}', f'{d}/batch']).returncode:
                sys.exit(1 if code == 1 else 137)
