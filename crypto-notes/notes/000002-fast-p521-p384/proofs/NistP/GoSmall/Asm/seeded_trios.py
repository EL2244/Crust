#!/usr/bin/env python3
"""seeded_trios.py N [words]: (words: of the units of words384) changes one instruction of products, sum, move, double, steps or their subroutines in neon.S at a time, finds functions and certificates anew, and lists the changes that pass."""
import glob, os, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
swap = {'adds': 'subs', 'adcs': 'sbcs', 'sbcs': 'adcs', 'umulh': 'smulh', 'adc': 'sbc', 'add': 'sub', 'sub': 'add', 'smulh': 'umulh', 'madd': 'msub', 'smlal': 'smlsl', 'smlal2': 'smlal', 'smull': 'umull', 'ssra': 'usra', 'usra': 'ssra', 'and': 'orr', 'mla': 'mls',
        'sqrdmlah': 'sqrdmulh', 'sqrdmulh': 'mul', 'cbnz': 'cbz', 'b.ne': 'b.eq', 'rshrn2': 'shrn2', 'shrn2': 'rshrn2', 'trn1': 'trn2', 'asr': 'lsr', 'sshr': 'ushr'}


def changes(l, r):
    m = l.split()[0]
    yield ''
    if m in swap: yield l.replace(m, swap[m], 1)
    for pat, f in (r'0x[0-9a-f]+', lambda x: hex(int(x, 16) ^ 1 << r.randrange(max(int(x, 16).bit_length(), 4)))), (r'(?<=#)\d+', lambda x: str(int(x) + r.choice((1, 8, 16)))), (r'(?<=\b[vzxq])\d+', lambda x: str(int(x) ^ 1)):
        ms = list(re.finditer(pat, l))
        if ms:
            k = r.choice(ms)
            yield l[:k.start()] + f(k[0]) + l[k.end():]


def passes(job):
    i, new = job
    with tempfile.TemporaryDirectory() as d:
        open(d + '/x.S', 'w').write('\n'.join(lines[:i] + [new] + lines[i + 1:]))
        run = lambda *a: subprocess.run(a, capture_output=True, text=True, timeout=900).stdout
        if words:
            out = run('sixx', d + '/x.S', d + '/sixes.fn'); shutil.copy(here + '/sixes.py', d); run(sys.executable, d + '/sixes.py')
            mid = lambda f: re.findall(r'(?ms)^fn 6 mid.*?^end', open(f + '/sixes.fn').read()) if os.path.exists(f + '/sixes.stages') else 0      # proved by hand
            if mid(d) != mid(here): return False
            return 'false' not in out and out.count('[true') == 6 and run(sys.executable, here + '/../../../tools-machine/stage.py', 'check', d + '/sixes.stages', '-o', d + '/o').count(': PROVED') == 6
        out = run('triox', d + '/x.S', d + '/trios.fn')
        if out.count(' true') != 60: return False
        out = run('triorx', d + '/x.S', d + '/runs.fn')
        if 'false' in out or out.count('[true') != 4: return False
        os.mkdir(d + '/T')
        for s in glob.glob(here + '/Trios/*.stages') + glob.glob(here + '/Turns/*.stages'):
            shutil.copy(s, d + '/T')
            if run(sys.executable, here + '/../../../tools-machine/stage.py', 'check', d + '/T/' + os.path.basename(s), '-o', d + '/o').count(': PROVED') != open(s).read().count('\nstage '): return False
        return True


os.environ.pop('LEAN_STACK_SIZE_KB', None)      # the searches start many threads
words = sys.argv[2:] == ['words']
r, lines, fn, every = random.Random(1), open(here + '/neon.S').read().split('\n'), '', []
for i, l in enumerate(lines):
    if re.fullmatch(r'Lgo_[a-z0-9]+(_local)?:', l): fn = l
    if l.startswith('  ') and re.match(r'Lgo_(\w+words|(reduce|mul|muladd|rows|sqr|add|sub)_local)' if words else r'Lgo_(three|four|double|steps|products|sum|move)\d', fn) and 'udf' not in l: every += [(i, c) for c in changes(l, r) if c != l]
jobs = r.sample(every, int(sys.argv[1]))
assert passes((1, lines[1]))
with ThreadPoolExecutor(int(os.environ.get('J', 8))) as pool: res = list(pool.map(passes, jobs))
for j, ok in zip(jobs, res):
    if ok: print('passes: %d %s -> %s' % (j[0] + 1, lines[j[0]].strip(), j[1].strip() or '(dropped)'))
print(len(jobs), 'changes,', res.count(False), 'refused')
