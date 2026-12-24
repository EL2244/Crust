#!/usr/bin/env python3
"""The contribution of each technique. The library is built with one technique removed at a time, and complete operations are timed alternately.

  ideas.py write          writes a copy of code/ for each variant into trees/ (any machine; some minutes)
  ideas.py time CORE      prints rows of ideas.tsv: ratio of the time without a technique to the time with it, warm, median and range of RUNS runs;
                          a further argument is a pattern for the labels of the techniques
  ideas.py rounds CORE    prints rows of keccak.tsv: cycles of the Keccak routines
  ideas.py wide CORE      prints rows of wide.tsv: ratio of 512-bit to 256-bit time, on a core that selects the target avx512y
  ideas.py shares CORE    prints rows of shares.tsv: where the time of an operation goes, and the bytes of code that it runs

CORE names the machine in the rows. RUN may name a wrapper, such as taskset -c 3.
"""
import bisect
import collections
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CODE, TREES, RUN = HERE + '/../../code', HERE + '/trees', os.environ.get('RUN', '')
ARM = platform.machine() in ('aarch64', 'arm64')


def run(command, where=HERE):
    r = subprocess.run(command, shell=True, cwd=where, capture_output=True, text=True)
    return sys.exit(f'{command}\n{r.stdout}{r.stderr}') if r.returncode else r.stdout


def change(path, *pairs):
    def edit(tree):
        text = open(f'{tree}/{path}').read()
        for old, new in pairs:
            assert old in text, old
            text = text.replace(old, new)
        open(f'{tree}/{path}', 'w').write(text)
    return edit


def low_first(tree):
    text = open(tree + '/c/mldsa.inc').read()
    a, b, c = (text.index(m) for m in ('  for (size_t j = 0; j < L; j++) {\n    verdict = RING_N(z_)',
                                       '  for (size_t i = 0; i < K; i++) {\n    verdict = RING_N(r0_)', '  RING_N(hint_c)'))
    open(tree + '/c/mldsa.inc', 'w').write(text[:a] + text[b:c] + text[a:b] + text[c:])


late_stop = change('c/mldsa.inc', ('    if (verdict)\n      return 0;', '    failed |= verdict;'),
                   ('  RING_N(aim)', '  size_t failed = 0;\n  RING_N(aim)'),
                   ('  RING_N(hint_c)', '  if (failed)\n    return 0;\n  RING_N(hint_c)'))
chains_apart = change('gen/plan_dsa.py', (  # a serial hash starts only when all sampler streams have ended
    'return state.done.issuperset(self.chains[state.begun].after[0])',
    'c = self.chains[state.begun]\n        return state.done.issuperset(c.after[0]) and (plan.streamed == 0 or '
    'plan.streamed == 1 and c.name == "PK" or c.name == "KEYED" and not any(state.slots))'),
    ('if any(now):', 'if any(now) and not (chain_in(now) and any(now[1:])):'))
one_entry = change('gen/dsa_x86.py', (  # windows with one entry to a byte, added up directly
    '        for part in range(4):\n            both =',
    '        for part in range(6):\n            c.vmovdqa(Mem(out, 128 * part), ring[part % 4])\n'
    '        for part in range(0):\n            both ='),
    ('count, terms):', 'count, terms, onto=None):'), ('n, total = c.t.bytes, []', 'n, total = c.t.bytes, onto or []'),
    ('self.group = 128 //', 'self.group = 256 //'),
    ("self.count, self.group)\n", "self.count, self.group, self.whole)\n        self.whole = g\n        return\n"),
    ('        c, low, high = self.c, [], []\n', '        return self.whole\n'))
no_vbmi = change('c/target_avx512.c', ('#define KEM_WHOLE\n#include "kem_x86.h"\n', ''), ('SAMPLE avx512', 'SAMPLE avx512w'), ('ETA avx512', 'ETA avx2'),
                 ('RING avx512', 'RING avx512w'), ('DSA_DECLARE(avx512)', 'DSA_DECLARE(avx512w) DSA_DECLARE(avx2)'))
LISTED = 'LISTED=1 python3 gen/main.py $(ls asm/*/ | sed -n "s/[.]S//p" | grep -v "keccak_\\(neon\\|sha3\\|v2\\|apple\\)")'

# name: edit, command, flags for the compiler. A variant that changes instructions loses its searched orders, so it is compared
# with the library without them (listed).
TREE = {
    'all': (None, '', ''),
    'same': (None, '', ''),
    'listed': (None, LISTED, ''),
    'unwoven': (None, 'WITHOUT=weaving python3 gen/plan.py', '-DDSA_NO_CARRY'),
    'apart': (chains_apart, 'WITHOUT=riding python3 gen/plan.py && python3 gen/plan_dsa.py', '-DDSA_NO_CARRY -DDSA_AHEAD=-L'),
    'late': (late_stop, '', ''),
    'low': (low_first, '', ''),
    'lines': (None, 'WITHOUT=lines ' + LISTED, ''),
    'amd': (None, 'WITHOUT=amd ' + LISTED, ''),
    'less': (None, 'WITHOUT=less ' + LISTED, ''),
    'entry': (one_entry, LISTED, ''),
    'flat': (None, 'FLAT=1 ' + LISTED, ''),
    'wide': (no_vbmi, 'WIDE=1 python3 gen/main.py dsa_avx512w', ''),  # ML-DSA in 512 bits for cores without VBMI
    'rounds': (None, 'LISTED=1 python3 gen/main.py keccak_neon keccak_sha3 keccak_v2 keccak_apple', ''),
    'fence': (None, '', '-DFASTP_FENCE'),
}
# label, build without, build with, the targets (fastpq.h) and the operations concerned
X86, NEON = {1, 2, 3, 7}, {4, 5, 6, 8}
IDEAS = [('none (control)', 'same', 'all', X86 | NEON, ''), ('hashes share calls with samplers', 'apart', 'unwoven', X86 | NEON, ''),
         ('Keccak interleaved with arithmetic', 'unwoven', 'all', {4, 5, 8}, 'caps|sign'), ('early exit', 'late', 'all', X86 | NEON, 'sign'),
         ('low bits first', 'all', 'low', X86 | NEON, 'sign'), ('searched orders', 'listed', 'all', X86 | NEON, ''),
         ('single state on lines', 'lines', 'listed', {3}, ''), ('round for Zen', 'amd', 'listed', {7}, ''),
         ('shifted rotation offsets', 'less', 'listed', {1}, ''), ('two coefficients per byte', 'entry', 'listed', X86, 'sign'),
         ('software pipelining', 'flat', 'listed', NEON, 'KEM'), ('searched Keccak rounds', 'rounds', 'all', NEON, ''),
         ('no fence at entry', 'fence', 'all', {1, 7}, '')]
CELLS = {'keygen': 'keygen', 'parse+encaps': 'encaps', 'encaps_pre': 'encaps, precomputed key', 'parse+decaps': 'decaps',
         'decaps': 'decaps, precomputed key', 'import+sign': 'sign', 'sign_ready': 'sign, precomputed key', 'verify': 'verify',
         'verify_pre': 'verify, precomputed key'}
STATES = {'warm': 'warm', 'coldL2': 'out of L2', 'gap1ms': 'after 1 ms', 'gap3ms': 'after 3 ms', 'gap+after': 'with the work after'}


def write():
    shutil.rmtree(TREES, ignore_errors=True)
    for name, (edit, command, _) in TREE.items():
        tree = f'{TREES}/{name}'
        shutil.copytree(CODE, tree, ignore=shutil.ignore_patterns('build', 'target', 'rust', 'tests', '__pycache__'))
        if edit:
            edit(tree)
        run(command, tree)


def program(name, tree='all'):
    run(f'make -j8 CFLAGS="-O2 {TREE[tree][2]}"', f'{TREES}/{tree}')
    run(f'cc -O2 -w -no-pie -I{CODE}/include -I{CODE}/tools -o trees/{name}-{tree} {name}.c '
        f'-Wl,--whole-archive trees/{tree}/build/libfastpq.a -Wl,--no-whole-archive')
    return f'{RUN} trees/{name}-{tree}'


def plug(tree):
    run(f'make -j8 CFLAGS="-O2 {TREE[tree][2]}" && cc -O2 -fPIC -shared -Iinclude -o plug.so {HERE}/../compare/plugs/ours/plug.c '
        'build/libfastpq.a -Wl,-Bsymbolic,--gc-sections,--exclude-libs,ALL', f'{TREES}/{tree}')
    run(f'cc -O2 -w -o trees/diff ../compare/diff.c -ldl && trees/diff 20 all=trees/all/plug.so {tree}=trees/{tree}/plug.so')


def timed(modes, algorithms, messages, libraries, runs=9):
    """For each state, algorithm, operation and library: microseconds, and the time lost by the subsequent work, run by run."""
    run('cc -O2 -w -o trees/pqb ../compare/pqb.c -ldl -lrt')
    solo, seen = 'SOLO=1 SOLOMS=10' * ('GenuineIntel' in open('/proc/cpuinfo').read()), collections.defaultdict(list)
    for i in range(1, 1 + int(os.environ.get('RUNS', runs))):
        out = run(f'{solo} ORD={i} STK={272 * i} ONLY={",".join(CELLS)} REF=trees/all/plug.so {RUN} trees/pqb 15 {messages} {modes} '
                  f'{algorithms} {libraries}')
        for _, mode, a, o, library, us, lost in (l.split() for l in out.split('\n') if l[:2] == 'T '):
            seen[mode, {'k': 'ML-KEM-', 'd': 'ML-DSA-'}[a[0]] + a[3:], CELLS[o], library].append((float(us), float(lost)))
    return seen


def ratio(these, those):
    r = sorted(x[0] / y[0] for x, y in zip(these, those, strict=True))
    return f'{statistics.median(y[0] for y in those):.2f}', f'{statistics.median(r):.3f}', f'{r[0]:.3f}', f'{r[-1]:.3f}'


def time(core, labels=''):
    target = int(run(program('profile') + ' cpu')) & 255
    ideas = [i for i in IDEAS if target in i[3] and re.search(labels, i[0])] or sys.exit('no such idea for this target')
    trees = sorted({t for i in ideas for t in i[1:3]})
    for t in trees:
        plug(t)
    seen = timed('w', 'kem768,dsa65', 100, ' '.join(f'{t}=trees/{t}/plug.so' for t in trees))
    for idea, without, kept, _, concerns in ideas:
        for cell in dict.fromkeys(k[:3] for k in seen if re.search(concerns, ' '.join(k))):
            print(core, idea, *cell[1:], *ratio(seen[cell + (without,)], seen[cell + (kept,)]), sep='\t')


def wide(core):
    if 'avx512vl' not in open('/proc/cpuinfo').read():
        sys.exit('wide needs AVX-512')
    tree = 'all' if 'vbmi2' in open('/proc/cpuinfo').read() else 'wide'
    plug('all'), plug(tree)
    shutil.copy(f'{TREES}/{tree}/plug.so', f'{TREES}/wide.so')
    seen = timed('wcgGt', 'kem768,dsa65' if tree == 'all' else 'dsa65', 30, 'y@2=trees/all/plug.so z@3=trees/wide.so', 7)
    for cell in dict.fromkeys(k[:3] for k in seen):
        y, z = seen[cell + ('y@2',)], seen[cell + ('z@3',)]
        print(core, STATES[cell[0]], *cell[1:], *ratio(z, y), *(f'{statistics.median(x[1] for x in v):.0f}' for v in (y, z)), sep='\t')


def rounds(core):
    for tree, concerns in (('all', ''), ('rounds', 'one_[^p]|run')) if ARM else \
            (('all', ''), ('listed', 'avx|zen'), ('lines', 'one_avx512$'), ('amd', 'zen'), ('less', 'run4_avx2')):
        command, seen = program('routines', tree), collections.defaultdict(list)
        for _ in range(7):
            for name, first, *five in map(str.split, run(command).replace('\n+', '').strip().split('\n')):
                seen[name].append((float(first), (float(five[0]) - float(first)) / 4 if five else 0))
        for name in filter(re.compile(concerns).search, seen):
            print(core, tree, name, *(f'{statistics.median(x):.0f}' for x in zip(*seen[name])), sep='\t')


def shares(core):
    command = program('profile')
    symbols = sorted((int(a, 16), n) for a, t, n in map(str.split, run('nm -n --defined-only trees/profile-all').strip().split('\n')) if t in 'tT')
    starts = [a for a, _ in symbols]
    kinds = (('Keccak', 'keccak|seed_slots'), ('samplers', '_sample|_eta[24]'),
             ('challenge', r'challenge|_(aim|hint|r0_|z_\d|z_by|(small_|tail_)?product\d*_)'), ('arithmetic', '(kem|dsa)_'), ('other', ''))
    for n, name in enumerate(run(command + ' names').strip().split('\n')):
        count = collections.Counter()
        for pc in run(f'{command} time {n}').split():
            symbol = symbols[bisect.bisect(starts, int(pc, 16)) - 1][1]
            count[next(k for k, pattern in kinds if re.search(pattern, symbol) and not (k != 'other' and re.search('ml(kem|dsa)', symbol)))] += 1
        steps, lines = run(f'{command} steps {n}').split()
        print(core, *name.split(':'), *(f'{count[k] / count.total():.3f}' for k, _ in kinds), steps, 64 * int(lines), sep='\t')


if __name__ == '__main__':
    {'write': write, 'time': time, 'rounds': rounds, 'wide': wide, 'shares': shares}.get((sys.argv + [''])[1], lambda *_: sys.exit(__doc__))(*sys.argv[2:])
