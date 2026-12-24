#!/usr/bin/env python3
"""table.py OUT..: the rows for directories that run.sh, runl.sh, real.sh and high.sh wrote.
table.py -o FILE NAME: writes the head of FILE and its rows NAME and NAME-* from out/, and keeps the other rows.
Exits 1 on a difference (but under -pac), a run that did not end, or a control that is missed."""
import glob, os, re, sys
HEAD = """\
# Written by table.py from runs of all.sh or of the scripts that it calls, a processor at a time; the states and calls of a row give its size, and a row lists the runs made on that processor.
# NAME, NAME-avx2: Go's assembly routines; -sx, -sa: lines of Small/*/machine.S; -cx, -ca: calls of drive.c (pac: keys on; nopac: off; pac-open: on, x30 open at paciasp and autiasp);
# -high: memory at the addresses of bases.sh; -lx, -ha, -hs: the lists of forms in the model's own tests (lists.sh); -wrong: seeded.py.
# br and blr, which set BTYPE on cores with BTI, do not count as forms that change state outside the model.
# Routines with instructions that a processor lacks (AVX-512 on zen3) are absent; native then gives no count of instructions reached, as the model runs these routines to their end.
"""
into, bad, rows = None, [], []
if sys.argv[1] == '-o': into, name = sys.argv[2:]; sys.argv[1:] = sorted(glob.glob('out/' + name) + glob.glob('out/' + name + '-*'))
for o in sys.argv[1:]:
    rd = lambda f: open(o + '/' + f).read().splitlines() if os.path.exists(o + '/' + f) else []
    F = [l[5:].split('\t') for l in rd('each.txt') if l.startswith('FORM')]
    s = lambda i: sum(int(f[i]) for f in F)
    c = re.search('-(c[ax])', os.path.basename(o)); absent = set()      # calls of drive.c; routines with instructions that the processor lacks
    t = ['%s (%s)' % (os.path.basename(o), rd('cpu.txt')[0].split(':')[1].strip())]
    if F: t.append('instructions %d in %d forms, absent %d, without meaning %d; states %d, both fault %d, model stricter %d, past the page without a fault %d (without a mask or predicate %d), differences %d, forms that change state outside the model %d, or as they fault %d' % (s(1), len({f[0] for f in F}), s(7), s(8), s(2), s(3), s(4), s(5), sum(int(f[5]) for f in F if not re.search(r'\{%k|\bp[A-Z]|maskmov', f[0])), s(6), len({f[0] for f in F if int(f[9], 16) & 0xff and not re.match('bl?r ', f[0])}), len({f[0] for f in F if int(f[9], 16) & 0x10000})))
    for m, k in ('whole', 'UNIT'), ('native', 'UNIT'), ('real', 'REAL'):
        lacks = set() if c else {l.split()[1] for l in rd(m + '.txt') if re.match(r'DIFF .*signal 4\b', l)} - {l.split()[1] for l in rd(m + '.txt') if re.match(r'DIFF (?!.*signal 4\b)', l)}
        absent |= lacks
        U = [list(map(int, l.split()[2:])) for l in rd(m + '.txt') if l.startswith(k) and l.split()[1] not in lacks]
        hit = [max(c) > 0 for c in zip(*[eval(l[5:]) for l in rd(m + '.txt') if l.startswith('HITS')])]; hits = str(sum(hit))
        if c and hit:
            M = open(c[1] + '.map').readlines(); traps = len(hit) - sum(l[0] == 'c' for l in M)      # which the parser puts where a section ends
            R = [int(l.split()[2]) + traps for l in M if l[0] == 'r']      # one of the first instructions of each routine
            hits += ' of %s (routines %d of %d)' % (next(l for l in rd(m + '.txt') if l.startswith('reached')).split()[-1], sum(hit[k] for k in R), len(R))
            hits += ', programs %d ended %d,' % tuple(sum(l.startswith(x) for l in rd(m + '.txt')) for x in ('==', 'right results'))
        if U: t.append('%s calls' % m + ' (%d routines absent)' % len(lacks) * bool(lacks) + ' %d steps %d%s differences %d' % (sum(u[-3] for u in U), sum(u[-2] for u in U), '' if lacks and m == 'native' else ' reached ' + hits, sum(u[-1] for u in U)))
    for m in 'text', 'micro', 'seeded':
        e = [list(map(int, re.findall(r'\d+', l)[-2 if m == 'seeded' else 0:][:2])) for l in (l.split('\t', 1)[-1] for l in rd(m + '.txt') if re.match('END|SEEDED', l))]
        if e: t.append('%s controls %d caught %d%s%s' % (m, *map(sum, zip(*e)), ' (besides %d that the parser refuses)' % sum(int(l.split()[-1]) for l in rd(m + '.txt') if l.startswith('END')) * (m == 'text'), ''.join('; ' + l for f in ('ask-', 'replay-', 'left-') for l in rd(f + m + '.txt')[-1:] if re.match('ASKED|REPL|LEFT', l))))
    e = [list(map(int, l.split()[2:])) for l in rd('stores.txt') if l.startswith('STORES')]
    if e: t.append('stores controls %d caught %d, no byte changed %d, missed %d' % (sum(map(sum, e)), *map(sum, zip(*e))))
    t += [l for l in rd('sweep.txt')[:2]] + ['tagged differences %d' % sum(int(l.split('\t')[6]) for l in rd('tagged.txt') if l.startswith('FORM'))] * bool(rd('tagged.txt'))
    t += ['kernel ' + l[7:] for l in rd('kernel.txt') if l.startswith('KERNEL')] + ['wrong meaning, ' + l for l in rd('wrong.txt')]
    bad += [l for l in t if re.search(r'FAULT|DIFF|missed [1-9]', l) or re.search(r'(?<!tagged )differences [1-9]|outside the model [1-9]|kernel 0 |programs (\d+) ended (?!\1,)', l) and not o.endswith('-pac')]
    bad += [l for f in glob.glob(o + '/*.txt') for l in open(f) if l.startswith('DIFF ') and not re.search('(tagged|sum).txt$|-pac/', f) and not ('signal 4' in l and l.split()[1] in absent)]
    for m in 'each', 'text', 'micro', 'tagged', 'whole', 'native', 'real', 'seeded', 'stores', 'sweep':      # a part of a run begins with == and has to end
        if os.path.exists(o + '/' + m + '.txt') and (not any(re.match('END|reached|SEEDED|STORES|SWEEP ldmxcsr', l) for l in rd(m + '.txt')) or any(re.match('uncaught|ptrace|child gone|--- FAIL', l) for l in rd(m + '.txt'))
                or sum(l.startswith('==') - bool(re.match('END|reached|ended', l)) for l in rd(m + '.txt')) > 0): bad.append(o + ': ' + m + ' did not end')
    rows.append('\n    '.join(t) + '\n')
if into:
    old = re.findall(r'^[^#\s].*\n(?: .*\n)*', open(into).read(), re.M)
    open(into, 'w').write(HEAD + ''.join(b for b in old if not re.match(re.escape(name) + '[- ]', b)) + ''.join(rows))
else: print(*rows, sep='', end='')
if bad: sys.exit('\n'.join(bad))
