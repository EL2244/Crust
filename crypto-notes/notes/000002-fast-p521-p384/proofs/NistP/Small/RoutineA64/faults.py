#!/usr/bin/env python3
"""faults.py (in proofs/): seeds one fault each in handler, programs, CHOICE and END; all must be refused, and the unchanged texts must pass."""
import os, re, shutil, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
def after(label, k, old, new):      # the k-th match behind the label
    def f(t, d):
        a = t.index(label + ':'); m = list(re.finditer(old, t[a:a + 200000]))[k]
        return t[:a + m.start()] + m.expand(new) + t[a + m.end():], d
    return f
def word(kind, line, old, new):      # in this line of the dump
    def f(t, d):
        l = d.split('\n'); i = [j for j, x in enumerate(l) if x.startswith(kind)][line]
        w = l[i].split(); k = [j for j, x in enumerate(w[1:], 1) if old(j - 1, int(x, 16))][0]; w[k] = '%x' % new(int(w[k], 16)); l[i] = ' '.join(w)
        return t, '\n'.join(l)
    return f
def faults(c):
    h = 'Lm_routine'
    return dict(same=lambda t, d: (t, d), mask=after(h, 1, ', ne', ', eq'), one=after(h, 0, 'mov x16, #1', 'mov x16, #2'), place=after(h + '_call', 0, 'add x2, x1, #80', 'add x2, x1, #88'),
        point=after(h + '_in', 0, 'add x2, x2, #80', 'add x2, x2, #72'), count=after(h + '_back', 0, 'mov x25, #3', 'mov x25, #2'), stride=after(h + '_out_next', 0, '#80', '#72'),
        carry=after(h + '_out521', 3, 'lsr #58', 'lsr #57') if c == '521' else after(h + '_out', 0, 'str xzr', 'str x6'), branch=after(h, 0, 'cmp x15, #0', 'cbz x15, Lm_unknown'),
        frame=after(h + ('_call' if c == '384' else '_not3'), 0, r'sub sp, x29, #(\d+)', 'sub sp, x29, #608'), clear=after('Lm_counted', 0, 'lsl x27, x27, #7', 'lsl x27, x27, #6'),
        far=after(h + '_call', 0, 'lsl x10, x10, #2', 'lsl x10, x10, #3'), secret=after(h + '_load', 0, r'ldr x11, \[x12\]', 'ldr x11, [x12, x15]'),
        top=after('Lm_clear_memory', 0, r'#144\n  add x1, x27, #15', '#176\n  add x1, x27, #14'),
        room_base=word('constants', 0, lambda j, w: j == 169, lambda w: w - 1), room_times=word('constants', 0, lambda j, w: j == 169, lambda w: w - 0x100),
        bound=after('Lm_CHECK', 0, 'ccmp x5, #0, #4, cc', 'ccmp x5, #0, #4, cs'),
        pages_base=word('constants', 0, lambda j, w: j == 169, lambda w: w - 3), pages_times=word('constants', 0, lambda j, w: j == 169, lambda w: w - 0x200), other=word('constants', 0, lambda j, w: j == 169, lambda w: w + 0x10000),
        end=word('program', 19, lambda j, w: w % 256 == 0, lambda w: 0x100), scalar=word('program', 20, lambda j, w: w % 256 == 31, lambda w: w + (10 << 32)),
        swapped=word('program', 19, lambda j, w: w % 256 == 32, lambda w: w - (10 << 48)), unreduced=word('program', 18, lambda j, w: w % 256 == 5, lambda w: w + (40 << 48)),
        sum=word('program', 15, lambda j, w: w % 256 == 32, lambda w: w + (10 << 32)), key=word('program', 17, lambda j, w: w % 256 == 32, lambda w: w + (10 << 32)), check=word('program', 16, lambda j, w: w % 256 == 1, lambda w: w + (10 << 32)))
text = open(here + '/../A64/machine.S').read(); cut = text.index('\n', text.index('  ret', text.index('Lm_return:'))) + 1      # the routines are units: their labels are enough
text = text[:cut] + ''.join(l + ':\n  ret\n' for l in sorted(set(re.findall(r'Lm_fastp\w+', text[:cut]))))
shutil.rmtree('.lake/faults', ignore_errors=True)
for c in '384', '521':
    for n, f in faults(c).items():
        choice = int(re.search(r'chosen (\d+)', open('%s/%s/Found.lean' % (here, 'V2p384' if c == '384' else 'N3p521')).read())[1])
        t, d = f(*word('constants', 0, lambda j, w: j == 169, lambda w: choice)(text, open('%s/../Dump/sve%s.txt' % (here, c)).read()))
        os.makedirs('.lake/faults/%s-%s' % (c, n)); open('.lake/faults/%s-%s/machine.S' % (c, n), 'w').write(t); open('.lake/faults/%s-%s/dump.txt' % (c, n), 'w').write(d)
shutil.copy(here + '/Faults.lean.txt', here + '/Faults.lean')
subprocess.run('cp lakefile.toml .lake/kept; python3 tools/lakefile.py --release --serial . > .lake/lf; cp .lake/lf lakefile.toml', shell=True)
out = subprocess.run('lake build NistP.Small.RoutineA64.Faults', shell=True, capture_output=True, text=True).stdout
os.remove(here + '/Faults.lean'); shutil.copy('.lake/kept', 'lakefile.toml')
rows = sorted(re.findall(r'(\d+-\w+): (\[.*\])', out))
for r in rows: print(*r)
if not rows: print(out[-1500:])
sys.exit(len(rows) != 2 * len(faults('384')) or any((v == '[]') != n.endswith('same') for n, v in rows))
