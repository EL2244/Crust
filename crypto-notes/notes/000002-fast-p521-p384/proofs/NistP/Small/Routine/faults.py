#!/usr/bin/env python3
"""faults.py [NAME..] (in proofs/, after X86/calls.py): seeds one fault each in the handlers, the programs, END and the word CHOICE; all must be refused, and the unchanged texts must pass."""
import os, re, shutil, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
sets = {l[1]: l for l in map(str.split, open(here + '/../X86/sets.txt')) if l[1] != 'avx2521' and l[3] == l[4] and len(l) > 6 + (l[1] == 'avx2384')}      # name, field, CHOICE, mask, value, routines
def after(label, k, old, new):      # the k-th match behind the label
    def f(t, d, w):
        a = t.index(label + ':'); m = list(re.finditer(old, t[a:]))[k]
        return t[:a + m.start()] + m.expand(new) + t[a + m.end():], d, w
    return f
def word(program, code, by):      # in the first instruction with this code of the program with this number in curve.c
    def f(t, d, w):
        l = d.split('\n'); i = [j for j, x in enumerate(l) if x.startswith('program')][program]
        x = l[i].split(); k = [j for j, y in enumerate(x[1:], 1) if int(y, 16) % 256 == code][0]; x[k] = '%x' % (int(x[k], 16) + by); l[i] = ' '.join(x)
        return t, '\n'.join(l), w
    return f
def faults(f):
    c, h = f[-3:], dict(m='Lu_plain384routine', a='Lu_open384routine').get(f[0], 'Lu_%sroutine' % f)
    all_ = dict(same=lambda *x: x, mask=after(h, 1, 'vpand ', 'vpor '), one=after(h, 0, r'movl \$1,', 'movl $2,'), place=after(h, 0, r'leaq 384\(%r8\), %rsi', 'leaq 392(%r8), %rsi'),
        point=after(h, 0, r' 80\(%rdx\)', ' 0(%rdx)'), stride=after(h + '_coordinate', 0, r'addq \$80, %r12', 'addq $72, %r12'), swapped_bytes=lambda t, d, w: (t, d, w + (1 << (48 if f[0] == 'a' else 16))))
    if f[0] == 'a': return all_ | dict(opened=word(21, 32, 10 << 32), top=after(h + '_coordinate', 0, r'movq \$0, 64', 'movq $1, 64'))      # a call of the other routine has no verdict: the search enters it and runs out of memory
    e, x = ('Lu_leave128', 'x') if f[0] == 'm' else ('Lu_leave512', 'y')
    all_ |= dict(scale=after(h, 0, r' 160\(%rdx\)', ' 80(%rdx)'), probe=after('Lu_probe_page', 0, r'subq \$4096, %rsp', 'subq $8192, %rsp'),
        sweep=after(e + '_below', 0, r'vmovdqu %%%smm0, 96\(%%rsp\)' % x, 'nop'), lowest=after(e + '_below', 1, r'vmovdqu %%%smm0, 0\(%%rsp\)' % x, 'nop'),
        pages_base=lambda t, d, w: (t, d, w - 1), pages_times=lambda t, d, w: (t, d, w - 256), end_key=word(18, 0, -256), end_ecdh=word(19, 0, -256), scalar=word(20, 31, 10 << 32), swapped=word(19, 32, 10 << 48),
        uncleared=word(19, 17, -0x800), unreduced=word(18, 5, 40 << 48), keyed=word(17, 32, 10 << 32))
    if c == '384': all_['summed'] = word(15, 31, 10 << 32)
    if f[0] == 'm': return all_
    return all_ | dict(bits=after(h, 0, r'(%eax\n  andl \$)\d+', r'\g<1>289'), count=after('Lu_leave', 0, r'subl \$63', 'subl $64'), divided=word(19, 33, 10 << 32),
        carry=after(h + '_coordinate', 2, r'vpaddq', 'vpsubq') if c == '521' else after(h + '_coordinate', 0, r'movq \$0, 64', 'movq $1, 64'))
seeded, names = here + '/Seeded', []
shutil.rmtree(seeded, ignore_errors=True)
for f, (S, _, w, mask, _, *have) in sets.items():
    c = f[-3:]; ready = re.search(r'∀ r ∈ (.*), r\.Ok', open('%s/../X86/Inverts%s%s.lean' % (here, 'Ifma' * (f[0] == 'i'), c)).read())[1]
    for n, g in faults(f).items():
        if sys.argv[1:] and f'{f}_{n}' not in sys.argv: continue
        names.append(f'{f}_{n}'); os.makedirs(f'{seeded}/{names[-1]}')
        text, dump, choice = g(open(here + '/../X86/machine.S').read(), open('%s/../Dump/%s.txt' % (here, f)).read(), int(w))
        open(f'{seeded}/{names[-1]}/machine.S', 'w').write(text); open(f'{seeded}/{names[-1]}/dump.txt', 'w').write(dump)
        case = f'({{ Dump.parse (include_str "DIR/dump.txt") with form := Dumps.{f}.form }}.chosen {choice}) [{", ".join(S + "." + k for k in have)}] parts{c} (field "{f}") params{c} {f} {f}_le {f}_asks ({ready}) {mask} {[1] if f[0] == "a" else [0, 1, 2]} [15, 16, 18]'
        open(f'{seeded}/{names[-1]}.lean', 'w').write(open(here + '/Faults.lean.txt').read().replace('CASE', case).replace('SET', S).replace('DIR', names[-1]))
subprocess.run('cp lakefile.toml .lake/kept; python3 tools/lakefile.py --release --serial . > .lake/lf; cp .lake/lf lakefile.toml', shell=True)
out = subprocess.run(['lake', 'build'] + ['NistP.Small.Routine.Seeded.' + n for n in names], capture_output=True, text=True).stdout
shutil.rmtree(seeded); shutil.copy('.lake/kept', 'lakefile.toml')
rows = sorted(re.findall(r'Seeded/(\w+)\.lean\S* def failed : List String :=\n(\[.*\])', out))
for r in rows: print(*r)
if len(rows) != len(names): print(''.join(l + '\n' for l in out.splitlines() if l.startswith('error'))[:2000])
sys.exit(len(rows) != len(names) or any((v == '[]') != n.endswith('same') for n, v in rows))
