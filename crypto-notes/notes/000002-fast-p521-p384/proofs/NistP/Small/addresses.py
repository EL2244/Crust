#!/usr/bin/env python3
"""addresses.py [test]: in the IR an address becomes a number only to be subtracted from another, compared with 0, passed on in a pair, or reduced to its place in a cache line by the two functions below.
In the IR of C only locals and constants are taken for aligned to more than eight bytes."""
import glob, os, re, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)))
PLACES = {'"fastp::system::to_line"': ['udiv i64 %, 8', 'sub i64 0, %', 'urem i64 %, 8'], 'memory_of': ['sub i64 0, %', 'udiv i64 %, 8', 'and i64 %, 7']}
def faults(text, plain):
    out = ['a constant'] * ('ptrtoint (' in text)
    for m in re.finditer(r'(?ms)^define [^@]*@("[^"]*"|[\w.$]+)\(.*?^\}', text):
        lines = [l.strip().partition(' = ') for l in m[0].split('\n')]
        uses = lambda v: [(a, c or a) for a, _, c in lines if re.search(re.escape(v) + r'(?![-\w.$])', c or a)]
        numbers = [a for a, _, c in lines if c.startswith('ptrtoint') or re.fullmatch(r'extractvalue \[2 x i64\] \S+, 0', c)]
        for v in numbers:
            steps = PLACES.get(m[1], [])
            while steps and len(u := uses(v)) == 1 and re.sub(r'%[-\w.$]+', '%', u[0][1]) == steps[0]: v, steps = u[0][0], steps[1:]
            if m[1] in PLACES: out += [m[1]] * bool(steps); continue
            for _, c in uses(v):
                apart = (x := re.fullmatch(r'sub (?:nuw )?i64 (\S+), (\S+)', c)) and x[1] in numbers and x[2] in numbers
                if not (apart or re.fullmatch(rf'icmp (eq|ne) i64 {re.escape(v)}, 0|insertvalue \[2 x i64\] poison, i64 {re.escape(v)}, 0|inttoptr i64 {re.escape(v)} to ptr|store i64 {re.escape(v)}, ptr \S+\.fca\.0\.gep, align 8', c)): out.append(f'{m[1]}: {c}')
        made = {a: c for a, _, c in lines if c}
        def local(p):
            while (x := re.match(r'getelementptr [^%@]*(?:%struct[\w.]+)?[^%@]*, ptr ([%@][-\w.$]+)', made.get(p, ''))): p = x[1]
            return p[0] == '@' or made.get(p, '').startswith('alloca')
        for a, _, c in lines[1:] * plain:
            big = r'align (?:16|32|64|\d{3,})'
            if not c.startswith('alloca'): out += [f'{m[1]}: {c or a}' for x in re.findall(rf'ptr (?:\w+ )*{big} (?:getelementptr[^@]*)?([%@][-\w.$]+)|ptr (?:getelementptr[^@]*)?([%@][-\w.$]+)[^%]*, {big}', c or a) if not local(x[0] or x[1])]
        out += [m[1]] * (plain and bool(re.search(r'align (16|32|64|\d{3,})', m[0].split('\n')[0])))
    return out
of_c = lambda f: f in ('Clang/x86.ll', 'Clang/a64.ll', 'Extra/x86.ll', 'Extra/a64.ll')
texts = {f: open(f, encoding='latin-1').read() for f in sorted(glob.glob('*/*.ll'))}
if x := [f'{f}: {y}' for f, t in texts.items() for y in faults(t, of_c(f))]: sys.exit('\n'.join(x))
if sys.argv[1:] == ['test']:
    for f, a, b in (cases := [('Rust/x86.ll', r'(%_0) = urem i64 (\S+), 8', r'\1 = urem i64 \2, 16'), ('Rust/x86.ll', r'(%_3 = udiv i64 (%_4), 8)', r'\1\n  %x = lshr i64 \2, 6'), ('Clang/x86.ll', r'and i64 %div, 7', 'and i64 %div, 15'), ('Clang/x86.ll', r'ptr align 8 %arraydecay5', 'ptr align 16 %arraydecay5'), ('Clang/a64.ll', r'(load i64, ptr %arrayidx, align) 8', r'\1 32'),
            ('Port/plain.ll', r'(%\S+) = ptrtoint ptr (\S+) to i64', r'\1 = ptrtoint ptr \2 to i64\n  %x = and i64 \1, 64'), ('Clang/a64.ll', r'(%\S+) = (extractvalue \[2 x i64\] \S+, 0)', r'\1 = \2\n  %x = and i64 \1, 64')]):
        if (t := re.sub(a, b, texts[f], count=1)) == texts[f] or not faults(t, of_c(f)): sys.exit(f'not refused: {f}: {b}')
    print(len(cases), 'refused')
