#!/usr/bin/env python3
"""thin.py x86|arm: in a copy of the note, after the generators, cuts the last far modules down to their definitions and statements, so that the build with the models is short.
The other far modules are built as drafts (NISTP_DRAFT).  Not trusted: join.sh compares what is used with the whole build."""
import glob, os, re, sys
os.chdir(os.path.dirname(os.path.realpath(__file__)) + '/../..')
def x86():
    F = r'(Ifma128|Ifma|Avx2|Mulx)(384|521)'
    thin = re.compile(rf'NistP\.Small\.(X86\.(Secret|Settled|Digests|Wipes|Higher){F}|Served\.Fields|Served\.Wiped{F}|X86\.Parts\.(Joined|Linked|Rows){F}By\w+|Methods\.X86\.(Runs)?{F}m\d+|Extra\.X86\.{F})$')
    base = 'X86.Settled X86.Avx2Base X86.Mulx384Base X86.Mulx521Base Served.X86 Served.Wiping Served.JoinedAt Text.AnyJoin Routine.Serves Routine.Parts Check.Shim Dump.All Methods.Data Extra.Quiet Extra.Over'.split()
    def cut(t):
        d = 0
        for m in re.finditer(r'[(\[{⟨]|[)\]}⟩]|:=', t):
            g = m[0]
            if g in '([{⟨': d += 1
            elif g != ':=': d -= 1
            elif d == 0 and not re.search(r'\blet \w+ $', t[:m.start()]): return t[:m.start()]
    n = 0
    for f in glob.glob('NistP/Small/**/*.lean', recursive=True):
        m = f[:-5].replace('/', '.')
        if not thin.match(m): continue
        t = open(f).read()
        if t.startswith('-- thin'): continue
        imps = [x for x in re.findall(r'^import (\S+)', t, re.M) if thin.match(x)]
        if s := re.search(r'Parts\.Joined(\w+)', m): imps.append('NistP.Small.X86.Parts.Rows' + s[1])
        out = '-- thin\n' + ''.join(f'import {x}\n' for x in ['NistP.Small.' + b for b in base] + imps)
        for c in re.split(r'\n(?=theorem |def |found |plan |share |/--|namespace |end |open |variable |set_option |omit |\n)', re.sub(r'^import .*\n', '', t, flags=re.M)):
            c = c.strip('\n')
            if c.startswith('theorem'):
                s = cut(c)
                if '(hl : Loaded env machine)' in s and 'Planned' not in s and '.Ok format' not in s: out += s + ':= sorry\n'
            elif c.startswith('open Isa'): out += c + '\nopen Isa.Core\n'
            elif re.match(r'(def |namespace |end |open [^\n]*(?<! in)$|variable |set_option [^\n]*(?<! in)$)', c) and not c.startswith('def done') : out += c + '\n'
        open(f, 'w').write(out); n += 1
    print('thin', n)
def arm():
    os.chdir('sail')
    def put(f, t):
        if open(f).read() != t: open(f, 'w').write(t)
    base = ['Transfer.ExtraArm', 'Transfer.ArmPlan', 'NistP.Small.Methods.Data', 'NistP.Small.A64.Writers'] + ['NistP.Small.A64.Parts.Found' + f for f in '384 521 384s 521s 384w'.split()]
    for f in glob.glob('../NistP/Small/RoutineA64/*p[35]*/Found.lean'): put(f, re.sub(r'^found .*\n', '', open(f).read(), flags=re.M))
    for f in glob.glob('Transfer/Claims/Arm*.lean'):
        t = open(f).read(); sets = re.findall(r'^import NistP.Small.RoutineA64.(\w+)\.', t, re.M)
        t = re.sub(r'^import .*\n', '', t, flags=re.M); t = re.sub(r' :=\n(  .*\n)+', ' := by have := Y; sorry\n', t)
        put(f, ''.join(f'import {m}\n' for m in base + [f'NistP.Small.RoutineA64.{s}.Found' for s in sets]) + t)
    f = 'Transfer/Way/Static.lean'; t = open(f).read(); t = re.sub(r'^import Transfer.Way.*\n', '', t, flags=re.M); put(f, 'import Transfer.ArmPlan\n' * ('ArmPlan' not in t) + re.sub(r' :=\n(  .*\n)+', ' := sorry\n', t))
{'x86': x86, 'arm': arm}[sys.argv[1]]()
