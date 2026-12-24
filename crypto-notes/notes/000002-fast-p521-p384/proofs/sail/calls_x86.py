#!/usr/bin/env python3
"""calls_x86.py: from the statements of ../NistP/Small, writes Transfer/Claims/X86*.lean (the claims on any processor to which calls carry over), their instances on Sail in Transfer/X86, and theorems-x86.txt."""
import glob, os, re
here = os.path.dirname(os.path.realpath(__file__)); small = here + '/../NistP/Small/'; read = lambda f: open(small + f).read()
features = lambda f: '[.avx512, .ifma, .bmi, .adx]' if f == 'ifma128521' else '[.avx512, .ifma, .vbmi2, .bmi, .adx]' if f[0] == 'i' else '[.bmi, .adx]'
listed = []
def put(name, imports, title, text, space='SailX86.Small', theorems=()):
    text = ''.join(f'import {m}\n' for m in imports) + f'/-! # {title} (written by calls_x86.py) -/\n' + 'noncomputable section\n' * ('Reach' not in name) + f'namespace {space}\nopen NistP Isa Isa.Core Isa.X86 NistP.Small.X86 Compose\n' + \
        'open NistP.Small Compose.X86\n' * (not re.search('Reach|Kept', name)) + f'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\n{text}\nend {space}\n'
    file = f'{here}/Transfer/{name}.lean'; os.makedirs(os.path.dirname(file), exist_ok=True)
    if not os.path.exists(file) or open(file).read() != text: open(file, 'w').write(text)
    if theorems: listed.append(f'Transfer.{name.replace("/", ".")} {space} {" ".join(theorems)}\n')
def claims(name, f, imports, title, l):      # l: name, binders, statement with ON and AT for the processor, proof from t and L
    assert l, name
    F = f'(field "{f}")'; b = lambda x: ' [rt : Routines]' * x
    put('Claims/X86' + name, ['Transfer.SmallX86'] + ['NistP.Small.' + m for m in imports], title, 'variable {E : Small.Call → Cpu} {env : Env}\n' + ''.join(
        f'theorem {n}{b(r)} (t : Carry env E machine {F}) (L : Loaded env machine) : {s.replace("ON", "E env.sym machine")} :=\n  {p}\n' for n, r, s, p in l), 'Compose.X86.Claims')
    put('X86/' + name, ['Transfer.X86.Entry' + f.capitalize(), 'Transfer.Claims.X86' + name], title, 'variable {c : Isa.Link.Choice} {base : W}\n' + ''.join(
        f'theorem {n}{b(r)} (n : Fits c base) : {s.replace("ON", f"(sail c base {features(f)}) (sym c base) machine")} := by\n  have := Claims.{n} (links_{f} n).2 (links_{f} n).1; exact this\n' for n, r, s, p in l), theorems=[x[0] for x in l])
def plain(file):      # the theorems that state Keeps, Leaves, Digests or JoinedAt
    for n, r, vs, k, rest in re.findall(r'theorem (\w+)( \[Routines\])? \{env : Env\} \(hl : Loaded env machine\) : ((?:∀ \w (?:<|∈) (?:\[.*?\]|[^,])*, )*)(Keeps|Leaves|Digests|Text\.JoinedAt) env machine (.*?) :=', read(file)):
        xs = ''.join(f' x{i} h{i}' for i in range(vs.count('∀'))); k = k.removeprefix('Text.').removesuffix('At')
        use = f't.joined L ({n} L)' if k == 'Joined' else f'fun{xs} => t.{k.lower()} ({n} L{xs})'
        yield n + '_on', bool(r), f'{vs}{k}On ON {rest}', f'{use} fun _ l => ⟨{"rt" if r else "inferInstance"}, {n} l{xs}⟩'

names = re.findall(r'FASTP_LOCAL fastprun_(\w+)', read('X86/machine.S')); n = open(here + '/Transfer/X86/ImageSmall.lean').read().count('def piece'); parts = [(a, min(a + 8, n)) for a in range(0, n, 8)]
put('X86/ReachSmall', ['Transfer.X86.Reach', 'Transfer.X86.CutSmall'], 'What each entry reaches (a search)', 'def reach (name : String) : Nat := reached machine ((machine.labels.lookup ("fastprun_" ++ name)).getD 0)\n'
    + ''.join(f'def from_{f} : Nat := number% reach "{f}"\n' for f in names) + f'def sets : List Nat := [{", ".join("from_" + f for f in names)}]\n')
for a, b in parts: put(f'X86/KeptSmall{a}', ['Transfer.X86.ReachSmall'], 'These sets are closed', ''.join(f'theorem kept{j} : keepsTo.k sets (cut.code {j}) (cut.t * cut.r * {j}) = true := by decide +kernel\n' for j in range(a, b))
    + f'theorem keptTo{b} : Kept cut sets {a} {b} := {"(" * (b - a)}Kept.nil{"".join(f".more kept{j})" for j in range(a, b))}\n')
put('X86/KeptSmall', [f'Transfer.X86.KeptSmall{a}' for a, _ in parts], 'These sets are closed', f'theorem kept : Kept cut sets 0 {n} := {"(" * len(parts)}{"".join(f".join keptTo{b})" if a else f"keptTo{b})" for a, b in parts)}\n')

sets = [l.split()[:2] for l in read('X86/sets.txt').splitlines()]
fields = re.findall(r'theorem serves_(\w+) .*?\) (P\d+) \S+ v\) \((2 \^ \d+) : ℕ\) (\S+) i :=', read('Served/Fields.lean'))
assert sorted(x[0] for x in fields) == sorted(set(names) - {'open384'}) and {f for _, f in sets} <= set(names)
for f, C, R, X in fields:
    cap, fs, F = f.capitalize(), features(f), f'(field "{f}")'
    put('X86/Entry' + cap, ['Transfer.X86.CallsBase'], f'The entry fastp_run_{f}', f'variable {{c : Isa.Link.Choice}} {{base : W}}\ntheorem entry_{f} : entryOk from_{f} {fs} {F}.name = true := by decide +kernel\n'
        f'theorem links_{f} (n : Fits c base) : Loaded (envOf machine (sym c base)) machine ∧ Carry (envOf machine (sym c base)) (sail c base {fs}) machine {F} := links entry_{f} (by decide +kernel) n\n'
        f'theorem carried_{f} (n : Fits c base) (r : NistP.Small.Run) : let g := call machine {F} r; Carried (sail c base {fs} g) (sym c base) machine sysV g := by\n  have := (links_{f} n).2.carried (links_{f} n).1 r; exact this\n'
        f'theorem related_{f} (n : Fits c base) (r : NistP.Small.Run) : let g := call machine {F} r; Related (sail c base {fs} g) (sym c base) machine g := by\n  have := related (links_{f} n).2 (links_{f} n).1 r; exact this\n', theorems=['carried_' + f, 'related_' + f])
    claims('Calls' + cap, f, ['Served.Fields', 'Served.Wiped' + cap, 'X86.Wipes' + cap], f'The calls of fastp_run_{f}', [(f'on_{f}', False, f'FieldOn ON {C} ({R} : ℕ) {X} {F} Dumps.{f}',
        f't.field L secret_{f} leaves_{f} serves_{f} paired_{f} signs_{f} digests_{f} digested_{f} wipes_{f} cleans_{f} builds_{f}')])
    mine = [s for s, g in sets if g == f]
    for s in mine: claims('Calls' + s, f, ['X86.Parts.Joined' + s], f'The calls of fastp_run_{f} with routines', [(f'on_{s}', False, f'SetOn ON {C} ({R}) {X} {F} {s}.dump {s}.paces', f't.set L {s}.joined')])
    if mine and (l := list(plain(f'X86/Higher{cap}.lean'))): claims('Higher' + cap, f, ['X86.Higher' + cap], f'fastp_run_{f} at the values of PACE that go with routines', l)
    if os.path.exists(f'{small}Extra/X86/{cap}.lean'):      # the report lists the fields that have them
        more = ' '.join(f'({x})' for x in re.findall(rf'theorem (?:leaves|serves)_extra_{f} .*?∀ i ∈ (.*?),', read(f'Extra/X86/{cap}.lean')))
        claims('Extra' + cap, f, ['Extra.X86.' + cap], f'The further programs on fastp_run_{f}', [(f'extra_{f}', False, f'ExtraOn ON {C} ({R} : ℕ) {X} {F} Dumps.{f} {more}',
            f't.extra L secret_extra_{f} leaves_extra_{f} hands_extra_{f} serves_extra_{f} eight_{f} settled_eight_{f}')])
    methods = [k for k in range(1, 100) if '128' not in f and os.path.exists(f'{small}Methods/X86/{cap}m{k}.lean')]; assert len(methods) in (0, 10)      # none where the tree has no theorems on them
    if methods:
        l = [x for k in methods for m in ('Runs', '') for x in plain(f'Methods/X86/{m}{cap}m{k}.lean')]; assert len(l) == 3 * len(methods)
        claims('Methods' + cap, f, [f'Methods.X86.{m}{cap}m{k}' for k in methods for m in ('Runs', '')], f'The methods of ECDH on fastp_run_{f}', l)
    runs = f'sample Dumps.{f} ++ [{", ".join(s + ".dump" for s in mine)}].flatMap owned ++ [{", ".join(f"Dumps.{f}x{k}" for k in [1, 10] * ('128' not in f))}].flatMap methods' + f' ++ further Dumps.{f}'
    most = 35 + 6 * len(mine); groups = range(0, most, 4); name = f'Claims/X86Sample{cap}'
    put(name, ['Transfer.Claims.SampleX86', 'Transfer.X86.ImageSmall', 'NistP.Small.Methods.Data', 'NistP.Small.Dump.' + cap] + [f'NistP.Small.X86.Parts.Rows{s}' for s in mine], 'A sample of calls',
        f'def runs_{f} : List NistP.Small.Run := {runs}\ntheorem most_{f} : runs_{f}.length ≤ {most} := by decide +kernel\n', 'Compose.X86.Claims')
    for a in groups: put(f'{name}x{a}', ['Transfer.' + name.replace('/', '.')], 'A sample of calls', ''.join(
        f'theorem tried_{f}_{i} : runs_{f}[{i}]?.all (tried SailX86.Small.spots {F}) = true := by decide +kernel\n' for i in range(a, min(a + 4, most))), 'Compose.X86.Claims')
    put('X86/Met' + cap, ['Transfer.X86.MetSmall'] + [f'Transfer.Claims.X86Sample{cap}x{a}' for a in groups], 'The premises can hold', f'theorem met_{f} : ∀ r ∈ {runs}, Meets (call machine {F} r) :=\n'
        f'  met (each {most} Claims.most_{f} ({"".join(f"Nat.forall_lt_succ_left.2 ⟨Claims.tried_{f}_{i}, " for i in range(most))}fun _ h => absurd h (Nat.not_lt_zero _){"⟩" * most}))\n', theorems=['met_' + f])
open(here + '/theorems-x86.txt', 'w').write(''.join(listed))
