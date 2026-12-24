#!/usr/bin/env python3
"""joins_seeded.py [MODULE..]: one side of a join is changed, in the statement or in the proof; the unchanged theorem has to pass and each change to be refused.  Run in proofs/, after a build."""
import concurrent.futures, os, re, subprocess, sys
os.environ.pop('NISTP_DRAFT', None)      # compiled evaluation accepts two changes that the kernel refuses
x = lambda f: f'(X86.field "{f}")'
faults = {      # module: theorem, and pairs of a text and what takes its first place
  'Served/Fields': [('serves_mulx384', [('(field "mulx384")', '(field "avx2384")'), ('(Dumps.mulx384.paced v)', '(Dumps.words384.paced v)'), ('(Dumps.mulx384.paced v)', '(Dumps.mulx384.paced (v + 16))'), ('formatMulx384 i', 'Avx2.format384 i'),
        ('2 ^ 384', '2 ^ 383'), ('leaves_mulx384', 'leaves_avx2384'), ('digests_mulx384_passes', 'digests_ifma384_passes'), ('i ∈ Dumps.mulx384.numbers', 'i ∈ 15 :: Dumps.mulx384.numbers')]),
      ('serves_ifma521', [('v < 16', 'v < 17'), ('formatIfma521', 'formatAvx2521'), ('secret_ifma521_passes', 'secret_avx2521_passes')]),
      ('stepped_ifma384', [('.each [0, 1, 3]', '.each [0, 1, 2, 3]'), ('(state Dumps.ifma384)', '(state Dumps.mulx521)'), ('(inState Dumps.ifma384)', 'id'), ('builds_ifma384', 'builds_mulx384')]),
      ('signs_mulx384', [('pacesOf 2', 'List.range 64'), ('formatMulx384 2', 'formatMulx384 0'), ('secret_mulx384_passes', 'secret_avx2384_passes')]),
      ('entry_avx2384', [('"fastprun_avx2384"', '"fastprun_avx2521"'), ('"fastprun_avx2384"', '"fastprun_none"')])],
  'Served/A64': [('serves_sve384', [('field384s', 'field384'), ('Dumps.sve384 cpu', 'Dumps.neon384 cpu'), ('sve384 i', 'words384 i'), ('(aapcs dit)', '(aapcs 2)'), ('forCpu Dumps.sve384 cpu pace', 'inMode Dumps.sve384 cpu cpu pace'), ('serves384s', 'serves521s')]),
      ('serves_words384', [('machine field384w', 'machine field384'), ('words384 i', 'sve384 i')]), ('cleans_neon521', [('field521 ', 'field521s ')])],
  'RoutineA64/V2p384/Serves': [('serves', [('field384s', 'field384'), ('forCpu dump cpu pace', 'forCpu Dumps.sve384 cpu pace'), ('sve384 i', 'words384 i'), ('serves_sve384', 'serves_neon384'), ('[(0 : W), 1]', '[(0 : W), 2]')])],
  'Whole/A64': [('tuned_words384_65924', [('A64.field384w', 'A64.field384'), ('Tuned.dump 65924).consts', 'Tuned.dump 65796).consts'), ('Tuned.head 65924', 'Tuned.head 65796'), ('(Words384.Tuned.dump 65924) (2', '(Words384.Tuned.dump 65796) (2'),
        ('Applep384.serves', 'M2p384.serves'), ('Applep384.cleans', 'V2p384.cleans'), ('Small.words384 false', 'Small.neon384 false'), ('[0, 1]', '[0, 1, 2]')]),
      ('tuned_sve521_67588', [('N3p521.serves', 'V2p521.serves'), ('A64.field521s', 'A64.field521')]), ('tuned_neon521_65796', [('Tuned.head 65796', 'Tuned.head 65924'), ('serves_neon521', 'serves_sve521')])],
  'Text/Composed': [('free', [('Ifma384.free', 'Mulx384.free'), ('Avx2384.free', '[109, 119, 129, 139]'), ('Neon384.free', '[109, 119, 139]'), ('Sve521.free', '[109, 119, 129]')]),
      ('joined_mulx384', [(x('mulx384'), x('avx2384')), ('Mulx384.dump cpu', 'Words384.dump cpu'), ('Mulx384.dump cpu', 'Avx2384.dump cpu'), ('formatMulx384 false', 'format384 false'), ('formatMulx384 false', 'formatMulx384 true'), ('64 * 6', '64 * 5'),
        ('pacesOf', '(fun _ => List.range 32)'), ('X86.cleans_mulx384', 'X86.cleans_mulx521'), ('X86.serves_mulx384', 'X86.serves_avx2384'), ('sysV', '(A64.aapcs 0)')]),
      ('joined_ifma521', [('Ifma521.dump cpu', 'Avx2521.dump cpu'), ('X86.formatIfma521', 'X86.formatMulx521'), ('pacesOf', '(fun _ => pacesOf 2)')]),
      ('joined_ifma128384', [(x('ifma128384'), x('ifma384')), ('Ifma128384.dump cpu', 'Ifma384.dump cpu'), ('X86.signs_ifma128384', 'X86.signs_ifma384'), ('X86.digested_ifma128384', 'X86.digested_ifma384')]),
      ('joined_neon384', [('A64.field384)', 'A64.field384w)'), ('Neon384.dump cpu', 'Dumps.neon384'), ('[0, 1]', '[0, 1, 2]'), ('neon384 false', 'words384 false'), ('A64.serves_neon384', 'A64.serves_sve384')])],
  'Prep/Joins': [('joined_ifma384', [('Prep.paceOf cpu + 4', 'Prep.paceOf cpu + 2'), ('Prep.paceOf cpu,', 'Prep.paceOf cpu + 16,'), ('X86.state Dumps.ifma384', 'X86.state Dumps.mulx521'), ('Dumps.ifma384 i', 'Dumps.avx2384 i'),
        ('[0, 1, 3]', '[0, 1, 2, 3]'), ('fits3_ifma384', 'fits1_ifma384'), ('X86.stepped_ifma384', 'X86.stepped_mulx384'), ('X86.writerRun', 'A64.writerRun')]),
      ('joined_neon521', [('A64.field521)', 'A64.field521s)'), ('A64.state', '(X86.state Dumps.mulx521)'), ('A64.stepped_neon521', 'A64.stepped_sve521')])],
  'Init/Joins': [('joined_mulx521', [('X86.formatMulx521', 'format521'), ('Dumps.mulx521 false', 'Dumps.avx2521 false'), ('Prep.joined_mulx521', 'Prep.joined_avx2521')]), ('joined_sve384', [('A64.field384s', 'A64.field384')])],
  'Init/Whole': [('whole384', [('[0, 4]', '[1, 5]'), ('writer 2 0 0 none', 'writer 2 0 3 none'), ('clang 2 6 4 48', 'clang 2 6 3 48'), ('Text.Mulx384.head 2', 'Text.Mulx384.head 66'),
        ('(Mulx384.known 2)', '(Mulx384.known 2 + 1)'), (') 48 :=', ') 32 :='), ('Prep.joined_mulx384 hl 2 0', 'Prep.joined_mulx384 hl 2 1')]),
      ('whole_ifma', [('[2, 6]', '[0, 4]'), ('joined_ifma384 hl 163)', 'joined_ifma384 hl 3)')]), ('whole521', [('Neon521.init4', 'Mulx384.init2')])],
  'Aeneas/Join/ServedX86': [('served_mulx384', [('entry86 machine "mulx384"', 'entry86 machine "avx2384"'), ('machine .Mulx384', 'machine .Avx2384'), ('(stack86 cpu)', '(stack86 0)'), ('own_Mulx384By11n12', 'own_Avx2384By15n16'),
        ('fit_mulx384', 'fit_avx2384'), ('serves_mulx384', 'serves_avx2384'), ('higher_mulx384', 'higher_mulx521'), ('stepped_mulx384', 'stepped_ifma384')]),
      ('served_avx2384', [('entry86 machine "open384"', 'entry86 machine "avx2384"'), ('machine .Open384', 'machine .Avx2384'), ('opn : cpu.testBit 16', 'opn : cpu.testBit 17')]),
      ('own_Ifma521By10', [('0xa000c00', '0xa080c09'), ('By10k256', 'By10k257'), ('Own.of 257', 'Own.of 1')]),
      ('entries86', [('"fastprun_" ++', '"fastprun" ++'), ('∀ x ∈ kinds86', '∀ x ∈ ("mulx385", field.Kind.Mulx384) :: kinds86')])],
  'Aeneas/Join/ServedA64': [('served_words384', [('field384w', 'field384'), ('machine .Words384', 'machine .Neon384'), ('(stack64 cpu)', '(stack64 0)'), ('Applep384', 'M2p384'), ('41216', '32768'), ('serves_words384', 'serves_neon384')]),
      ('served_sve521', [('N3p521', 'V2p521'), ('field521s', 'field521')])],
  'Aeneas/Ways/Join/Mulx384': [('mulx384x3', [('entry86 machine "mulx384"', 'entry86 machine "avx2384"'), ('Dumps.mulx384x3.chosen', 'Dumps.mulx384x4.chosen'), ('(stack86 0)', '(stack86 0 - 16)'), ('tables_mulx384x3', 'tables_mulx384x4')])],
  'Aeneas/Ways/Join/Neon521': [('neon521x3', [('entry64 machine field521', 'entry64 machine field521s'), ('Dumps.neon521x3.chosen', 'Dumps.neon521x4.chosen'), ('(stack64 0)', '(stack64 0 - 16)'), ('method521_3', 'method521_4')])],
  'Aeneas/Join/Served': [('crate_x86', [('= 35', '= 39'), ('entry86 X86.machine x.1', 'entry86 X86.machine "mulx384"'), ('testBit 16 →', 'testBit 16 → x.1 ≠ "mulx521" →'), ('(stack86 cpu.val)', '(stack86 0)'), (' ∨ x.2 = .Open384 ∧ Chosen cpu .Avx2384', ' ∨ x.2 = .Open384 ∧ Chosen cpu .Mulx384'), ('served_avx2384 hl _ (e3', 'served_avx2384 hl _ (e4')]),
      ('crate_a64', [('= 2052', '= 2053'), ('abis', '[A64.aapcs 0]'), ('(stack64 cpu.val)', '(stack64 cpu.val - 16)')])],
  'Text/AnyJoined': [('joined_any_mulx384', [(x('mulx384'), x('avx2384')), ('(Mulx384.dump 2)', '(Avx2384.dump 34)'), ('(Mulx384.dump cpu)', '(Words384.dump cpu)'), ('formatMulx384 false', 'Avx2.format384 false'), ('pacesOf', '(fun _ => List.range 32)'), ('X86.serves_mulx384', 'X86.serves_avx2384')])],
  'Init/HandedSavedPlain': [('handed384_saved', [('[0, 4]', '[1, 5]'), ('writer 2 0 0 none', 'writer 2 0 3 none'), ('saved_mulx384', 'saved_ifma384')])],
  'Init/HandedSavedTuned': [('handed_tuned384_saved', [('[0, 4]', '[1, 5]'), ('clang 65538 6 4 48', 'clang 65538 7 5 0'), ('J.2', 'J.1'), ('65538) 0 0)', '65538) 1 0)')])],
  'Init/HandedTuned': [('handed_tuned384', [('[0, 4]', '[1, 5]'), ('anyWriter 0 0 35 2', 'anyWriter 0 3 35 2'), ('clang 65538 6 4 48', 'clang 65538 6 3 48'), ('maker 0 66083 65538', 'maker 0 66083 66050')]),
    ('handed_tuned_ifma', [('65601) 1 1)', '65601) 1 0)'), ('joined_ifma384_65601_1', 'joined_ifma384_65601_0')]), ('handed_tuned521', [('tuned_neon521_65924', 'tuned_neon521_65796')])],
  'Init/Handed': [('handed384', [('[0, 4]', '[1, 5]'), ('writer 2 0 0 none', 'writer 2 0 3 none'), ('clang 2 6 4 48', 'clang 2 6 3 48'), ('(Mulx384.known 2) 4', '(Mulx384.known 2) 5'), ('Prep.joined_mulx384 hl 2 0', 'Prep.joined_mulx384 hl 2 3'), ('Text.joined_mulx384', 'Text.joined_avx2384')]),
      ('handed521', [('A64.field521)', 'A64.field521s)'), ('Text.Neon521.head 4', 'Text.Neon521.head 12')])],
  'Across/Each/Mulx384': [('assembly_mulx384', [('entry86 "mulx384"', 'entry86 "avx2384"'), ('stack86', '(stack86 - 8)'), ('[sysV]', 'abis'), ('call86 "mulx384"', 'call86 "avx2384"'), ('formatMulx384', 'Avx2.format384'), ('Text.Mulx384.free', '[109, 129]'), ('leaves_mulx384', 'leaves_avx2384')])],
  'Across/Whole/Mulx384Clears': [('clears1_0', [('Text.Mulx384.free', '[109, 129]'), ('entry86 "mulx384"', 'entry86 "mulx521"'), ('"fastp_run_mulx384"', '"fastp_run_mulx521"'), ('(b : Blind (dump 2) place) ', '(b : True) '), ('workWords - ', 'workWords - 1 - ')])],
  'Across/Clang/Mulx384Whole': [('key_2_0_none', [('Calls env 2 [0]', 'Calls env 2 [3]'), ('.text 0', '.text 3')])],
  'Across/Clang/Ifma384Whole': [('key_3_0_none', [('writers_ifma384 hl 3', 'writers_ifma384 hl 67')])],
  'Extra/Joined/Mulx384': [('joined_mulx384', [(x('mulx384'), x('avx2384')), ('Mulx384.dump cpu', 'Avx2384.dump cpu'), ('formatMulx384 false', 'formatMulx384 true'), ('pacesOf (.further', '(fun _ => pacesOf 2) (.further'),
      ('(.further false)', '(.further true)'), ('(.further false)', '(.eights false)'), ('n ∈ strides', 'n ∈ 66 :: strides')])],
  'Across/Beyond/Mulx384': [('eights_mulx384', [('call86 "mulx384"', 'call86 "avx2384"'), ('(.eights false) env', '(.eights true) env'), ('n ∈ strides', 'n ∈ 66 :: strides')])],
  'Across/Fitting': [(None, [      # the whole module: a weaker premise stops crossed_on, a stronger one the witnesses
      (' ∧ Lies s\'.mem β (p.data.length + 6) x.n out\n', '\n'), ('Lies s\'.mem β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies', 'Lies'), ('(s\'.reg A.status).toNat % 2 ^ 32', '(s\'.reg A.status).toNat % 2'),
      ('Inside w (8 * memoryWords) k i ∨ Inside o x.n k i', 'True'), (' ∧ m\'.size = m.size ∧', ' ∧'), ('A ∈ As ∧ ∃ back', 'True ∧ ∃ back'), ('x.Fits (wipeRun D) free ∨ ∃ i ∈ reach D', 'False ∨ ∃ i ∈ reach D'),
      ('(p.data.length + 6) x.n out\n', '(p.data.length + 5) x.n out\n'), ('Inside w (8 * memoryWords) k i ∨ Inside o x.n k i', 'Inside w (8 * memoryWords) k i'), ('Returned p A stack β s s\' x.n →', 'True →')])],
  'Whole/X86': [('joined_mulx384_65538', [(x('mulx384'), x('avx2384')), ('Tuned.dump 65538', 'Tuned.dump 66050'), ('Wholes P384', 'Wholes P521'), ('false (X86', 'true (X86')]),
      ('joined_ifma384_65601_1', [('65601) 1 1)', '65601) 1 0)'), ('65601) 1 1)', '65601) 0 0)'), ('Tuned.dump 65601', 'Tuned.dump 66561')]), ('paced_ifma384_65601', [('[0, 1]', '[0]'), ('&&& 1', '&&& 257')])],
  'Whole/Sve384Ends': [('ends_sve384_67588', [('A64.field384s', 'A64.field384'), ('Tuned.dump 67588', 'Tuned.dump 329732'), ('case_of% Sve384.Tuned.any3_67588_5,', 'case_of% Sve384.Tuned.any3_329732_5,'), ('tuned_sve384_67588', 'tuned_sve384_329732')])],
  'Whole/Spare/Mulx384NoIfmaEnds': [('ends_mulx384_IFMA_65539', [(x('mulx384'), x('avx2384')), ('Tuned.dump 65538', 'Tuned.dump 66050'), ('case_of% Mulx384.Spare.any3_IFMA_65539_5,', 'case_of% Mulx384.Spare.any3_IFMA_66051_5,'), ('joined_mulx384_65538', 'joined_mulx384_66050')])],
  'Whole/Spare/Cases': [('spared_cover', [('2 ≤ built', '0 ≤ built'), ('∃ x ∈ spared s (built s wide cpu.testBit)', '∃ x ∈ (spared s (built s wide cpu.testBit)).tail'), ('"SVE"]', '"SVE", "MULX"]')])],
  'Aeneas/Extra/ServedX86': [('supplied_mulx384', [('entry86 machine "mulx384"', 'entry86 machine "avx2384"'), ('machine .Mulx384', 'machine .Avx2384'), ('(stack86 cpu)', '(stack86 0)'), ('more_mulx384', 'more_avx2384'), ('serves_extra_mulx384', 'serves_extra_avx2384')])],
  'Aeneas/Extra/ServedA64': [('supplied_words384', [('field384w', 'field384'), ('machine .Words384', 'machine .Neon384'), ('(stack64 cpu)', '(stack64 0)'), ('serves_extra_words384', 'serves_extra_neon384')])],
  'Aeneas/Extra/BareX86': [('bare_avx2521', [('entry86 machine "avx2521"', 'entry86 machine "mulx521"'), ('base521 .Avx2521', 'base521 .Mulx521'), ('(stack86 0)', '(stack86 0 - 16)')])],
  'Aeneas/Extra/BareA64': [('bare_neon521', [('field521', 'field521s'), ('base521 .Neon521', 'base521 .Sve521'), ('(stack64 0)', '(stack64 0 - 16)')])],
  'Aeneas/Extra/Served': [('further_x86', [('= 35', '= 39'), ('(stack86 cpu.val)', '(stack86 0)'), ('supplied_avx2384 hl _ (e3', 'supplied_avx2384 hl _ (e4')]), ('further_a64', [('= 2052', '= 2053'), ('abis', '[A64.aapcs 0]')])],
  'Aeneas/Extra/ServedWith': [('further_method_x86', [('= 35', '= 39'), ('bare_avx2384 hl _ (e3', 'bare_avx2384 hl _ (e4')]), ('further_method_a64', [('= 2052', '= 2053'), ('(stack64 0)', '(stack64 0 - 16)')])],
  'Aeneas/Join/AnyMore': [('more_x86', [('WorksFurtherIn 35#u32', 'WorksFurtherIn 39#u32'), ('(stack86 c)', '(stack86 c + 16)')]), ('more_a64', [('WorksWithIn 2052#u32', 'WorksWithIn 2053#u32'), ('k ≤ 10', 'k ≤ 11')])],
}
dumps = ' '.join(f'NistP.Small.Dumps.{f}{c}' for f in 'ifma ifma128 mulx avx2 neon sve'.split() for c in (384, 521)) + ' NistP.Small.Dumps.words384'      # told by their names (Served/JoinFaults)
closed = {'Aeneas/Extra/BareA64': 'Join.fitsMore field521 field521s', 'Aeneas/Extra/ServedA64': 'Join.fitsMore field384 field384s field384w', 'Aeneas/Extra/BareX86': 'X86.field Join.stack86 Join.fitsMore', 'Aeneas/Extra/ServedX86': 'X86.field Join.stack86 Join.stackOf Join.fitsMore', 'Whole/Spare/Mulx384NoIfmaEnds': 'X86.field', 'Whole/X86': 'X86.field', 'Whole/A64': 'A64.field384 A64.field384w A64.field521 A64.field521s', 'Whole/Sve384Ends': 'A64.field384 A64.field384s', 'Aeneas/Ways/Join/Mulx384': 'X86.field Dumps.mulx384m3 Dumps.mulx384m4', 'Served/A64': 'field384 field384s field384w field521 field521s', 'Init/Joins': 'X86.field', 'Prep/Joins': 'X86.field', 'Served/Fields': 'field', 'Aeneas/Join/ServedX86': 'X86.field Join.fit Join.stack86 Join.stackOf', 'Aeneas/Join/ServedA64': 'Join.fit field384 field384s field384w field521 field521s', 'Text/Composed': 'X86.field',
    'Text/AnyJoined': 'X86.field', 'Init/HandedSavedPlain': 'X86.field Text.Mulx384.head Mulx384.known', 'Init/HandedSavedTuned': 'X86.field Mulx384.known', 'Init/Handed': 'X86.field Text.Mulx384.head Text.Neon521.head Mulx384.known', 'Init/Whole': 'X86.field Text.Mulx384.head Text.Neon521.head Mulx384.known'}
def cases(m):
    t = open(f'NistP/Small/{m}.lean').read()
    if faults[m][0][0] is None:
        t = re.sub(r'(?s)theorem Foreign.picked.*?\n\n', '', t)      # it would refuse any change
        for k, (a, b) in enumerate([('', '')] + faults[m][0][1]):
            if a not in t: sys.exit(f'{m}: no {a}')
            yield m, 'all', k, a, b, re.sub(re.escape(a).replace('stack', r'\(?stack( x.prog x.n\))?'), lambda _: b, t, count=3)      # ForeignOn, ForeignBy and ForeignAt
        return
    head = t[:re.search(r'(?m)^(/--|theorem|def|omit|abbrev)', t).start()]
    head = re.sub(r'(?m)^import .*\n', '', head) + ''.join(l + '\n' for l in re.findall(r'(?m)^variable .*|^include .*', t) if l not in head)
    if '\nend\n' in t: head = re.sub(r'(?m)^(section|variable \[Routines\])\n', '', head)      # the joins stand behind the section
    for name, l in faults[m]:
        body = re.search(rf'(?ms)^(omit [^\n]*\n)?theorem {name}\b.*?(?=^\S|\Z)', t)[0]; first = body.index(name) + len(name)
        for k, (a, b) in enumerate([('', '')] + l):
            if a not in body[first:]: sys.exit(f'{m}: {a} is not in {name}')
            yield m, name, k, a, b, f'import NistP.Small.{m.replace("/", ".")}\n{head}set_option maxRecDepth 100000\n{"-- " * (name == "spared_cover")}attribute [local irreducible] {dumps} {closed.get(m, "") * (name != "free")}\n{body[:first]}_seeded{body[first:].replace(a, b, 1)}'
def run(case):
    m, name, k, a, b, text = case
    f = f'.lake/seeded-{m.replace("/", "-")}-{name}-{k}.lean'; open(f, 'w').write(text)
    r = subprocess.run(['timeout', '600', 'lake', 'lean', f], capture_output=True, text=True)
    e = re.findall(r':\d+:\d+: error[^:]*: (.*)', r.stdout)
    verdict = r.returncode == 1 and not all(re.search('timeout|recursion|[Uu]nknown (identifier|constant)|unexpected', y) for y in e)
    ok = verdict if a else r.returncode == 0
    print(m, name, f'{a.strip()} -> {b.strip()}:' if a else 'unchanged:', ('refused' if a else 'passes') if ok else 'ACCEPTED' if r.returncode == 0 else f'NO VERDICT {r.returncode} {e[:1]}'[:120], flush=True)
    return not ok
here = os.path.dirname(os.path.abspath(__file__))
kept = lambda m: os.path.exists('%s/%s.lean' % (here, m)) or not os.path.exists(here + '/omitted.txt')      # omit.py
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('J', 8))) as p: sys.exit(any(list(p.map(run, [c for m in sys.argv[1:] or filter(kept, faults) for c in cases(m)]))))
