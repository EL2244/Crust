# pieces.py run WORK B: writes the program RunB.lean, which runs Cut.lean on the circuit of the system B. It is run in WORK.
# pieces.py lay WORK [ring|any|tree]: lays the items that these runs wrote into modules KC*, with planted faults and the last theorems,
#   for the systems of the module form, for those on the ring digest, for those on unregistered keys or for those of the tree.
# pieces.py make WORK: writes a Makefile that builds all modules of WORK/gen and replays each through the kernel.
#   The variable REPLAY of the environment names Replay.lean of tools/lean.
# pieces.py lint WORK JOBS [ties]: runs check/lint.py on these modules, from the folder lean. It also refuses forms that could give a name
#   or a symbol of the last theorem another meaning: instances, attributes, types and names outside the namespaces Kernel.
#   The modules may import the modules Disk*, which dump.sh writes into another folder, and with the word ties those of lean/ties.
import sys, json, re, glob, os
from data import MODULE, RING, NEAR, ANY, JOIN, WRAP, OUTER, names
X = {16: 'c8, 0, 1, 216, 20, 19, 4', 20: 'c8, 0, 4, 232, 22, 21, 4', 24: 'c10, 0, 1, 216, 20, 19, 4',
     28: 'c10, 0, 4, 232, 22, 21, 4', 48: 'c12, 2, 1, 220, 21, 19, 4', 52: 'c12, 2, 4, 232, 22, 21, 4',
     17: 'ring8, 0, 1, 212, 20, 18, 4', 21: 'ring8, 0, 4, 232, 22, 21, 4', 113: 'ring10, 0, 1, 216, 20, 19, 4',
     117: 'ring10, 0, 4, 232, 22, 21, 4', 25: 'ring12, 2, 1, 220, 21, 19, 4', 121: 'ring12, 2, 4, 232, 22, 21, 4',
     61: 'high8, 0, 1, 212, 20, 18, 4', 93: 'high10, 0, 1, 216, 20, 19, 4',
     109: 'c6, 1, 216, 20, 19, 4', 13: 'c8, 1, 216, 20, 19, 4', 29: 'c8, 4, 232, 22, 21, 4', 141: 'c10, 1, 220, 21, 19, 4',
     169: 'c10, 4, 232, 22, 21, 4'}
TREE = JOIN + WRAP + OUTER; T = 'Aggregate.Tree.Rec'  # the size class of each circuit of the tree, and its program with the last arguments
for c in TREE: X[c] = ['8, 8', '10, 10', '14, 10'][JOIN.index(c) if c in JOIN else WRAP.index(c) if c in WRAP else OUTER.index(c) // 3]
whole = lambda c: ('Join', '') if c in JOIN else ('Wrap', '') if c in WRAP else ('Outer', ' %d' % 2 ** (OUTER.index(c) % 3))
F = 'Aggregate.Iop.Fidelity'; K = F + '.Kernel'; M = 'Aggregate.Iop.Mod.Fidelity'; P = 'Aggregate.Kernel.Proof.'
circuit = lambda c: '⟨%s⟩' % X[c] if c in TREE else '⟨%s.All.moved Pins.%s⟩' % (M, X[c]) if c in MODULE else '⟨%s.%s⟩' % ('Pins.Any' if c in ANY else names(c)[1], X[c])
kind = lambda c: 'All.Any.Circuit' if c in ANY else T + '.Size' if c in TREE else 'All.Circuit'
fast = lambda c: P + ('Fast.ModRecorder' if c in MODULE else 'Fast.AnyRecorder' if c in ANY else 'Fast.TreeRecorder' if c in TREE else 'Fast.RingRecorder')
mode, work = sys.argv[1:3]
def write(mod, imports, doc, ns, body):
    open('%s/gen/%s.lean' % (work, mod), 'w').write(''.join('import %s\n' % i for i in imports) + '\n/-! %s -/\n\nset_option Elab.async false\n'
        'set_option maxRecDepth 100000\nset_option linter.unusedVariables false\n\nopen %s %s\n\nnamespace %s\n\nnoncomputable section\n\n%s\n\nend\n\nend %s\n'
        % (doc, F, K, K + ns, '\n'.join(body), K + ns))
def cut(xs, cost, cap):
    r, cur, s = [], [], ()
    for x in xs:
        c = cost(x)
        if cur and any(a + b > m for a, b, m in zip(s, c, cap)): r.append(cur); cur = []
        s = tuple(a + b for a, b in zip(s, c)) if cur else c
        cur.append(x)
    return r + [cur]
def faults(c, items, last):
    # Single pieces meet data with one fault, and the flag is set. The piece for rewritten meets data with no fault.
    defs = {re.match(r'(?:@\[reducible\] )?def (\w+)', x['t']).group(1): x['t'] for x in items if x['k'] == 'def'}
    state = lambda n: [int(v.rstrip(')')) for v in defs[n].split()[-6:]]
    def used(p):
        r = []
        for n in re.findall(r'\bF\d+\b', defs[p].split(':=', 1)[1]): r += [m for m in used(n) + [n] if m not in r]
        return r
    ms = [(x['e'], re.match(r'theorem t\d+ : Ev @(p\d+) @(c\d+) \S+ @(c\d+) :=', x['t'])) for x in items if x['k'] == 'piece']
    ps = sorted((e, m[1], m[2], state(m[2]), state(m[3])) for e, m in ms if m and '@stt E ' in defs[m[2]]); o = []
    other = c + 100 if c in JOIN else c - 100 if c in WRAP else 0  # a join meets the terms of the wrap in its list, and the wrap those of the join
    if other: o.append('def otherTable (D : Dat) (_ : Nat) : Dat := { D with terms := MD%d.dat.terms }' % other)
    for k, (name, i) in enumerate([('rowMoved', 0), ('groupMoved', 1), ('linMoved', 2), ('wireMoved', 3), ('callOutside', 4), ('andMoved', 5),
                                   ('pairDropped', 2), ('coefChanged', 0), ('rewritten', 0)] + [('otherTable', 0)] * (other > 0)):
        e, p, s, a, b = next(z for z in ps if z[4][i] > z[3][i] and z[0] > 40)
        text = '\n'.join(defs[n] for n in used(p) + [p]).replace('def ' + p, 'def f%d' % k)
        o += ['@[reducible] def K%d : Ck Q := (Dat.chkK (%s MD%d.dat %d) nmul).ck' % (k, name, c, a[i]),
              re.sub(r'\b(F\d+)\b', r'\1x%d' % k, re.sub(r'\biK\b', 'K%d' % k, text)),
              'theorem %s : (f%d %s).2.bad = %s := by decide +kernel' % (name + '_test', k, s, 'false' if name == 'rewritten' else 'true')]
    if c in ANY:  # The first piece that names the salt runs with one bit of the salt changed, once for each word.
        p, s = next((m[1], m[2]) for _, m in ms if m and 'builtSalt' in defs[m[1]])
        o += [defs[p].replace('def ' + p, 'def salted (ts : List Nat)').replace('builtSalt', 'ts'),
              'theorem saltChanged_test : (List.range 7).all (fun i => (salted (builtSalt.set i (builtSalt.getD i 0 ^^^ 1)) %s).2.bad) = true := by decide +kernel' % s]
    write('KC%dF' % c, [last, P + 'Faults'] + ['KD%d' % other] * (other > 0), 'Planted faults', '.MC%d' % c, o)
def lay(c):
    items = [json.loads(l) for l in open('%s/%d.jsonl' % (work, c))]; base = 'KC%d' % c; ns = '.MC%d' % c
    end, value = re.search(r'^end (\w+) .* value (.*)$', open('%s/%d.log' % (work, c)).read(), re.M | re.S).groups(); value = value.split('\n')[0]
    size = lambda x: len(x['t'].encode()); of = lambda k: [x for x in items if x['k'] == k]; text = lambda xs: [x['t'] for x in xs]
    write(base + 'H', [P + 'Pieces', fast(c), P + 'RowsFast', 'KD%d' % c] + [P + 'AnyLiterals'] * (c in ANY) + [P + 'TreeLiterals'] * (c in TREE), 'The circuit, and the tests that read its data', ns,
          ['def X : %s := %s' % (kind(c), circuit(c)), '@[reducible] def iK : Ck Q := (Dat.chkK MD%d.dat nmul).ck' % c])
    last = base + 'H'
    for i, part in enumerate(cut(of('def'), lambda x: (size(x),), (90000,))):
        write('%sD%d' % (base, i), [last], 'Programs, values and states', ns, text(part)); last = '%sD%d' % (base, i)
    faults(c, items, last); ps = []
    for i, part in enumerate(cut(of('piece'), lambda x: (size(x), 0.1 + x['e'] * 0.00015 + x['h'] * 0.00006), (90000, 60))):
        ps.append('%sP%d' % (base, i)); write(ps[-1], [last], 'Pieces, tested by the kernel', ns, text(part))
    for i, part in enumerate(cut(of('node'), lambda x: (size(x),), (90000,))):
        write('%sN%d' % (base, i), ps, 'The pieces joined', ns, text(part)); ps = ['%sN%d' % (base, i)]
    if c in WRAP:
        write(base + 'S', [P + 'TreeJoin'] + ps, 'Short inputs', ns, ['theorem ok : wrapOk %s = true := by decide +kernel' % value])
        return write(base, ['KD%dOk' % c, base + 'S'], 'The tests on rows and on sizes', ns, [
            'theorem ran : Stands MD%d.dat (%s.wholeWrap ops Q.limb ⟨%s⟩ {}).2 ∧ %s.small ⟨%s⟩ = true :=' % (c, T, X[c], T, X[c]),
            '  wrap_of_run MD%d.ok %s ok' % (c, end)])
    if c in TREE:
        return write(base, [P + 'TreeJoin', 'KD%dOk' % c] + ps, 'The test on rows', ns, [
            'theorem ran : Stands MD%d.dat (%s.whole%s ops ⟨%s⟩%s {}).2 :=' % (c, T, whole(c)[0], X[c], whole(c)[1]),
            '  %s_of_run MD%d.ok %s' % (whole(c)[0].lower(), c, end)])
    rec = names(c)[1]; both = ' ∧\n    '.join('(Stands MD%d.dat (%s.recording ops Q.limb %d) ∧ %s.small %d = true)' % (c, rec, b, rec, b) for b in (c, c + 2))
    if c in NEAR:
        write(base + 'S', [P + 'RingJoin'] + ps, 'Short inputs', ns, ['theorem ok : nearOk %s = true := by decide +kernel' % value])
        return write(base, ['KD%dOk' % c, base + 'S'], 'The tests on rows and on sizes', ns, ['theorem ran : %s :=' % both,
            '  ⟨near_of_run MD%d.ok rfl %s ok, near_of_run MD%d.ok rfl %s ok⟩' % (c, end, c, end)])
    if c in ANY: both = ' ∧\n    '.join('(Stands MD%d.dat (All.Any.recording ops Q.limb builtSalt %d) ∧ Built.Any.small builtSalt %d = true)' % (c, b, b) for b in (c, c + 2))
    for i in range(4):
        write('%sS%d' % (base, i), [P + ('AnyJoin' if c in ANY else 'Run')] + ps, 'Short inputs', ns,
              ['theorem ok%d : %s (%s).1 %d = true := by decide +kernel' % (i, 'anyAt' if c in ANY else 'okAt', value, i)])
    if c in RING + ANY:
        join, lemma = ('AnyJoin', 'any_of_run') if c in ANY else ('RingJoin', 'ring_of_run')
        return write(base, [P + join, 'KD%dOk' % c] + ['%sS%d' % (base, i) for i in range(4)], 'The tests on rows and on sizes', ns, [
            'theorem ran : %s :=' % both,
            '  have f : (Built.shortLog (%s).2 && Nat.ble (%s).1.length 4) = true := by decide +kernel' % (value, value),
            '  ⟨%s MD%d.ok rfl %s f ok0 ok1 ok2 ok3, %s MD%d.ok rfl %s f ok0 ok1 ok2 ok3⟩' % (lemma, c, end, lemma, c, end)])
    write(base, ['KD%dOk' % c] + ['%sS%d' % (base, i) for i in range(4)], 'The tests on rows and on sizes', ns, [
        'theorem tied : Tied MD%d.dat %d ∧ Tied MD%d.dat %d :=' % (c, c, c, c + 2),
        '  ⟨tied_of_run MD%d.ok MD%d.lay.1 (run_end rfl %s), tied_of_run MD%d.ok MD%d.lay.2 (run_end rfl %s)⟩' % (c, c, end, c, c, end),
        'theorem small : %s.Built.small %d = true ∧ %s.Built.small %d = true :=' % (M, c, M, c + 2),
        '  have f : (Built.shortLog (%s).2 && Nat.ble (%s).1.length 4) = true := by decide +kernel' % (value, value),
        '  ⟨small_of_run rfl %s f ok0 ok1 ok2 ok3, small_of_run rfl %s f ok0 ok1 ok2 ok3⟩' % (end, end)])
if mode == 'run':
    c = int(sys.argv[3]); q = chr(96)
    form, rows = ('Mod.All', 'outerRows') if c in MODULE else ('Ring', 'outerRows') if c in RING else ('Near', 'Near.root')
    top, salt = 'Top', ''
    if c in ANY: form, rows, top, salt = 'All.Any', 'Any.outerRows', 'Top.Any', 'builtSalt '
    call = f'{form}.whole Q iA iM Cut.iK fops flimb {salt}MC{c}.X'
    nodes = (form + '.whole', rows, form + '.verify', top + '.verify', top + '.run', top + '.steps')
    if c in TREE:
        n, k = whole(c); call = f'Rules.whole{n} Q iA iM Cut.iK fops {"flimb " * (c in WRAP)}MC{c}.X{k}'
        nodes = ('Rules.whole' + n, 'Rules.%sCircuit' % n.lower()) + (nodes[2:] if c in WRAP else ('Rules.child', 'Core.core', 'Core.body'))
    open('%s/Run%d.lean' % (work, c), 'w').write(f'''import {'PrintAny' if c in ANY else 'PrintTree' if c in TREE else 'Cut'}
import {fast(c)}
open Lean Meta Elab {F} {K}
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option compiler.extract_closed false
def {K}.MC{c}.X : {kind(c)} := {circuit(c)}
run_cmd Command.liftTermElabM do
  Cut.keepClear.set {'true' if c in NEAR + WRAP else 'false'}
  let e ← Term.elabTermAndSynthesize (← {q}(@Fast.{call})) none
  Cut.run {{ ns := {q}{K}.MC{c}, B := (32000, 70000), thr := 1500, ren := [({q}{q}Cut.iK, "iK")], file := "{c}.jsonl", always := [{
    ", ".join(q + q + "Fast." + n for n in nodes)}]{
    f", whole := [{q + q}Fast.eqWires]" if c in ANY else f", whole := [{q + q}Fast.Rules.union, {q + q}Fast.Rules.copied, {q + q}Fast.Rules.sameSalt]" if c in TREE else ""} }} e
''')
if mode == 'lay':
    systems = RING + NEAR if sys.argv[3:] == ['ring'] else ANY if sys.argv[3:] == ['any'] else TREE if sys.argv[3:] == ['tree'] else MODULE
    for c in systems: lay(c)
    pick = lambda f: ' '.join('if b / 4 = %d then %s else' % (c // 4, f % c) for c in systems[:-1]) + ' ' + f % systems[-1]
    cases = lambda unfold, cs: ['  simp only [%s, List.mem_cons, List.not_mem_nil, or_false] at hb' % unfold, '  rcases hb with ' + ' | '.join(['rfl'] * 2 * len(cs)),
        '  exacts [%s]' % ', '.join('⟨MC%d.ran.%d, MB%d.agrees.%d⟩' % (c, i, c, i) for c in cs for i in (1, 2))]
    files = ['KF%dP' % c for c in systems] + ['KF%dL' % c for c in systems if c not in WRAP] + [P + 'Lists']
    same = lambda unfold, cs: ['(fun b hb => by'] + cases(unfold, cs)[:2] + ['  exacts [%s])' % ', '.join('⟨MF%d.list, MF%d.placement⟩' % (c, c) for c in cs for i in (1, 2))]
    dumped = lambda claim, *proof: ['theorem dumped : Disk.dump.Passes%s :=' % claim] + ['  ' + x for x in proof]
    flat = ', List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append'
if mode == 'lay' and systems == TREE:
    pick = lambda f, cs: ' '.join('if b = %d then %s else' % (c, f % c) for c in cs[:-1]) + ' ' + f % cs[-1]
    cases = lambda h, unfold, xs: ['  · simp only [%s.%s, List.mem_cons, List.not_mem_nil, or_false] at %s' % (T, unfold, h),
        '    rcases %s with %s' % (h, ' | '.join(['rfl'] * len(xs))), '    exacts [%s]' % ', '.join(xs)]
    write('KPassed', ['KC%d' % c for c in TREE] + ['KB%d' % c for c in JOIN + OUTER] + ['KSAll'] + files, 'The tests pass on the 12 lists', '', [
        'def file (b : Nat) : List UInt8 := ' + pick('MB%d.file', JOIN + OUTER), 'def dat (b : Nat) : Dat := ' + pick('MD%d.dat', TREE),
        'theorem tested : Aggregate.Tree.Files.Tested',
        '    ⟨fun c => file (300 + c.lc), fun c k => (dat (300 + 100 * k + c.lc)).cert, file, fun b => (dat b).cert⟩ := by',
        '  refine tree_tested_of MSD.tested (fun c hc => ?_) fun o ho => ?_',
        *cases('hc', 'sizes', ['⟨MC%d.ran, MC%d.ran, MB%d.agrees⟩' % (j, w, j) for j, w in zip(JOIN, WRAP)]),
        *cases('ho', 'outers', ['⟨MC%d.ran, MB%d.agrees⟩' % (c, c) for c in OUTER]),
        *dumped('Tree', 'by'), '  refine Files.tree_of (file := file) (P := fun b => (dat b).cert) tested (fun c hc => ?_) fun o ho => ?_',
        *cases('hc', 'sizes', ['⟨MF%d.list, MF%d.placement, MF%d.placement⟩' % (j, j, w) for j, w in zip(JOIN, WRAP)]),
        *cases('ho', 'outers', ['⟨MF%d.list, MF%d.placement⟩' % (c, c) for c in OUTER])])
elif mode == 'lay' and systems == ANY:
    write('KPassed', ['K%s%d' % (a, c) for c in systems for a in 'CB'] + ['KSAll'] + files, 'The three tests pass on the five lists', '', [
        'def file (b : Nat) : List UInt8 := ' + pick('MB%d.file'), 'def dat (b : Nat) : Dat := ' + pick('MD%d.dat'),
        'theorem premises (key) (keys : Set.InjOn (Aggregate.Unregistered.names key) {b | b ∈ Pinned.Any.bytes}) :',
        '    Aggregate.Unregistered.Premises builtSalt key file fun b => (dat b).cert := by',
        '  refine any_premises_of MSD.tested (fun b hb => ?_) key keys',
        *cases('Pinned.Any.bytes, All.Any.bytes' + flat, ANY),
        *dumped('Unregistered', 'Files.any_of premises', *same('Pinned.Any.bytes, All.Any.bytes' + flat, ANY))])
elif mode == 'lay' and systems != MODULE:
    write('KPassed', ['K%s%d' % (a, c) for c in systems for a in 'CB'] + ['KSAll'] + files, 'The three tests pass on the eight lists', '', [
        'def file (b : Nat) : List UInt8 := ' + pick('MB%d.file'), 'def dat (b : Nat) : Dat := ' + pick('MD%d.dat'),
        'theorem passed : Aggregate.RingForm.Pinned.Passed file fun b => (dat b).cert := by', '  refine ring_passed_of MSD.tested fun b hb => ?_',
        *cases('Aggregate.RingForm.Rec.bytes, All.ringBytes' + flat, RING),
        'theorem premises (F : Aggregate.High.Fixed) (keys : Set.InjOn (Aggregate.High.names F) {b | b ∈ Aggregate.High.bytes}) :',
        '    Aggregate.High.Premises F file fun b => (dat b).cert := by', '  refine near_premises_of MSD.tested (fun b hb => ?_) F keys',
        *cases('Aggregate.High.bytes', NEAR),
        *dumped('Ring', 'Files.ring_of passed', *same('Aggregate.RingForm.Rec.bytes, All.ringBytes' + flat, RING), 'premises', *same('Aggregate.High.bytes', NEAR))])
elif mode == 'lay':
    write('KPassed', ['K%s%d' % (a, c) for c in MODULE for a in 'CB'] + ['KSAll', P + 'Join'] + files, 'The three tests pass on the six lists', '', [
        'def file (b : Nat) : List UInt8 := ' + pick('MB%d.file'), 'def dat (b : Nat) : Dat := ' + pick('MD%d.dat'),
        'theorem passed : %s.End.Passed file fun b => (dat b).cert := by' % M, '  refine passed_of MSD.tested fun b hb => ?_',
        '  simp only [%s.End.bytes, %s.All.pairs, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,' % (M, M),
        '    List.mem_cons, List.not_mem_nil, or_false] at hb', '  rcases hb with ' + ' | '.join(['rfl'] * 12),
        '  exacts [%s]' % ', '.join('⟨MC%d.tied.%d, MC%d.small.%d, MB%d.agrees.%d⟩' % (c, i, c, i, c, i) for c in MODULE for i in (1, 2)),
        *dumped('Module', 'Files.module_of passed', *same('%s.End.bytes, %s.All.pairs' % (M, M) + flat, MODULE))])
if mode == 'make':
    mods = sorted(os.path.basename(f)[:-5] for f in glob.glob(glob.escape(work) + '/gen/*.lean')); o = ['all: KPassed.olean ' + ' '.join(m + '.replayed' for m in mods)]
    for m in mods:
        imports = [i for i in re.findall(r'^import (\S+)', open('%s/gen/%s.lean' % (work, m)).read(), re.M) if i in mods]
        o += ['%s.olean: %s\n\tlean -j1 -o $@ %s.lean' % (m, ' '.join(i + '.olean' for i in imports), m),
              '%s.replayed: %s.olean\n\techo load %s | lean -j1 --run "$$REPLAY" && echo replayed > $@' % (m, m, m)]
    open(work + '/gen/Makefile', 'w').write('.DELETE_ON_ERROR:\n' + '\n'.join(o) + '\n')
if mode == 'lint':
    sys.path.insert(0, 'check'); import lint
    from multiprocessing import get_context  # a process that is not forked would run this file again
    mods = {os.path.basename(f)[:-5]: f for f in glob.glob(glob.escape(work) + '/gen/*.lean')} or sys.exit('lint: no module')
    FORMS = re.compile(r"(?<![\w.'])(instance|attribute|class|structure|inductive|deriving|export|variable|mutual|alias|irreducible_def)(?![\w'])|@\[(?!reducible\])|\b(def|theorem|lemma|abbrev)\s+_root_")
    def both(m, text):
        code = lint.lex(text, False)[0]; ns = re.findall(r"(?<![\w.'])namespace\s+(\S+)", code); r = lint.lint(m, text)
        named = re.findall(r"(?<![\w.'])(?:end|section)\s*[ ](\S+)", code)  # a name may follow on an indented line
        inside = len(ns) == 1 and (ns[0] + '.').startswith((K + '.', 'Aggregate.Honest.Kernel.')) and named == ns and code.split()[-2:] == ['end', ns[0]]
        before = re.search(r"\b(def|theorem|lemma|abbrev)\b", code.split('namespace', 1)[0])
        return r[0], list(r[1]) + [m + ': ' + x.group(0) for x in FORMS.finditer(code)] + ([] if inside and not before else [m + ': outside the namespace'])
    with get_context('fork').Pool(int(sys.argv[3])) as pool: found = pool.starmap(both, [(m, lint.source(f)) for m, f in mods.items()])
    bad = [p for _, ps in found for p in ps if p.replace('import: root not allowed: ', '') not in mods and not re.fullmatch(r'import: root not allowed: Disk((trw|place)\d+)?', p)]
    if sys.argv[4:] == ['ties']: bad = [p for p in bad if not p.endswith(' lies in ties/, which this project does not build')]
    print('lint: %d modules, %d problems' % (len(found), len(bad)), *bad[:9], sep='\n'); sys.exit(bad != [])
