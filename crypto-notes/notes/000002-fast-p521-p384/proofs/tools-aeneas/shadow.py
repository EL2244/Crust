#!/usr/bin/env python3
"""Writes NistP/Small/Aeneas/Writers/Shadow.lean from Fastp/Funs.lean: the writers on numbers, each with its lemma.  Not trusted."""
import re
src = re.sub(r'\bover\b', 'above', open('Fastp/Funs.lean').read())  # a token in Mathlib
src = re.sub(r':= do (.*)((?:\n {20,}.*)*)', lambda m: ':= do\n  ' + m[1] + re.sub(r'\n +', '\n  ', m[2]), src)
defs = {m[1]: m[0] for m in re.finditer(r'def\s+(\S+)\n?.*?(?=\n\n)', src, re.S)}
hand = {'comb.run': 'run', 'comb.Program.word': 'word', 'comb.Program.flush': 'flush', 'comb.Program.take': 'take', 'curve.Program.save': 'save',
        'core.num.Usize.div_ceil': 'divCeil', 'field.Field.routed': 'routed', 'field.Field.divides': 'divides',
        'chains.STEPS': 'steps', 'windows.Windows.number': 'number', 'modulus.add': 'addW', 'modulus.sub': 'subW', 'modulus.reduce': 'reduceW', 'modulus.mul': 'mulW', 'modulus.put': 'putW'}
types = {'machine.Run': 'Run', 'comb.Shape': 'Shape', 'comb.Program': 'Program', 'field.Field': 'Field', 'machine.Memory': 'Unit', 'comb.Frame': 'ℕ', 'routines.Routine': 'Routine', 'comb.Parameters': 'Parameters', 'windows.Windows': 'Windows'}
bound = {'comb.Program.levels_loop': 'n + 1'}
value, order = {}, []
def visit(n):
    if n in order or n in hand: return
    for c in re.findall(r'[a-z]+(?:\.\w+)+', defs[n].split(':=', 1)[1]):
        if c in defs and c != n and 'Insts' not in c and c not in ('field.Field.table', 'modulus.array'): visit(c)
    order.append(n)
visit('curve.Program.write_programs')
def constant(n):
    env = {}
    ev = lambda e: eval(re.sub(r'[\w.]+', lambda m: str(env.get(m[0], value.get(m[0], m[0]))), re.sub(r'#u\w+', '', e).replace('/', '//')))
    for l in defs[n].split(':=', 1)[1].replace('do', '').strip().split('\n'):
        m = re.match(r'\s*let (\w+) ← (.*)', l)
        if m: env[m[1]] = ev(m[2])
        else: return ev(l)
def shadow(n, t):
    q = set(re.findall(r'let (\w+) ← lift \(UScalar.cast .U64', t))
    A = r'([\w.«»#]+)'
    if n.endswith('constants_loop0.body'): t = re.sub(r'(\w+) <<< 63#i32', r'num (\1 * 2 ^ 63 % 2 ^ 64)', t)
    if n.endswith('Windows.constants'): t = t.replace('Slice Std.U64', 'List ℕ')
    t = re.sub(r'modulus.array 9#usize \S+ \S+\s+\S+closure.Insts\S+\s+(\w+)', r'Shadow.first \1', t)
    t = re.sub(r'modulus.array 9#usize \S+ \S+\s+\S+closure_1.Insts\S+\s+(\w+)', r'ok (\1.map (· / 2))', t)
    t = re.sub(r'modulus.array 4#usize \S+ \S+\s+\S+play.closure.Insts\S+\s+(\w+)', r'ok \1', t)
    t = re.sub(r'core.array.Array.index \(.*?\)\) (\S+)\s+\{ start := (\w+) \}', r'Shadow.tail \1 \2', t, flags=re.S)
    t = re.sub(r'let \w+ ← lift \(Array.to_slice (\w+)\)\n +(let \w+ ← )core.slice.SliceArray.as_flattened \w+', r'\2Shadow.flat \1', t)
    t = re.sub(r'lift \(IScalar.hcast .Usize (\w+)\)', r'Shadow.nat \1', t).replace('core.num.I32.unsigned_abs', 'Shadow.size').replace('core.num.U32.ilog2', 'Shadow.log')
    for op, f in [(r'\+', 'add'), ('-', 'sub'), (r'\*', 'mul'), ('/', 'div'), ('%', 'rem'), ('>>>', 'shr')]:
        t = re.sub(r'(← |^ +|:= |else |then )' + A + ' ' + op + ' ' + A + '$', r'\1Shadow.%s \2 \3' % f, t, flags=re.M)
    t = re.sub(A + ' <<< ' + A, lambda m: 'Shadow.' + (('shlQ' if '#i32' in m[2] else 'shlW') if m[1] in q or '#u64' in m[1] else 'shlI' if '#i32' in m[2] else 'shl') + ' %s %s' % (m[1], m[2]), t)
    t = re.sub(r'lift \(UScalar.cast .U64 (\S+)\)', r'num \1', t)
    t = re.sub(r'lift \(UScalar.cast .Usize (\S+)\)', r'below 4294967296 \1', t)
    t = re.sub(r'lift \(UScalar.cast_fromBool .U\w+ (.+)\)', r'num (Bool.toNat \1)', t)
    t = re.sub(r'lift \(core.num.Usize.saturating_sub (\S+) (\S+)\)', r'num (\1 - \2)', t)
    t = re.sub(r'let (\w+) ← lift \(~~~ (\d+)#usize\)\n( +let \S+ ← )lift \((\w+) &&& \1\)', lambda m: '%snum (%s / %d * %d)' % (m[3].lstrip(), m[4], int(m[2]) + 1, int(m[2]) + 1), t)
    t = re.sub(r'field.Kind.Insts.CoreCmpPartialEqKind.eq\s+(\S+).kind\s+field.Kind.Avx2384', r'Shadow.opens \1', t)
    t = re.sub(r'lift \(Array.to_slice_mut .*', 'ok ((), ())', t).replace('lift (', 'num (')
    t = re.sub(r'core.cmp.Ord.min.trait_default core.cmp.OrdUsize (\S+) (\S+)', r'num (min \1 \2)', t)
    t = t.replace('core.iter.range.IteratorRange.next core.iter.range.StepUsize', 'Shadow.next').replace('core.iter.range.IteratorRange.next core.iter.range.StepI32', 'nextI').replace('core.iter.range.IteratorRange.next core.iter.range.StepU32', 'Shadow.next')
    t = re.sub(r'modulus.array (\S+).*?TupleUsizeRun', r'elems \1', t, flags=re.S)
    t = re.sub(r'Array.make \d+#usize ', '', t).replace('Array.repeat', 'List.replicate').replace('Array.index_usize', 'Shadow.index').replace('Array.update', 'update')
    t = re.sub(r'Array\s+([\w.]+)\s+(\d+#usize|K)', r'List \1', t).replace('{K : Std.Usize}', '').replace(' K ', ' n.length ')
    t = re.sub(r'Array \((List \S+)\) \d+#usize', r'List (\1)', t)
    t = re.sub(r'Slice\s+Std.U64', 'Unit', t).replace('core.ops.range.', '').replace('Result', 'M')
    t = re.sub(r'Std.(Usize|U64|U32)', 'ℕ', t).replace('Std.I32', 'ℤ')
    t = re.sub(r'(\d+)#u\w+', r'\1', t); t = re.sub(r'(\d+)#i32', r'(\1 : ℤ)', t)
    for a, b in list(hand.items()) + list(types.items()): t = re.sub(r'(?<![\w.])' + re.escape(a) + r'(?![\w.])', b if b in ('ℕ', 'Unit') else 'Shadow.' + b, t)
    t = re.sub(r'let \(s1, index_mut_back\) ←.*?\}\n *', '', t, flags=re.S)
    t = re.sub(r'let s2 ← field.Field.table.*\n.*', 'let u ← Shadow.table r r1 [i, index, i1, s.secret.toNat]\n  ok u', t)
    return re.sub(r'(loop\n.*\))\n    (\(.*\))$', lambda m: '%s\n    (%s) %s' % (m[1], bound.get(n, 'iter.end.toNat + 1' if 'Range ℤ' in t else 'iter.end + 1'), m[2]), t, flags=re.S)
out, pure = [], []
for n in order:
    t = defs[n]; sig = t.split(':=', 1)[0]
    if re.match(r'def \S+\s*: (Result )?Std.U', t):
        value[n] = v = constant(n)
        if 'Result' in sig: out.append(f'{shadow(n, t.replace(n, n + ".steps", 1))}\ndef {n} : M ℕ := ok {v}\nunseal M in\ntheorem {n}.sim : Sim E w fastp.{n} {n} fun _ => w :=\n  .use (x := {n}.steps) (by unfold fastp.{n} {n}.steps; sim) rfl fun _ => rfl')
        else: out.append(f'def {n} : ℕ := {v}'); pure.append(n)
        continue
    if n.endswith('ONCE_PLACE') or n.endswith('CHAINS'):
        out.append(shadow(n, t)); continue
    bs = re.findall(r'[({]([\w«»]+) : ([^)}]*)[)}]', sig.rsplit(':\n', 1)[0] if ':\n' in sig else sig.rsplit(' :', 1)[0])
    names = [b[0] for b in bs if b[0] != 'K']
    binders = ' '.join(('{%s : %s}' if a == 'K' else '(%s : %s)') % (a, re.sub(r'\s+', ' ', b).replace('Array', 'Std.Array')) for a, b in bs)
    has = lambda x: x in names
    pm = 'self.m, self.field' if ('self', 'comb.Program') in bs and 'Program.at' not in n else ', '.join(a for t in ('machine.Memory', 'field.Field') for a, b in bs if b == t) if any(b == 'machine.Memory' for a, b in bs) else None
    w = '⟨%s, %s, %s⟩' % (pm, 'tables.val' if has('tables') else 't₀', 'words.val' if has('words') else 'd₀') if pm else 'w'
    md = 'true' if has('words') else 'false'
    post = f'(upd {md} {w})' if pm else 'fun _ => w'
    args = ' '.join(f'((nl {a}.val).take 10)' if (n, a) == ('windows.Windows.constants', 'n') else f'(abs {a})' for a in names)
    claim = lambda f: f'Sim E {w} (fastp.{n} {" ".join(names)}) ({f} {args}) {post}'
    s = shadow(n, t)
    proof = f'unfold fastp.{n} {n}; sim'
    if n == 'comb.Field.write_entry': proof += '''
  refine .peel (comb.Field.entries.sim _ _ _) fun _ e => ?_
  exact table.sim (g := .ok) _ _ _ _ _ _ _ (fun _ _ q => by simp only [q, e, bind_tc_ok, uncurry]; rfl) fun _ => .ok rfl rfl'''
    if t.endswith('partial_fixpoint'):
        s = s.replace('partial_fixpoint', '').replace(n + '\n', n + '.body (again : Program → ℕ → Run → Run → Run → M Program)\n', 1).replace('← ' + n, '← again')
        out.append(f'''{s}def {n}.upTo : ℕ → Program → ℕ → Run → Run → Run → M Program
  | 0 => fun _ _ _ _ _ => fail
  | k + 1 => {n}.body ({n}.upTo k)
theorem {n}.upTo.sim {{t₀ d₀}} (k : ℕ) : ∀ {binders}, {claim(n + ".upTo k")} := by
  induction k with
  | zero => exact fun _ _ _ _ _ => .fail
  | succ k ih => intro {" ".join(names)}; unfold fastp.{n} {n}.upTo {n}.body; sim
def {n} (self : Program) (f : ℕ) (l q h : Run) : M Program := {n}.upTo h.n self f l q h
theorem {n}.sim {{t₀ d₀}} {binders} : {claim(n)} := {n}.upTo.sim _ _ _ _ _ _''')
        continue
    free = ('{t₀} ' if pm and not has('tables') else '') + ('{d₀} ' if pm and not has('words') else '')
    if has('words') and pm or n.endswith('window_tables'): free += '(B : E.Blind) '
    out.append(f'{s}\ntheorem {n}.sim {free}{binders} :\n    {claim(n)} := by\n  {proof}')
open('NistP/Small/Aeneas/Writers/Shadow.lean', 'w').write('''import NistP.Small.Aeneas.Writers.Tactic
/-! # The shadows of the writers (written by tools-aeneas/shadow.py) -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas _root_.Aeneas.Std ControlFlow fastp
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {E : Env} {w : World}
unseal ''' + ' '.join('fastp.' + n for n in pure) + '''
attribute [local irreducible] M

''' + '\n\n'.join(out) + '\n\nend NistP.Small.Aeneas.Shadow\n')
