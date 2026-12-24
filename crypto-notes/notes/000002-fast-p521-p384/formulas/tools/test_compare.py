#!/usr/bin/env python3
"""test_compare.py: compare_lean.py must refuse Lean files that differ from the formulas (after the build; about ten minutes).
Each test changes one generated file in a temporary copy, compiles it, dumps it and compares. Unless a test is about
proofs, the proofs of the file are replaced by sorry, so that Lean accepts the wrong statement, and reports of axioms are
not counted. LEAN and LEAN_PATH may be set; otherwise they are taken from lake."""
import os, re, subprocess, sys, tempfile

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
PROOFS = os.path.join(os.path.dirname(ROOT), 'proofs')
lake = lambda v: os.environ.get(v) or subprocess.run([os.environ.get('LAKE', 'lake'), 'env', 'printenv', v], cwd=PROOFS, capture_output=True, text=True, check=True).stdout.strip()
LEAN, BUILT = lake('LEAN'), os.path.join(PROOFS, '.lake/build/lib/lean')
camel = lambda s: ''.join(w[:1].upper() + w[1:] for w in s.split('-'))
cut = lambda t: re.sub(r'(?ms)^((?:private )?theorem [\w.]+\b.*? :=).*?\n(\n|(?=private |end ))', lambda m: m[1] + ' sorry\n\n', t)
body = lambda name, new: lambda t: re.sub(r'(?ms)^(theorem %s\b.*? :=) by\n.*?\n\n' % name, lambda m: m[1] + ' ' + new + '\n\n', t, 1)
DEC, HYP = 'variable [DecidableEq 𝔽]', '    (ξ_0 :'
A, C, L, W = 'public/double-as-chord', 'public/check-without-root-jac', 'lanes/madd-6r2', 'lanes/step2-9r4'
X, N = 'standard/add-affine', 'shipped/affine-sum-running-inverse'
# (what, formula, file if it is not the formula's own, keep the proofs, old text, new text) or a function on the text
CHANGES = [
    ('control: unchanged', A, None, True, 'x', 'x'),
    ('control: proofs cut', A, None, False, 'x', 'x'),
    ('control: schedule unchanged', L, 'Schedules', True, 'x', 'x'),
    ('control: loop unchanged', W, 'Schedules', True, 'x', 'x'),
    ('sorry in core', L, None, True, body('core', 'sorry')),
    ('sorry in core, other generator', 'common/tree-4', None, True, body('core', 'sorry')),
    ('sorry in a private lemma', L, None, True, lambda t: re.sub(r'(?s)(private theorem aux1\b.*? :=).*?\n(private|\n)', r'\1 sorry\n\2', t, 1)),
    ('sorry in lines', A, None, True, 'exact Slp.elimF prog ε (by kernel_exact ρ)', 'sorry'),
    ('an axiom', L, None, True, lambda t: body('core', 'False.elim odd')(t).replace(DEC, 'axiom odd : False\n' + DEC)),
    ('native_decide', A, None, True, '  exact Slp.elimF', '  have : 2 + 2 = 4 := by native_decide\n  exact (fun (_ : 2 + 2 = 4) (h : Γ) => h) this <| Slp.elimF'),
    ('sorry in an imported file', L, 'Over', True, body('chord', 'sorry')),
    ('wrong point', A, None, False, 'Rep.aff ((2 : ℤ) • P', 'Rep.aff ((3 : ℤ) • P'),
    ('further hypothesis', A, None, False, HYP, '    (ν_9 : x ≠ 0)\n' + HYP),
    ('false hypothesis', A, None, False, HYP, '    (ν_9 : False)\n' + HYP),
    ('hypothesis on a result', A, None, False, HYP, '    (ν_9 : x3 = 0)\n' + HYP),
    ('hypothesis on the field', A, None, False, HYP, '    (ν_9 : (2 : 𝔽) ^ 255 - 19 = 0)\n' + HYP),
    ('hypothesis twice', A, None, False, HYP, '    (h₄ : (3 : 𝔽) ≠ 0)\n' + HYP),
    ('a second field structure', A, None, False, 'correct (h₂ : (2 : 𝔽) ≠ 0)', 'correct (h₂ : (2 : 𝔽) ≠ 0) (ν_9 : Mul 𝔽)'),
    ('another product in a hypothesis', A, None, False, '(ε_half : 2 * half = 1)', '{m : 𝔽} (ε_half : @HMul.hMul 𝔽 𝔽 𝔽 ⟨fun _ _ => m⟩ 2 half = 1)'),
    ('a local product', A, None, False, '(ε_half : 2 * half = 1)', '(ε_half : (fun (_ : Mul 𝔽) => 2 * half = 1) ⟨fun _ _ => 0⟩)'),
    ('instance variable', A, None, False, DEC, DEC + ' [inst9 : Subsingleton 𝔽]\ninclude inst9'),
    ('local coordinate system', A, None, False, DEC, DEC + '\ndef Rep.aff {a b : 𝔽} (P : Pt a b) (X Y : 𝔽) : Prop := X = X'),
    ('local instance', A, None, False, DEC, DEC + '\nlocal instance (priority := high) odd : Inv 𝔽 := ⟨fun x => x⟩'),
    ('global instance', A, None, False, DEC, DEC + '\ninstance (priority := high) odd : Inv 𝔽 := ⟨fun x => x⟩'),
    ('instance on points', A, None, False, DEC, DEC + '\ninstance (priority := high) odd {a b : 𝔽} : SMul ℤ (Pt a b) := ⟨fun _ x => x⟩'),
    ('local notation', A, None, False, DEC, DEC + '\nlocal infix:50 (priority := high) " ≠ " => fun _ _ => False'),
    ('run and false', A, None, False, '= [x3, y3, d])\n    (γ', '= [x3, y3, d] ∧ (0 : 𝔽) = 1)\n    (γ'),
    ('results exchanged', A, None, False, '= [x3, y3, d])\n    (γ', '= [y3, x3, d])\n    (γ'),
    ('a result named twice', A, None, False, '= [x3, y3, d])\n    (γ', '= [x3, x3, d])\n    (γ'),
    ('shadowed result', A, None, False, HYP, '    {x3 : 𝔽}\n' + HYP),
    ('inverse of another value', A, None, False, 'i = (d)⁻¹', 'i = d - 1 + 1⁻¹'),
    ('constant of the program', A, None, False, '.smul 3', '.smul (- 3)'),
    ('program not unfolded', A, None, False, 'def prog : Slp where', 'opaque prog : Slp\ndef prog2 : Slp where'),
    ('conclusion left out', 'public/sum-diff-affine', None, False, lambda t: re.sub(r' ∧\n    Rep.aff \(P - Q[^\n]* :=', ' :=', t, 1)),
    ('conclusion as a disjunction', 'public/sum-diff-affine', None, False, ' ∧\n    Rep.aff (P - Q', ' ∨\n    Rep.aff (P - Q'),
    ('theorem in a comment', A, None, True, lambda t: re.sub(r'(?s)/--((?:(?!-/).)*)-/\ntheorem case1(.*)end NistP', r'/-\1\2-/\nend NistP', t)),
    ('mask with a tail', 'public/test-opposite', None, False, 'then 1 else 0)', 'then 1 else 0 + 7)'),
    ('jac without Z != 0', 'standard/to-affine', 'Repr', False, 'Z ≠ 0 ∧ X = x * Z ^ 2 ∧ Y = y * Z ^ 3', 'X = x * Z ^ 2 ∧ Y = y * Z ^ 3'),
    ('another curve', 'standard/dbl-jac-3m5s', None, False, lambda t: t.replace('Pt (-3 : 𝔽) b', 'Pt (3 : 𝔽) b')),
    ('narrower case', 'standard/madd-jac-7m4s', None, False, '(χ : R = T)', '(χ : R = T ∧ R = -T)'),
    ('wrong ghost', 'doubling/plane-dbl-4m4s', None, False, "k' = k * e", "k' = k * t"),
    ('exception shortened', C, None, False, '(ξ_0 : ¬ (R = S - C ∧ S ≠ C ∧', '(ξ_0 : ¬ (R = S - C ∧'),
    ('exception without parentheses', C, None, False, lambda t: re.sub(r'\(ξ_0 : ¬ \((.*)\)\)', r'(ξ_0 : ¬ \1)', t, 1)),
    ('control: exact unchanged', X, 'Exact', True, 'x', 'x'),
    ('control: exact, proofs cut', X, 'Exact', False, 'x', 'x'),
    ('control: sharp unchanged', N, 'Exact', True, 'x', 'x'),
    ('fails: sorry', X, 'Exact', True, body('fails', 'sorry')),
    ('fails: left out', X, 'Exact', False, 'theorem fails', 'theorem other'),
    ('fails: another case', X, 'Exact', False, '(χ : P = -Q)', '(χ : P = Q)'),
    ('fails: a narrower case', X, 'Exact', False, '(χ : P = -Q)', '(χ : P = -Q ∧ P = Q)'),
    ('fails: a case left out', 'standard/madd-jac-7m4s', 'Exact', False, '(χ : (R = T) ∨ (R = -T))', '(χ : R = T)'),
    ('fails: further hypothesis', X, 'Exact', False, '    (χ :', '    (ν_9 : x1 = 0)\n    (χ :'),
    ('fails: no negation', X, 'Exact', False, '¬ (Rep.aff (P + Q : Pt a b) x3 y3) := by\n  intro', 'Rep.aff (P + Q : Pt a b) x3 y3 := by\n  intro'),
    ('fails: a further statement', X, 'Exact', False, 'x3 y3) := by\n  intro', 'x3 y3 ∧ x3 = 7) := by\n  intro'),
    ('fails: another point', X, 'Exact', False, '¬ (Rep.aff (P + Q', '¬ (Rep.aff (P - P'),
    ('sharp: a hypothesis kept', N, 'Exact', False, '    (ε : prog', '    (ξ_0 : A ≠ B)\n    (ε : prog'),
    ('sharp: a statement left out', N, 'Exact', False, ' ∧\n    j * q = 1 :=', ' :='),
    ('sharp: left out', N, 'Exact', False, 'theorem sharp', 'theorem other'),
    ('exactly: sorry', X, 'Exact', True, body('exactly', 'sorry')),
    ('exactly: left out', X, 'Exact', False, 'theorem exactly', 'theorem other'),
    ('exactly: one direction', X, 'Exact', False, ') ↔\n', ') →\n'),
    ('exactly: another condition', X, 'Exact', False, '(3 * x1 ^ 2 + a = 0)', '(3 * x1 ^ 2 - a = 0)'),
    ('exactly: a condition left out', 'addition/coz-sum-affine-7m2s', 'Exact', False, '(b = 0 ∧\n    xU', '(xU'),
    ('exactly: a narrower case', X, 'Exact', False, '(χ : P = Q)', '(χ : P = Q ∧ P = -Q)'),
    ('exactly: another statement', X, 'Exact', False, '    (Rep.aff (P + Q : Pt a b) x3 y3) ↔', '    (Rep.aff (P + Q : Pt a b) y3 x3) ↔'),
    ('a constant spelt as a coordinate system', X, 'Exact', False, lambda t: t.replace(DEC, DEC + '\ndef _root_.NistP.«Rep.aff» {a b : 𝔽} (P : Pt a b) (X Y : 𝔽) : Prop := False').replace('¬ (Rep.aff', '¬ (NistP.«Rep.aff»', 1)),
    ('a product spelt as a sum', X, 'Exact', False, '(3 * x1 ^ 2 + a = 0)', '(@HAdd.hAdd 𝔽 𝔽 𝔽 (@instHAdd (Additive 𝔽) Additive.add) (3 * x1 ^ 2) a = 0)'),
    ('1 spelt as 0', X, 'Exact', False, '(3 * x1 ^ 2 + a = 0)', '(3 * x1 ^ 2 + a = @OfNat.ofNat 𝔽 (nat_lit 0) (@Zero.toOfNat0 (Additive 𝔽) inferInstance))'),
    ('a negative spelt as an inverse', X, 'Exact', False, 'i = (h)⁻¹)', 'i = @Inv.inv 𝔽 (@Multiplicative.inv 𝔽 _) h)'),
    ('right: sums for products in the run', X, 'Exact', False, '    prog.eval [x1, y1, x2, y2, i] = [x3, y3, h] ∧', '    @Slp.eval ℚ _ _ _ (@Multiplicative.mul ℚ _) _ prog [x1, y1, x2, y2, i] = [x3, y3, h] ∧'),
    ('right: a free 1/2', X, 'Exact', False, lambda t: t.replace('h : ℚ)', 'h half : ℚ)', 1).replace('P = Q ∧\n    Rep.aff (P + Q : Pt a b) x3', 'P = Q ∧\n    Rep.aff (P + Q : Pt a b) (2 * half * x3)')),
    ('right: a free 1/2 that correct binds', X, 'Exact+', False, lambda t: t.replace('h : 𝔽}\n    {P', 'h half : 𝔽}\n    {P', 1),
     lambda t: t.replace('h : ℚ)', 'h half : ℚ)').replace('P = Q ∧\n    Rep.aff (P + Q : Pt a b) x3', 'P = Q ∧\n    Rep.aff (P + Q : Pt a b) (2 * half * x3)')),
    ('right: sorry', X, 'Exact', True, body('right1', 'sorry')),
    ('right: without the case', X, 'Exact', False, '    P = Q ∧\n    Rep.aff', '    Rep.aff'),
    ('right: without the run', X, 'Exact', False, '    prog.eval [x1, y1, x2, y2, i] = [x3, y3, h] ∧\n', ''),
    ('right: without the inverse', X, 'Exact', False, '    i = (h)⁻¹ ∧\n', ''),
    ('right: without 1/2', 'addition/coz-sum-affine-7m2s', 'Exact', False, '    2 * half = 1 ∧\n', ''),
    ('right: without the statement', X, 'Exact', False, '    P = Q ∧\n    Rep.aff (P + Q : Pt a b) x3 y3 :=', '    P = Q :='),
    ('right: a disjunction', X, 'Exact', False, '    P = Q ∧\n    Rep.aff', '    P = Q ∨\n    Rep.aff'),
    ('right: a result bound twice', X, 'Exact', False, '    P = Q ∧\n    Rep.aff', '    P = Q ∧ ∃ x3 y3 : ℚ,\n    Rep.aff'),
    ('right: another field', X, 'Exact', False, lambda t: t.replace('h : ℚ)', 'h : 𝔽)', 1)),
    ('wrong: other cases allowed', X, 'Exact', False, '    P ≠ -Q ∧\n', ''),
    ('wrong: without an input point', X, 'Exact', False, lambda t: re.sub(r'(?s)(theorem wrong1.*?)    Rep.aff Q x2 y2 ∧\n', r'\1', t)),
    ('wrong: no negation', X, 'Exact', False, '    P ≠ -Q ∧\n    ¬ (', '    P ≠ -Q ∧\n    ('),
    ('wrong: left out', X, 'Exact', False, 'theorem wrong1', 'theorem other'),
    ('schedule: wider', L, 'Schedules', True, 'width := 2', 'width := 3'),
    ('schedule: deeper', L, 'Schedules', True, 'depth := 6', 'depth := 7'),
    ('schedule: a mark moved', L, 'Schedules', False, 'marks := [1,', 'marks := [2,'),
    ('schedule: an input as a constant', L, 'Schedules', False, ' }', '\n        consts := 1 }'),
    ('schedule: other counts', L, 'Schedules', False, lambda t: re.sub(r'prog (\d+) (\d+)', r'prog \2 \1', t)),
    ('schedule: false', L, 'Schedules', False, '= true', '= false'),
    ('schedule: no loop', W, 'Schedules', False, lambda t: re.sub(r'loop := some \[.*?\]', 'loop := none', t)),
    ('schedule: another check', L, 'Schedules', True, 'namespace NistP.Formulas\n', 'namespace NistP.Formulas\ndef Schedule.fits (_ : Schedule) (_ : Slp) (_ _ : Nat) := true\n'),
    ('schedule: left out', L, 'Schedules', True, '.rounds :', '.other :'),
    ('schedule: sorry', L, 'Schedules', True, 'by decide +kernel', 'sorry'),
    ('control: cost unchanged', A, 'Costs', True, 'x', 'x'),
    ('cost: other numbers', A, 'Costs', False, 'some (', 'some (1 + '),
    ('cost: numbers exchanged', L, 'Costs', False, lambda t: re.sub(r'some \((\d+), (\d+)', r'some (\2, \1', t)),
    ('cost: an input as a constant', L, 'Costs', False, lambda t: re.sub(r'\(.value, (\d+)\)', lambda m: '(.value, %d), (.const, 1)' % (int(m[1]) - 1), t, 1)),
    ('cost: left out', L, 'Costs', True, '.cost :', '.other :'),
    ('cost: sorry', L, 'Costs', True, 'by decide +kernel', 'sorry'),
    ('schedule: lines in another order', L, 'Schedules+', False, lambda t: t.replace('lines := [\n', 'lines := [\n    .var 0,\n', 1)),
]


def shift(text):
    """The program with a line put in front: all later variables move up by one."""
    n = int(re.search(r'nIn := (\d+)', text)[1])
    up = lambda m: str(int(m[0]) + (int(m[0]) >= n))
    text = re.sub(r'(?<=\.var )\d+', up, text)
    return re.sub(r'outs := \[.*\]', lambda m: re.sub(r'\d+', up, m[0]), text)


def main():
    bad, tmp = 0, tempfile.TemporaryDirectory()
    lib, src = tmp.name + '/lib', tmp.name + '/src'
    os.makedirs(lib + '/NistP')
    for d in ('Spec', 'Formulas'):      # links to the compiled files; the changed ones are replaced in turn
        subprocess.run(['cp', '-rs', '%s/NistP/%s' % (BUILT, d), lib + '/NistP'], check=True)
    env = dict(os.environ, PATH=os.path.dirname(LEAN) + ':' + os.environ['PATH'], LEAN_PATH=':'.join([lib] + [x for x in lake('LEAN_PATH').split(':') if os.path.realpath(x) != os.path.realpath(BUILT)]))
    for what, f, other, keep, *edit in CHANGES:
        if sys.argv[1:] and not any(a in what for a in sys.argv[1:]):
            continue
        own = '/'.join(map(camel, f.split('/')))
        sched = other in ('Schedules', 'Schedules+')
        files = [own, 'Schedules'] if other == 'Schedules+' else ['Schedules'] if sched else ['Costs'] if other == 'Costs' else ['Exact/' + own] if other == 'Exact' else [own, 'Exact/' + own] if other == 'Exact+' else [other, own] if other else [own]
        verdict = None
        for k, m in enumerate(files):
            t = open('%s/NistP/Formulas/%s.lean' % (PROOFS, m)).read()
            if m == 'Schedules':      # the theorem of this formula alone
                thm = re.search(r'(?ms)^theorem %s\.rounds :.*?\n\n' % f.split('/')[1].replace('-', '_'), t)[0]
                t = 'import NistP.Formulas.Rounds\nimport NistP.Formulas.%s\nnamespace NistP.Formulas\n%send NistP.Formulas\n' % (own.replace('/', '.'), thm)
            if m == 'Costs':
                thm = re.search(r'(?ms)^theorem %s\.cost :.*?\n\n' % f.split('/')[1].replace('-', '_'), t)[0]
                t = 'import NistP.Formulas.Cost\nimport NistP.Formulas.%s\nnamespace NistP.Formulas\n%send NistP.Formulas\n' % (own.replace('/', '.'), thm)
            if other == 'Exact+':      # one change for each file
                t = edit[k](t)
            elif k == 0:
                t = shift(t) if other == 'Schedules+' else t
                new = edit[0](t) if len(edit) == 1 else t.replace(edit[0], edit[1], 1)
                assert new != t or what.startswith('control'), 'the change does not apply: ' + what
                t = new
            if not keep and m != 'Repr':
                t = t.replace('by decide +kernel', 'sorry') if m in ('Schedules', 'Costs') else cut(t)
            path, out = '%s/NistP/Formulas/%s.lean' % (src, m), '%s/NistP/Formulas/%s.olean' % (lib, m)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            open(path, 'w').write(t)
            os.remove(out)
            r = subprocess.run([LEAN, '-R', src, '-o', out, path], env=env, capture_output=True, text=True)
            if r.returncode:
                verdict = 'NOT COMPILED ' + ' '.join(x for x in r.stdout.split('\n') if 'error' in x)[:160]
                break
        if not verdict:
            d = subprocess.run([LEAN, '--run', PROOFS + '/scripts/DumpFormulas.lean', 'NistP.Formulas.' + files[-1].replace('/', '.')], env=env, capture_output=True, text=True)
            open(tmp.name + '/dump', 'w').write(d.stdout)
            r = subprocess.run([sys.executable, TOOLS + '/compare_lean.py', '-d', tmp.name + '/dump', ROOT, '/%s.formula' % f], capture_output=True, text=True)
            said = [x for x in r.stdout.strip().split('\n')[:-1] if keep or ': axioms ' not in x]
            verdict = 'CRASHED ' + (r.stderr + d.stdout[-200:] + d.stderr)[-300:] if r.stderr or d.returncode or not r.stdout else 'refused ' + ' | '.join(said)[:160] if said else 'accepted'
        for m in files:
            out = '%s/NistP/Formulas/%s.olean' % (lib, m)
            if os.path.lexists(out):
                os.remove(out)
            os.symlink('%s/NistP/Formulas/%s.olean' % (BUILT, m), out)
        ok = verdict.startswith('accepted' if what.startswith('control') else 'refused')
        bad += not ok
        print('%-5s %s: %s' % ('ok' if ok else 'WRONG', what, verdict), flush=True)
    print('%d wrong verdicts' % bad)
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
