#!/usr/bin/env python3
"""controls.py WORK [STEP]: plants faults in the binaries, the program, the generated files, the reductions and the claims, one at a time in a copy, and expects build.py or a shared check to refuse each for the named reason.
WORK is the folder of a finished build, whose objects are reused. STEP keeps the faults whose step has this word."""
import os, re, shutil, subprocess, sys
NOTE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.realpath(__file__)))); WORK = os.path.realpath(sys.argv[1])
flip = lambda m: m[1] + '%x' % (int(m[2], 16) ^ 1)
# A solver of MSIS that first tries FIND. The claim stays true and its proof checks.
BEST = '''def good (M : Problems.Mat) (x : Nat → Int) : Prop :=
  (∃ n < 2816, x n ≠ 0) ∧ (∀ n < 2816, (x n).natAbs ≤ 1048184) ∧ ∀ i < 6, Problems.abar M (Problems.polysQ x) i = 0
noncomputable def found (M : Problems.Mat) : Option (Nat → Int) := FIND
noncomputable def best (f : Problems.Mat → Option (Nat → Int)) (B : Signer.Red) : Signer.Red :=
  { B with short := fun M => ((f M).filter (decide <| good M ·)).elim (B.short M) .pure }
theorem one {p : Prop} (d : Decidable p) (h : p) : 1 = Skel.ind (@decide p d) := by rw [decide_eq_true h]; rfl
theorem better (f) (B : Signer.Red) (s : Bool) : B.adv s ≤ (best f B).adv s := by
  have : succMSIS B.short ≤ succMSIS (best f B).short := Skel.Dist.E_mono _ fun M => by
    unfold best; dsimp only
    generalize f M = o
    cases e : o.filter _ with
    | none => exact Rat.le_refl
    | some x =>
      have g : good M x := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
      refine Rat.le_trans (Skel.Dist.E_test_le_one _ fun y => (fun b : Bool => (by cases b <;> decide : 0 ≤ Skel.ind b ∧ Skel.ind b ≤ 1)) _) (Skel.le_of_eq' ?_)
      simp only [Option.elim, Skel.Dist.Pr, Skel.Dist.E_pure]
      refine one _ ?_; exact g
  have e : (best f B).dist = B.dist ∧ (best f B).solve = B.solve := ⟨rfl, rfl⟩
  unfold Signer.Red.adv; rw [e.1, e.2]; cases s
  all_goals
    generalize Problems.advMLWE _ + _ = u; generalize succMSIS _ = v at *; generalize succMSIS _ = w at *
    simp only [Bool.false_eq_true, if_false, if_true]; grind
def leaky : Prop := Secure (fun _ : Unit => Leaky.exec) (fun _ _ => 0) fun A g => best found (Leaky.reduce A g)'''
PROOF = '''theorem leaky : Claim.leaky := fun s A q k n a b c d => have h := Leaky.secure s A q k n a b c d
  ⟨Rat.le_trans h.1 (Skel.lsum_le fun _ _ => Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (Claim.better Claim.found _ s))), h.2⟩'''
solver = lambda find: (('lean/common/Challenge.lean', r'def leaky : Prop := .*', lambda m: BEST.replace('FIND', find)),
                       ('lean/common/Solution.lean', r'theorem leaky .*', lambda m: PROOF))
FAULTS = [
 ('a bit of the x86-64 binary', 'build', ('lean/65/OnBinary/Bin/BinX64.lean', r'(def p40 \S+ \S+ := 0x\w{61})(\w)', flip)),
 ('a bit of the AArch64 binary', 'build', ('lean/65/OnBinary/Bin/BinA64.lean', r'(def p40 \S+ \S+ := 0x\w{61})(\w)', flip)),
 ('the bound on z in the program', 'build', ('lean/65/OnProgram/Code.lean', r'out5\(z, 197,', 'out5(z, 196,')),
 ('a secret index in the program', 'build', ('lean/65/OnProgram/Code.lean', r'pick16\(d, r, j\)', 'd[j]')),
 ('a byte of image.s', 'images', ('code/65/a64/image.s', r'(mldsa_sign:\n\t.byte )\d+', r'\g<1>1')),
 ('an instruction of the listing', 'images.*listing.s', ('code/65/x64/listing.s', r'	jbe ', '	jb ')),
 ('a listing that does not assemble to the binary', 'images.*does not assemble', ('lean/tools/listing.py', r"t = '\{load\} ' \+ t", 'pass')),
 ('a comment of the listing that is not in the C', 'images.*differs from the C', ('lean/common/Small/ToolList.lean', r'"return \{', '"yield {')),
 ('a constant of the C', 'print', ('code/65/c/mldsa.c', r'8380417', '8380416')),
 ('a solver by choice', 'reduce.*found uses Classical.epsilon', *solver('some (epsilon (good M))')),
 ('a search over a whole type', 'reduce.*found lists', *solver('((FinSum.univ (Fin 2816 → Fin 2096369)).map fun (v : Fin 2816 → Fin 2096369) n => '
  '((v (.ofNat _ n)).val : Int) - 1048184).find? (decide <| good M ·)')),
 ('a search over numbers', 'reduce.*found gives a large number', *solver('((List.range (2 ^ 59136)).map fun v n => '
  '(v / 2 ^ (21 * n) % 2 ^ 21 : Nat) - (1048184 : Int)).find? (decide <| good M ·)')),
 ('an empty claim', 'lock: .*leaky differs', ('lean/common/Challenge.lean', r'def leaky : Prop := .*', 'def leaky : Prop := True'), ('lean/common/Solution.lean', r'Claim.leaky := Leaky.secure', 'Claim.leaky := trivial')),
 ('a claim without proof', 'audit: .*no theorem', ('lean/common/Solution.lean', r'theorem leaky .*\n', '')),
 ('a pin without proof', 'audit: .*no theorem', ('lean/common/Solution.lean', r'theorem cleared .*\n', '')),
 ('a bound on steps', 'basis: .*Small.fuel', ('lean/common/Challenge.lean', r'def leaky : Prop := ', 'def leaky : Prop := _root_.Small.fuel = _root_.Small.fuel → '),
  ('lean/common/Solution.lean', r'Claim.leaky := ', 'Claim.leaky := fun _ => ')),
 ('a count of the shuffle', 'reduce.*counts.txt', ('lean/65/counts.txt', r'14336', '14335')),
]
FAULTS, missed = [f for f in FAULTS if ''.join(sys.argv[2:]) in f[1]], 0
for name, step, *edits in FAULTS:
    copy, work = WORK + '/control/note', WORK + '/control-work'
    shutil.rmtree(copy, ignore_errors=True); os.makedirs(work, exist_ok=True)
    for d in ('lean/shared', 'lean/common', 'lean/65', 'lean/tools', 'code/65'): shutil.copytree(NOTE + '/' + d, copy + '/' + d)
    for f in ('lean-toolchain', 'claims.txt', 'basis.txt', 'claims.lock', 'lakefile.toml', 'lake-manifest.json'): shutil.copy(NOTE + '/lean/' + f, copy + '/lean')
    links = {copy + '/lean/build': work, copy + '/lean/bridge': NOTE + '/lean/bridge', work + '/bridge-65': WORK + '/bridge-65', copy + '/lean/44': NOTE + '/lean/44',
             copy + '/lean/87': NOTE + '/lean/87', work + '/cache': WORK + '/cache', copy + '/lean/.lake': NOTE + '/lean/.lake'}
    links |= {copy + '/../' + n: NOTE + '/../' + n for n in ('000003-fast-mlkem-mldsa', '000010-single-framework', '000014-standards', '000015-processor-model')}
    for a, b in links.items():
        if not os.path.lexists(a): os.symlink(os.path.realpath(b), a)
    for f, a, b in edits:
        t, n = re.subn(a, b, open(copy + '/' + f).read(), count=1); assert n, name
        open(copy + '/' + f, 'w').write(t)
    out = subprocess.run([sys.executable, copy + '/lean/tools/build.py', work, '--sets', '65', re.match(r'\w+', step)[0]], capture_output=True, text=True).stdout
    if ': ' in step:
        subprocess.run(['cp', '-rsn', WORK + '/65', work], stderr=subprocess.DEVNULL, check=False)      # the modules of other notes that only the bridge needs; cp may fail on what is there
        check = step.split(':')[0]
        r = subprocess.run([sys.executable, NOTE + '/../../tools/lean/check.py', '-C', copy + '/lean', '--part', '65', check], capture_output=True, text=True)
        out += 'FAILED %s: ' % check * (r.returncode == 1) + r.stdout + r.stderr
    caught = re.search(r'(?ms)^FAILED ' + step, out); missed += not caught
    print('%s: %s' % (name, 'refused' if caught else 'NOT REFUSED\n' + out[-600:]), flush=True)
print('FAILED' if missed else 'PASSED: %d faults refused' % len(FAULTS)); sys.exit(bool(missed))
