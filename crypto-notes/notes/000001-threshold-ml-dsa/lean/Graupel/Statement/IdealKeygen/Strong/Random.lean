import Graupel.Statement.IdealKeygen.Strong.Costs
/-! # Graupel after the ideal key generation: the strong form by points, with random functions under honest keys

The written ideal game has random functions in place of the PRF. Here the run is that of the reduction to the PRF, with a
random function under each key of two honest parties and under each honest party's own key. The bound is that of Claim with
no term on the PRF, under its premise and other limits. It counts at a true release on the ciphertexts, and by
RandomAnswered it covers the count by answered attempts, which form (i) of Theorem 2 uses. Four terms have content only if
the sampler is code: those on MSIS, the hash, the opening key and circular security.

The solver of MSIS plays this run and keeps each value that it drew. RandomCounts counts its calls. No claim counts its
memory: by reading, a message adds up to 14,504 values of up to 5.2 MB, and the caps allow about 2 ^ 90 bytes.

RandomFromStandard has the replacements of FromStandard, with their limits. Not covered: a quantum bound, the count in the
clear, and a seed of the table that depends on ρ. To join that seed, a proof would step back to the PRF and pay for it
twice. This is by reading, and no claim has the step back. -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Strong (Course)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- A call of an oracle goes through, and each value of a random function is drawn at its first use and kept. -/
def functions : (y : PrfCall ⊕ Oracle) → ((c : PrfCall) → Option c.Ans) →
    Prog Oracle Oracle.Ans (Two PrfCall.Ans Oracle.Ans y × ((c : PrfCall) → Option c.Ans))
  | .inl c, U => keeps (V := Oracle.Ans) (fun c : PrfCall => c.2.dist) (.inr c) U
  | .inr z, U => (·, U) <$> call z
/-- The run with random functions. The state is that of the reduction to the PRF, with the table of drawn values. It holds
the mark of the choice, the result of the test at the change, the keys, the parties and the record. The keys pass if the
change was made and left all errors short. -/
def randomly : Course F T N (Reply F T N) where
  σ := (toPrf F T N C).σ × ((c : PrfCall) → Option c.Ans)
  start y := (hide y.1, (some (), none, (y.2.1, y.2.2, ()), []), fun _ => none)
  answer x s := (fun r => (r.1.1, r.1.2, r.2)) <$> ((toPrf F T N C).host x s.1).serve functions s.2
  passed s := s.1.2.1 = some true
  config s := s.1.2.2.1.2.1
  record s := s.1.2.2.2
/-- The classical bound at a true release. The solver of MSIS does not call its problem's hash. -/
def Random : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Lister F T N) (qH M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let S := ((randomly F T N C).toMsis C n).run (sifted F T N n A); let B := sorted F T N n A
  (∀ x, Asks (S x) 0) ∧ (randomly F T N C).success C (Graupel.Release.Marks.pointGoal F T N) A ≤ World.rom.msis65 S +
    bound (calls (qH + 11 * n) M) ε (collision F ((toCollision F T N C).run B ())) (machinery F T N C B) (core F T N C B)
set_option exponentiation.threshold 600 in
/-- The same bound, with each choice of the generator's term x and of the term y on the key. -/
def RandomFromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y,
  (y ∈ keyTerms ∨ ∃ passes pre S, 814 ≤ passes ∧ passes ≤ 2 ^ 64 ∧ y = advStock passes pre S) →
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Lister F T N) (qH M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ i, Law.Calls (isOracle F T N) (A i) qH ∧ Law.Calls (!isOracle F T N ·) (A i) M ∧ Leaves (·.2.2.length ≤ n) (A i)) →
  (randomly F T N C).success C (Graupel.Release.Marks.pointGoal F T N) A ≤
    World.rom.msis65 (((randomly F T N C).toMsis C n).run (sifted F T N n A)) + bound (calls (qH + 11 * n) M) ε
      (collision F ((Solver.collision F T N C n).run A ()))
      (advantage openingLwe ((Solver.opening F T N C n).run A ()) + advantage circular ((Solver.circular F T N C n).run A ()) +
        x ((Solver.generator F T N C n).run A ()) + ∑ m, advantage lockLwe ((Solver.lock F T N C n m).run A ()))
      (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C n).run A))
/-- The entries that a call adds when each last message counts. -/
def answers (s : (randomly F T N C).σ) : (x : Call F T N) → Reply F T N x → List Graupel.Release.Entry
  | .inl (.inl m), r => Tamper.Release.entries F T N Tamper.Release.Answered s.1.2.2.1.1 s.1.2.2.1.2.1 m r
  | _, _ => []
/-- The same run, with the record of answered attempts. -/
def answeredly : Course F T N (Reply F T N) where
  σ := (randomly F T N C).σ × List Graupel.Release.Entry
  start y := (((randomly F T N C).start y).1, ((randomly F T N C).start y).2, [])
  answer x s := (fun r => (r.1, r.2, answers F T N C s.1 x r.1 ++ s.2)) <$> (randomly F T N C).answer x s.1
  passed s := (randomly F T N C).passed s.1
  config s := (randomly F T N C).config s.1
  record s := s.2
/-- The count by answered attempts lies below the count at a true release. -/
def RandomAnswered : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Lister F T N),
  (answeredly F T N C).success C (Graupel.Release.Marks.pointGoal F T N) A ≤
    (randomly F T N C).success C (Graupel.Release.Marks.pointGoal F T N) A
/-- The solver of MSIS answers each call of an oracle by one call, and it makes at most 2 ^ 14 (M + 2) + 11 n further calls of
its own oracles. The form is that of a row of Lifted, and q = d = 0 gives each classical adversary. -/
def RandomCounts : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C n (B : QuantumLister F T N) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → ∀ a, Proof.Solver.Lifts
    ((Tamper.Strong.sifting E (hash F T N) n).comp ((randomly F T N C).toMsis C n)) (fun _ => false) B a 1 q d
    (2 ^ 14 * (M + 2) + 11 * n + h) 0
end Graupel.IdealKeygen.Strong
