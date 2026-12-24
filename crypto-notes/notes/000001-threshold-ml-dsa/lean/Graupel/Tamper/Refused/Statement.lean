import Graupel.Statement.Tamper.Release.Claim
import Common.Threshold.Refused.Statement.Staged
/-! # Graupel after a tampered key generation: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee, so that such
commands can make the key count as lost. Here the goal is read on the log in which each command to reshare names, as its
old committee, one with no party and threshold 1, from which no move is agreed. On such a log a key is protected exactly
if it was born and its first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds
are those of the game as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state and makes one call for each call.

The swap passes the change on. Carries serves each bound on Tamper.forge and Tamper.Release.forge. The strong forms in
Tamper/Strong have games of their own, and Tamper/Strong/Refused restates them. -/
noncomputable section
namespace Graupel.Tamper.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The swap, in the game with a change. -/
def swap : Quantum.Code (Given E) (Named (Moves F T N) Change) (Forgery types) (Given E) (Named (Moves F T N) Change)
  (Forgery types) := swapBy (swapBeside voidMove)
/-- Tamper.forge, with the goal read on the voided log. -/
def stricter (moment : Moment) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C) (false, y.2)
  (fun forged => r.2.1 ∧ Short r.2.2.1 ∧ forged) <$> (goal F T N moment).voided r.1 r.2.2.2
/-- Tamper.Release.forge, with the goal read on the voided log. -/
def stricterAt (test : Release.Test E) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (Release.answer F T N C test) ((false, y.2), [])
  (fun forged => r.2.1.1 ∧ Short r.2.1.2.1 ∧ forged) <$> (Graupel.Release.goal F T N r.2.2).voided r.1 r.2.1.2.2
/-- The bound of Graupel.unforgeable_after_tampering. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded F T N A qH M → let B := (swap F T N).run A
  stricter F T N C .opened A ≤ bound (calls qH M) ε (outer F T N C B .opened) (machinery F T N C B) (core F T N C B)
/-- The bound of Graupel.quantum_unforgeable_after_tampering. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let A : Adversary F T N := (B.inside (swap F T N)).shadow
  stricter F T N C .opened B.shadow ≤
    quantumBound (d * q + calls (q + h) M) ε (outer F T N C A .opened) (machinery F T N C A) (core F T N C A)
/-- The classical and the quantum bound at a count that reads the test, with n ε for the evaluator. -/
def UnforgeableBy (test : ∀ {E}, Release.Test E) (n : ℕ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ (A : Adversary F T N) (qH M : ℕ), Bounded F T N A qH M → let B := (swap F T N).run A
    stricterAt F T N C test A ≤
      bound (calls qH M) (n * ε) (Release.outer F T N C B) (Release.machinery F T N C B) (Release.core F T N C B)) ∧
  ∀ (B : QuantumAdversary F T N) (q d h M : ℕ), B.Caps (isOracle F T N) 1 q d h →
    (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary F T N := (B.inside (swap F T N)).shadow
    stricterAt F T N C test B.shadow ≤ quantumBound (d * q + calls (q + h) M) (n * ε) (Release.outer F T N C A)
      (Release.machinery F T N C A) (Release.core F T N C A)
/-- The bounds of Graupel.unforgeable_at_release_after_tampering. -/
def AtRelease : Prop := UnforgeableBy Release.Opens 1
/-- The bounds of Graupel.unforgeable_in_clear_after_tampering. -/
def InClear : Prop := UnforgeableBy Release.Clear 2
/-- The stricter chances are the chances behind the swap, which keeps the counts. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N),
  (∀ moment, stricter F T N C moment A = forge F T N C moment ((swap F T N).run A)) ∧
  (∀ test, stricterAt F T N C test A = Release.forge F T N C test ((swap F T N).run A)) ∧
  ∀ qH M, Bounded F T N A qH M → Bounded F T N ((swap F T N).run A) qH M
/-- Graupel's game meets the condition of the swap. A quantum adversary behind the swap keeps its counts, and its shadow has
the distribution and the calls of the swap's run on the shadow. -/
def Lifts : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), (model F T N).Deaf ∧
  ∀ (B : QuantumAdversary F T N) (q d h M : ℕ), B.Caps (isOracle F T N) 1 q d h →
    (B.inside (swap F T N)).Caps (isOracle F T N) 1 q d h ∧
    (∀ x, Alike ((swap F T N).run B.shadow x) ((B.inside (swap F T N)).shadow x)) ∧
    ((∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → ∀ x, Law.Calls (!isOracle F T N ·) ((B.inside (swap F T N)).shadow x) M)
/-- The win is stricter: the stricter chance is at least the chance in the game as it stands. -/
def Stricter : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N),
  (∀ moment, forge F T N C moment A ≤ stricter F T N C moment A) ∧
  ∀ test, Release.forge F T N C test A ≤ stricterAt F T N C test A
end Graupel.Tamper.Refused
