import Graupel.Statement.IdealKeygen.Claim
import Common.Threshold.Refused.Statement.Staged
/-! # Graupel after the ideal key generation, at a release: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together with the corrupt
parties. Here the goal is read on the log in which each command to reshare names, as its old committee, one with no
party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born and its
first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of the game
as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state and
makes one call for each call. No witness in this folder plays the loss or a win of the stricter game.

The swap passes the choice and the change on. Carries serves each bound on IdealKeygen.forge. The count at the opening,
tied seeds and one coin with random functions are in IdealKeygen/Counts/Refused, the games across resharing in
Graupel/Reshare/Refused, and key generation over the ideal engine in Keygen/Whole/Refused. The form by points is in
IdealKeygen/Strong/Refused. -/
noncomputable section
namespace Graupel.IdealKeygen.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Opens Test)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The swap, in the game with a choice and a change. -/
def swap : Quantum.Code (Given E) (Reply F T N) (Forgery types) (Given E) (Reply F T N) (Forgery types) :=
  swapBy (swapBeside (swapBeside voidMove))
/-- IdealKeygen.forge, with the goal read on the voided log. -/
def stricter (test : Test E) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C test) (false, (false, y.2), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> (Graupel.Release.goal F T N r.2.2.2).voided r.1 r.2.2.1.2.2
/-- The bound of Graupel.unforgeable_after_ideal_keygen. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) → let B := (swap F T N).run A
  stricter F T N C Opens A ≤ bound (calls qH M) ε (outer F T N C B) (machinery F T N C B) (core F T N C B)
/-- The bound of Graupel.quantum_unforgeable_after_ideal_keygen. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T →
  0 ≤ ε → Correct E ε → B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let A : Adversary F T N := (B.inside (swap F T N)).shadow
  stricter F T N C Opens B.shadow ≤
    quantumBound (d * q + calls (q + h) M) ε (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- The stricter chance is the chance behind the swap, which keeps the counts. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N),
  (∀ test, stricter F T N C test A = forge F T N C test ((swap F T N).run A)) ∧ ∀ qH M,
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  ∀ x, Law.Calls (isOracle F T N) ((swap F T N).run A x) qH ∧ Law.Calls (!isOracle F T N ·) ((swap F T N).run A x) M
/-- A quantum adversary behind the swap keeps its counts, and its shadow has the distribution and the calls of the swap's run
on the shadow. -/
def Lifts : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ), B.Caps (isOracle F T N) 1 q d h →
  (B.inside (swap F T N)).Caps (isOracle F T N) 1 q d h ∧
  (∀ x, Alike ((swap F T N).run B.shadow x) ((B.inside (swap F T N)).shadow x)) ∧
  ((∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → ∀ x, Law.Calls (!isOracle F T N ·) ((B.inside (swap F T N)).shadow x) M)
/-- The win is stricter: the stricter chance is at least the chance in the game as it stands. -/
def Stricter : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) test,
  forge F T N C test A ≤ stricter F T N C test A
end Graupel.IdealKeygen.Refused
