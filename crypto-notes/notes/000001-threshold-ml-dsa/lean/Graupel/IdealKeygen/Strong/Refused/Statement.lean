import Graupel.Statement.IdealKeygen.Strong.Claim
import Common.Threshold.Refused.Statement.Staged
/-! # Graupel after the ideal key generation, by points: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together
with the corrupt parties. Here the goal is read on the log in which each command to reshare names, as its old committee,
one with no party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born
and its first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of
the game as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state
and makes one call for each call. Each such command still uses its run number and counts as a message. No witness in this
folder plays the loss or a win of the stricter game.

The swap passes the choice and the change on. Carries serves each bound on IdealKeygen.Strong.forge, for each test. The
forms in the clear, by answered attempts and with standard problems follow from it and are not restated. No claim here
covers the games with random functions or on tied seeds. -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
open Graupel.Release.Marks (pointGoal)
open Graupel.Tamper.Release (Test Opens)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The swap, in the game with a choice and a change. -/
def swap : Quantum.Code (Given E) (Reply F T N) Many (Given E) (Reply F T N) Many := swapBy (swapBeside (swapBeside voidMove))
/-- IdealKeygen.Strong.forge, with the goal read on the voided log. -/
def stricter (test : Test E) (A : Lister F T N) : ℝ := (course F T N C test).success C (fun l => (pointGoal F T N l).voided) A
/-- The bound of Graupel.by_points_after_ideal_keygen. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Lister F T N)
  (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  stricter F T N C Opens A ≤ terms F T N C n ((swap F T N).run A) (bound (calls (qH + 11 * n) M) ε)
/-- The bound of Graupel.quantum_by_points_after_ideal_keygen. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumLister F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  stricter F T N C Opens B.shadow ≤
    terms F T N C n (B.inside (swap F T N)).shadow (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
/-- The stricter chance is the chance behind the swap, and at least the chance in the game as it stands. The swap keeps the
counts and the length of lists. A quantum adversary behind it keeps its counts, and its shadow has the distribution and the
calls of the swap's run on the shadow. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ),
  (∀ C test (A : Lister F T N), stricter F T N C test A = forge F T N C test ((swap F T N).run A) ∧
    forge F T N C test A ≤ stricter F T N C test A) ∧
  (∀ (A : Lister F T N) x, (∀ q, Law.Calls (isOracle F T N) (A x) q → Law.Calls (isOracle F T N) ((swap F T N).run A x) q) ∧
    (∀ M, Law.Calls (!isOracle F T N ·) (A x) M → Law.Calls (!isOracle F T N ·) ((swap F T N).run A x) M) ∧
    ∀ P, Leaves P (A x) → Leaves P ((swap F T N).run A x)) ∧
  ∀ (B : QuantumLister F T N) q d h, B.Caps (isOracle F T N) 1 q d h → (B.inside (swap F T N)).Caps (isOracle F T N) 1 q d h ∧
    (∀ x, Alike ((swap F T N).run B.shadow x) ((B.inside (swap F T N)).shadow x)) ∧
    ∀ P x, Leaves P (B.shadow x) → Leaves P ((B.inside (swap F T N)).shadow x)
end Graupel.IdealKeygen.Strong.Refused
