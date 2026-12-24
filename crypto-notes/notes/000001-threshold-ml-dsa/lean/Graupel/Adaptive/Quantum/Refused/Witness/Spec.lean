import Graupel.Adaptive.Quantum.Refused.Statement
import Graupel.Adaptive.Quantum.Witness.StrongSpec
import Graupel.Adaptive.Whole.Witness.Spec
/-! # The adaptive strong forms: the stricter games are won after a refused command -/
noncomputable section
namespace Graupel.Adaptive.Strong.Refused
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.Strong.Control
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- A, and then one command to reshare to machine i, toward a committee with no member and threshold 0. -/
def spoilt (i : Party) (run : ℕ) (A : Threshold.Adversary (scheme F T N) α) : Threshold.Adversary (scheme F T N) α := fun y => do
  let a ← A y
  let _ ← call (Move.step (S := scheme F T N) i run (.inl (.reshare ⟨y.1.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))))
  pure a
/-- The forger with unbounded time of Adaptive.Control.Won, which first corrupts the parties of C. -/
def winner (C : Finset Party) (msg : Bytes) : Adversary F T N := fun y => do
  let r ← Adaptive.Control.falls F T N C.toList
  (fun f => if ∀ j ∈ C, (r j).isSome then f else { f with sig := Graupel.Reuse.void }) <$>
    Adaptive.Control.lifted F T N (Graupel.Control.breaker F T N y.1.pk msg)
/-- A last command to reshare costs nothing in the stricter games. After fewer than T corruptions and such a command the
forger wins both of them for sure. At T = 1 the same play has chance 0 by hashes in the game as it stands. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) (N : ℕ) msg i,
  (∀ T run, (∀ α win (A : Threshold.Adversary (scheme F T N) α), success F T N win (spoilt F T N i run A) = success F T N win A) ∧
    ∀ C, #C < T → 1 ≤ success F T N (hashGoal F T N) (spoilt F T N i run (doubled F T N (winner F T N C msg))) ∧
      1 ≤ success F T N (pointGoal F T N) (spoilt F T N i run (copies F T N 1 (winner F T N C msg)))) ∧
  (i.val < N → forgeHashes F 1 N (spoilt F 1 N i 0 (doubled F 1 N (winner F 1 N ∅ msg))) = 0)
end Graupel.Adaptive.Strong.Refused
