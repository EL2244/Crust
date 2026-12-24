import Graupel.Adaptive.Refused.Statement
import Graupel.Adaptive.Whole.Witness.Spec
/-! # Under adaptive corruption: the stricter game is won after refused commands -/
noncomputable section
namespace Graupel.Adaptive.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- A command to reshare toward a committee with no member and threshold 0 to each party of D, then a forgery with
unbounded time. Nobody is corrupted. -/
def spoiler (D : Finset Party) (msg : Bytes) : Adversary F T N := fun y => do
  D.toList.forM fun i => (fun _ => ()) <$> call (R := Move.Reply)
    (Move.step (S := scheme F T N) i 0 (.inl (.reshare ⟨y.1.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))))
  Control.lifted F T N (Graupel.Control.breaker F T N y.1.pk msg)
/-- With its commands given to T or more members, the adversary has chance 0 in the games as they stand and 1 in the stricter games, at the
three counts. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (D : Finset Party) msg, 1 ≤ T → T ≤ #D → (∀ j ∈ D, j.val < N) →
  let A := spoiler F T N D msg
  (∀ moment, Adaptive.forge F T N moment A = 0 ∧ forge F T N moment A = 1) ∧
    Adaptive.forgeUnreleased F T N A = 0 ∧ forgeUnreleased F T N A = 1
end Graupel.Adaptive.Refused
