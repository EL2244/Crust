import Graupel.Adaptive.Keys.Refused.Statement
import Graupel.Adaptive.Keys.Witness.Spec
/-! # The loss in the clear and in three stages, and its absence in the stricter games -/
noncomputable section
namespace Graupel.Adaptive.After.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (breaker)
open Graupel.Adaptive.Control (falls lifted)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- The command to reshare toward a committee with no member and threshold 0. -/
def order (T N : ℕ) (pk : PK) : Command types := .reshare ⟨pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅))
/-- Corruptions, the choice, the change, one command to reshare, then the forger with unbounded time. -/
def spoiler (C : Finset Party) (i : Party) (c : S.Choice) (d : Change) (msg : Bytes) : Adversary S F T N :=
  around S F T N C c d fun t _ => call (Move.step (S := scheme F T N) i 0 (.inl (order T N t.pk))) >>= fun _ =>
    lifted F T N (breaker F T N t.pk msg)
/-- The same adversary in the dealt game. -/
def spoil (C : Finset Party) (i : Party) (msg : Bytes) : Adaptive.Adversary F T N := fun y =>
  falls F T N C.toList >>= fun _ => call (Move.step (S := scheme F T N) i 0 (.inl (order T N y.1.pk))) >>= fun _ =>
    lifted F T N (breaker F T N y.1.pk msg)
/-- After T - 1 corruptions and one refused command, the chance is 0 in the games as they stand. In the stricter games it is
the chance that the keys pass the test on errors, at each count and for each source, and 1 for the dealt count in the clear. -/
def Loss : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) i msg, #C + 1 = T → i ∉ C →
  (∀ j ∈ insert i C, j.val < N) →
  (∀ S c d, let A := spoiler S F T N C i c d msg
    Bounded F T N A 4 (#C + 1 + 2) ∧ (∀ m, forge S F T N m A = 0 ∧ Refused.forge S F T N m A = passes S c d) ∧
    ∀ test, forgeBy S F T N test A = 0 ∧ Refused.forgeBy S F T N test A = passes S c d) ∧
  Adaptive.forgeClear F T N (spoil F T N C i msg) = 0 ∧ Adaptive.Refused.forgeClear F T N (spoil F T N C i msg) = 1
end Graupel.Adaptive.After.Control
