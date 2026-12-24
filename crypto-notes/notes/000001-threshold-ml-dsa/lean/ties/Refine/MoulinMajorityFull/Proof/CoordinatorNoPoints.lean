import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
open Moulin.Engine
namespace Refine.MoulinMajorityFull.Coordinator
open MoulinMajority
theorem points_runState {G : Setup} (t : MoulinMajority.Task G) (P : Plan) (i : Party G) (b) (D : RunState G) : P.points t i (role.own D) b = 0 := by
  have n0 : nth (0 : Fin (2 ^ 21) → Twin) = 0 := funext fun n => by unfold nth; split <;> rfl
  show P.points t i ⟨0, 0, 0⟩ b = 0
  unfold Plan.points
  split_ifs
  · funext n
    simp [PartyState.curve, Plan.outputs, n0, through, MoulinMajority.cut]
  · rfl
end Refine.MoulinMajorityFull.Coordinator
