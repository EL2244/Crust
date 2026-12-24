import Refine.MoulinMajorityFull.Proof.RelayState
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games
variable {G : MoulinMajority.Setup}

def RunParts (e : RunOf G) : Prop :=
  (e.kind = 1 → e.parts.getD 1 [] = [1] ∧ e.parts.getD 3 [] = e.committee ∧ e.origin = []) ∧
  (e.kind = 4 → e.parts.getD 1 [] = [3] ∧ e.parts.getD 5 [] = e.origin ∧ e.parts.getD 6 [] = e.new)
end Refine.MoulinMajorityFull
