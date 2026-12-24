import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordS1Tie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_spawn (_hR : Reach k M) (d : Drawn) (h : Party G) (ro hedge : Bytes) (c : ℕ) (f : Fault)
    (hG : G.Ok := by assumption) : StepKeeps k N fin out last pq r M d (.spawn h ro hedge c f) :=
  fun _ _ _ _ u ht _ => spawn_step r hG d h ro hedge c f u ht
end Refine.MoulinMajorityFull
