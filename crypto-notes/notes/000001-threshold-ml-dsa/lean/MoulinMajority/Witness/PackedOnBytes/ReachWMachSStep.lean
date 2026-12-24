import MoulinMajority.Witness.OnBytes.HandCore
import MoulinMajority.Witness.OnBytes.HandWalk
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

theorem machs_step_plain (tab : Wit.Tab kit) (g : Oracles) (hT : oraTab kit tab = g) (l : Link Tri) (e : ℕ)
    (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (h1 : l.n ≠ 1) (h2 : l.n = 2 → l.seeds = []) (h23 : l.n ≠ 23)
    (z : GameState Tri) (lo : (Lows kit).σ) (y : Response Tri) (z' : GameState Tri)
    (hd : (y, z') ∈ (fixed g ((StepCall.reply e r { p with named := fun _ => none } 0 0).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed tab (Hop.raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  apply handler_of_vwalk
  rw [hand_vault_step l e he r p h1 h2 h23]
  refine vwalk_ask kit tab (y := Sum.inl (StepCall.reply e r { p with named := fun _ => none } (fun _ => 0) 0)) (r := y)
    (st' := (z', lo)) ?_ (vwalk_ret kit tab _ _)
  apply lowH_bare_point
  rw [hT]
  exact hd
end MoulinMajority.ByteMove.PkWit.R5
