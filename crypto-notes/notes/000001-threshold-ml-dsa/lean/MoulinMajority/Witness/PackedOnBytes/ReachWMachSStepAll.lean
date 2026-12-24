import MoulinMajority.Witness.OnBytes.HandStep
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSStep
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

theorem machs_arcs_none (tab : Wit.Tab kit) (z : GameState Tri) (lo : (Lows kit).σ) (l : Link Tri) (hn : l.n ≠ 1) :
    VWalk kit tab (z, lo) (stepArcs l) [] (z, lo) := by
  unfold stepArcs
  simp only [hn, false_and, decide_false, List.filter_false, List.mapM_nil]
  exact vwalk_ret kit tab _ _

theorem machs_step_inl (tab : Wit.Tab kit) (g : Oracles) (hT : oraTab kit tab = g) (l : Link Tri) (e : ℕ)
    (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (h1 : l.n ≠ 1) (h2 : l.n = 2 → l.seeds = [])
    (h23 : ¬ (l.n = 23 ∧ l.task matches .keygen _)) (z : GameState Tri) (lo : (Lows kit).σ) (y : Response Tri) (z' : GameState Tri)
    (hd : (y, z') ∈ (fixed g ((StepCall.reply e r { p with named := fun _ => none } 0 0).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed tab (Hop.raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  by_cases hn2 : l.n = 2
  · exact machs_step_plain tab g hT l e he r p h1 h2 (by omega) z lo y z' hd
  · refine hs_step kit tab z z' lo l r p e he hn2 (by intro h; apply h23; refine ⟨h.1, ?_⟩; have := h.2; revert this; cases l.task <;> simp) [] y
      (machs_arcs_none tab z lo l h1) ?_
    rw [hT]
    exact hd
end MoulinMajority.ByteMove.PkWit.R5
