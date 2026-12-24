import RobustTools.Statement.Keys
import Common.Tools.StatDist
/-! Two ways to use a game with fouls. -/
noncomputable section
namespace RobustTools.Proof
open Classical Common
open scoped ENNReal

theorem withinUse : WithinUse := fun α σ real ideal foul ε δ h => by
  refine ⟨fun hδ top => statDist_le_toReal top (excess_le_of_means fun F hF => (h F hF).trans ?_), fun flag k F hF => ?_⟩
  · rw [mean_map, add_comm ε, ← add_assoc]
    refine add_le_add_left (le_trans ?_ (add_le_add_right hδ _)) _
    rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    split_ifs with c
    · exact (ind_pos c).ge.trans le_add_self
    · exact le_self_add
  · refine (h _ fun a => by split_ifs; exacts [le_rfl, hF a]).trans (add_le_add_left (mean_mono _ fun r hr => ?_) _)
    by_cases c : foul r.2
    · rw [if_pos c, if_pos (k r hr c)]
    · rw [if_neg c]

end RobustTools.Proof
