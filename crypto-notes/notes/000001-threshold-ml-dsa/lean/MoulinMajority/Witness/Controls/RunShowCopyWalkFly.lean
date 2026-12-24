import MoulinMajority.Witness.Controls.RunShowCopyWalk
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem fly2 : FlyTwo := by
  intro T δ j
  have hn : t3.receivers = ∅ := rfl
  have e : Witness.after t3 j (LC t3 T δ walkR 2) = t3.plan.engine t3 j := by
    show (t3.plan.party t3 j).after ((LC t3 T δ walkR 2).map fun r => (r, r.list)) = _
    unfold Plan.party
    rw [if_neg (show ¬ t3.slots ≠ 0 from fun h => h rfl)]
    simp only [LC, replies, List.nil_append, List.singleton_append, List.map_cons, List.map_nil]
    simp only [exchange, bind, PartySteps.bind, PartySteps.after_fly_cons]
    rw [if_pos hn]
    simp only [PartySteps.after_nil]
  rw [e]
  unfold Plan.engine
  exact ⟨_, _, rfl⟩
theorem copyPays_show_done : CopyPays own false := fun T δ hb => copyPays_show' planned fly2 T δ hb
end MoulinMajority.Ablation.Game
