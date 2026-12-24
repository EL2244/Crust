import MoulinMajority.Witness.Controls.RunFitWalk
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem t3_new : t3.receivers = ∅ := rfl

theorem flows_zero (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 0 j = .send s k := ⟨_, _, rfl⟩

theorem flows_one (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 1 j = .send s k := by
  simp only [walkFlows, feed, noFit, memberC, exchange, bind, PartySteps.bind]
  exact ⟨_, _, rfl⟩

theorem flows_two (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 2 j = .send s k := by
  simp only [walkFlows, feed, noFit, memberC, exchange, bind, PartySteps.bind, t3_new, if_true]
  exact ⟨_, _, rfl⟩
theorem first_req (r : Broadcast G3) (hr : r.audited = ∅) : (∀ n < P0.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧
    #r.audited = t3.attempts ∧ r.audited ⊆ range (2 * t3.attempts) :=
  ⟨fun n hn => absurd hn (by simp [P0_signs]), by simp [hr]; rfl, by simp [hr]⟩

theorem walkReply_audited (T : Table G3) (n : ℕ) (fl : Party G3 → PreCommit G3 (PrepResult G3)) :
    (walkReply T n fl).audited = ∅ := rfl

theorem flows_three (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 3 j = .send s k := by
  simp only [walkFlows, feed, noFit, memberC, exchange, bind, PartySteps.bind, if_neg (show ¬ t3.slots ≠ 0 from fun h => h rfl), t3_new,
    if_true, engineC]
  rw [show require _ = (PartySteps.done () : PreCommit G3 Unit) from if_pos (first_req _ (walkReply_audited _ _ _))]
  simp only [PartySteps.bind, P0_run, Plan.openings, checkF, openCoin, listing, exchange, Functor.map, bind]
  exact ⟨_, _, rfl⟩
theorem flows_three_eq (T : Table G3) (j : Party G3) : ∃ K : Unit → PreCommit G3 (PrepResult G3),
    walkFlows T 3 j = (checkF false P0 t3 j [] 4 >>= K) ∧
      ∀ u, ∃ s k, K u = .send s k ∧ s = { echo := t3.parties, step := .commit } ∧ ∀ r l, ∃ κ, k r l = .done κ := by
  simp only [walkFlows, feed, noFit, memberC, exchange, bind, PartySteps.bind, if_neg (show ¬ t3.slots ≠ 0 from fun h => h rfl), t3_new,
    if_true, engineC]
  rw [show require _ = (PartySteps.done () : PreCommit G3 Unit) from if_pos (first_req _ (walkReply_audited _ _ _))]
  simp only [PartySteps.bind, P0_run, Plan.openings]
  refine ⟨_, rfl, fun u => ⟨_, _, rfl, rfl, fun r l => ⟨_, rfl⟩⟩⟩
end MoulinMajority.Ablation.Game.Fit
