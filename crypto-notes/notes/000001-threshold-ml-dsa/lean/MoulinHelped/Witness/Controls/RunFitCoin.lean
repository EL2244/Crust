import MoulinHelped.Proof.Findings.RunCoin
import MoulinHelped.Witness.Controls.RunFitBridge
import MoulinHelped.Witness.Controls.RunFitPlain
import MoulinHelped.Witness.Controls.RunFitRuns
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem coin_values0 (j : Party G3) (ow : PartyState G3) (k : ℕ) (w : Bool) :
    narrow (P0.quad (P0.eval t3 j ow) k, if w then (wide (P0.points t3 j ow false)).2 else 0) =
      Find.selCoin (P0.signs + P0.masks + k) w (P0.points t3 j ow false) := by
  funext n
  cases w <;> ext <;> simp [narrow, Plan.quad, Find.selCoin, Plan.eval, cell, wide, Moulin.Engine.nth]

theorem coin_line (T : Table G3) (S : ℕ) (w : Bool) : ∃ cx : ℕ → Vals, ∀ j ∈ t3.dealers.toFinset,
    Find.selCoin S w (P0.points t3 j (heldT T j) false) = curve 1 cx (G3.point j) := by
  obtain ⟨c, hc⟩ := plain_curve T
  refine ⟨fun k => Find.selCoin S w (c k), fun j hj => ?_⟩
  have hs : j ∈ t3.dealtTo false := List.mem_toFinset.1 hj
  rw [hc j hs, Find.curve_lin (Find.selCoin S w) (Find.selCoin_smul S w)]
theorem entry_three (T : Table G3) (i : Party G3) : (sentBody (walkFlows T 3 i) (ownAt T 3 i)).entry i =
    if i ∈ t3.dealers.toFinset then Find.selCoin 0 true (P0.points t3 i (heldT T i) false) else 0 := by
  obtain ⟨K, hK, -⟩ := flows_three_eq T i
  rw [hK, show ownAt T 3 i = heldT T i from rfl]
  have e := coin_values0 i (heldT T i) 0 true
  simp only [P0_signs, show P0.masks = 0 from rfl, if_true, add_zero] at e
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, sentBody]
  by_cases h : i ∈ t3.dealers.toFinset
  · simp only [if_pos h]; exact e
  · simp only [if_neg h]
theorem t3_f : t3.f = 1 := rfl

theorem flows_four (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 4 j = .send s k := by
  obtain ⟨cx, hcx⟩ := coin_line T 0 true
  have hex : ∃ c : ℕ → Vals, ∀ i ∈ t3.dealers.toFinset,
      (walkReply T 3 (walkFlows T 3)).list i = curve t3.f c (G3.point i) :=
    ⟨cx, fun i hi => by
      show (sentBody (walkFlows T 3 i) (ownAt T 3 i)).entry i = _
      rw [entry_three, if_pos hi, t3_f]; exact hcx i hi⟩
  have hfit : fit G3.point t3.dealers.toFinset t3.f (walkReply T 3 (walkFlows T 3)).list = some hex.choose := dif_pos hex
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, hK]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [PartySteps.bind, pure, foldRound, exchange, bind]
  exact ⟨_, _, rfl⟩
theorem fit_three (T : Table G3) : ∃ c, fit G3.point t3.dealers.toFinset t3.f (walkReply T 3 (walkFlows T 3)).list = some c := by
  obtain ⟨cx, hcx⟩ := coin_line T 0 true
  have hex : ∃ c : ℕ → Vals, ∀ i ∈ t3.dealers.toFinset,
      (walkReply T 3 (walkFlows T 3)).list i = curve t3.f c (G3.point i) :=
    ⟨cx, fun i hi => by
      show (sentBody (walkFlows T 3 i) (ownAt T 3 i)).entry i = _
      rw [entry_three, if_pos hi, t3_f]; exact hcx i hi⟩
  exact ⟨_, dif_pos hex⟩

theorem flows_five (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 5 j = .send s k := by
  obtain ⟨c, hfit⟩ := fit_three T
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, flows_succ, hK]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [PartySteps.bind, pure, foldRound, exchange, bind]
  exact ⟨_, _, rfl⟩
theorem entry_five (T : Table G3) (i : Party G3) : (sentBody (walkFlows T 5 i) (ownAt T 5 i)).entry i =
    if i ∈ t3.dealers.toFinset then Find.selCoin 8 false (P0.points t3 i (heldT T i) false) else 0 := by
  obtain ⟨c, hfit⟩ := fit_three T
  obtain ⟨K, hK, -⟩ := flows_three_eq T i
  rw [flows_succ, flows_succ, hK, show ownAt T 5 i = heldT T i from rfl]
  have e := coin_values0 i (heldT T i) 8 false
  simp only [P0_signs, show P0.masks = 0 from rfl, Bool.false_eq_true, if_false, zero_add] at e
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind, sentBody]
  by_cases h : i ∈ t3.dealers.toFinset
  · simp only [if_pos h]; exact e
  · simp only [if_neg h]

theorem fit_five (T : Table G3) : ∃ c, fit G3.point t3.dealers.toFinset t3.f (walkReply T 5 (walkFlows T 5)).list = some c := by
  obtain ⟨cx, hcx⟩ := coin_line T 8 false
  have hex : ∃ c : ℕ → Vals, ∀ i ∈ t3.dealers.toFinset,
      (walkReply T 5 (walkFlows T 5)).list i = curve t3.f c (G3.point i) :=
    ⟨cx, fun i hi => by
      show (sentBody (walkFlows T 5 i) (ownAt T 5 i)).entry i = _
      rw [entry_five, if_pos hi, t3_f]; exact hcx i hi⟩
  exact ⟨_, dif_pos hex⟩

theorem flows_six (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 6 j = .send s k := by
  obtain ⟨c, hfit⟩ := fit_three T
  obtain ⟨c5, hfit5⟩ := fit_five T
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, flows_succ, flows_succ, hK]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  simp only [PartySteps.bind]
  exact ⟨_, _, rfl⟩
theorem flows_seven (T : Table G3) (j : Party G3) : ∃ s k, walkFlows T 7 j = .send s k := by
  obtain ⟨c, hfit⟩ := fit_three T
  obtain ⟨c5, hfit5⟩ := fit_five T
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, flows_succ, flows_succ, flows_succ, hK]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  simp only [PartySteps.bind]
  exact ⟨_, _, rfl⟩

theorem entry_seven (T : Table G3) (i : Party G3) : (sentBody (walkFlows T 7 i) (ownAt T 7 i)).entry i =
    if i ∈ t3.dealers.toFinset then Find.selCoin 16 false (P0.points t3 i (heldT T i) false) else 0 := by
  obtain ⟨c, hfit⟩ := fit_three T
  obtain ⟨c5, hfit5⟩ := fit_five T
  obtain ⟨K, hK, -⟩ := flows_three_eq T i
  rw [flows_succ, flows_succ, flows_succ, flows_succ, hK, show ownAt T 7 i = heldT T i from rfl]
  have e := coin_values0 i (heldT T i) 16 false
  simp only [P0_signs, show P0.masks = 0 from rfl, Bool.false_eq_true, if_false, zero_add] at e
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  simp only [PartySteps.bind, sentBody]
  by_cases h : i ∈ t3.dealers.toFinset
  · simp only [if_pos h]; exact e
  · simp only [if_neg h]
end MoulinHelped.Ablation.Game.Fit
