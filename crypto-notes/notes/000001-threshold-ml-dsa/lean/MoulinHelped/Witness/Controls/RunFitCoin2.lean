import MoulinHelped.Witness.Controls.RunFitCoin
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem dealers_nodes3 : Find.Nodes t3.dealers.toFinset := Find.dealers_nodes ok3 t3_ok rfl
theorem dealers_card3 : #t3.dealers.toFinset = 3 := by rw [Find.dealers_card ok3 t3_ok rfl, t3_f]

theorem line_zero {l : Party G3 → Vals} {c cx : ℕ → Vals} (hc : ∀ i ∈ t3.dealers.toFinset, l i = curve 1 c (G3.point i))
    (hx : ∀ i ∈ t3.dealers.toFinset, l i = curve 1 cx (G3.point i)) : c 0 = cx 0 := by
  have h1 := Find.through_curve dealers_nodes3 (d := 1) (by rw [dealers_card3]; omega) c 0
  have h2 := Find.through_curve dealers_nodes3 (d := 1) (by rw [dealers_card3]; omega) cx 0
  rw [← Find.curve_zero 1 c, ← Find.curve_zero 1 cx, ← h1, ← h2]
  exact Find.through_congr (fun i hi => (hc i hi).symm.trans (hx i hi)) 0

theorem plainT_eq (T : Table G3) {cp : ℕ → Vals}
    (hc : ∀ j ∈ t3.dealtTo false, P0.points t3 j (heldT T j) false = curve 1 cp (G3.point j)) (n : ℕ) :
    plainT T n = (cp 0 n).1 := by
  have sub : ∀ j ∈ t3.core false, j ∈ t3.dealtTo false := fun j hj => by
    unfold Task.core at hj
    exact (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1
  have nodes : Find.Nodes (t3.core false) := ⟨((ok3.2 t3.committee).1.injOn).mono (fun j hj =>
    t3_ok.1 ((Find.seats_facts ok3 t3_ok rfl).2.2.2.2 false |>.2.2.2.1 j (sub j hj))), fun i _ => ok3.1 i⟩
  unfold plainT
  rw [Find.through_congr (v' := fun j => curve 1 cp (G3.point j)) (fun j hj => by rw [hc j (sub j hj)]) 0,
    Find.through_curve nodes (by rw [Find.core_card ok3 t3_ok rfl false, t3_f]; omega), Find.curve_zero]
theorem fit_seven (T : Table G3) : ∃ c, fit G3.point t3.dealers.toFinset t3.f (walkReply T 7 (walkFlows T 7)).list = some c ∧
    (wide (c 0)).1 = ofCoords (fun k : Fin 8 => plainT T (P0.signs + P0.masks + 16 + k)) := by
  obtain ⟨cp, hcp⟩ := plain_curve T
  have hl : ∀ i ∈ t3.dealers.toFinset, (walkReply T 7 (walkFlows T 7)).list i =
      curve 1 (fun k => Find.selCoin 16 false (cp k)) (G3.point i) := fun i hi => by
    show (sentBody (walkFlows T 7 i) (ownAt T 7 i)).entry i = _
    rw [entry_seven, if_pos hi, hcp i (List.mem_toFinset.1 hi),
      Find.curve_lin (Find.selCoin 16 false) (Find.selCoin_smul 16 false)]
  have hex : ∃ c : ℕ → Vals, ∀ i ∈ t3.dealers.toFinset,
      (walkReply T 7 (walkFlows T 7)).list i = curve t3.f c (G3.point i) := ⟨_, fun i hi => by rw [t3_f]; exact hl i hi⟩
  refine ⟨hex.choose, dif_pos hex, ?_⟩
  have h0 := line_zero (fun i hi => hex.choose_spec i hi) hl
  rw [h0]
  simp only [P0_signs, show P0.masks = 0 from rfl, zero_add, plainT_eq T hcp]
  simp [wide, Find.selCoin]
theorem flows_eight (T : Table G3) (hB : ¬ BadT T) (j : Party G3) : ∃ s k, walkFlows T 8 j = .send s k := by
  obtain ⟨c, hfit⟩ := fit_three T
  obtain ⟨c5, hfit5⟩ := fit_five T
  obtain ⟨c7, hfit7, hv⟩ := fit_seven T
  have h22 : ∀ e ∈ Icc 1 P0.k2, (wide (c7 0)).1 ≠ (e : Kp) := fun e he h => hB ⟨e, he, hv ▸ h⟩
  obtain ⟨K, hK, -⟩ := flows_three_eq T j
  rw [flows_succ, flows_succ, flows_succ, flows_succ, flows_succ, hK]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  simp only [PartySteps.bind]
  rw [hfit7]
  simp only [PartySteps.bind]
  rw [show require _ = (PartySteps.done () : PreCommit G3 Unit) from if_pos h22]
  simp only [PartySteps.bind]
  exact ⟨_, _, rfl⟩
end MoulinHelped.Ablation.Game.Fit
