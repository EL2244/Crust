import RimeCapped.Levers.Proof.Prices.Cosets
import RimeCapped.Proof.Prices.Costs
/-! # The clipped mass and the costs do not fall as the shift grows -/
noncomputable section
namespace RimeCapped.Levers
open Classical Real Common MeasureTheory ProbabilityTheory Set
open Rime.Lemmas.Renyi
variable {ρ : Row} {κ : Choice}

theorem Fit.eps_le_narrow (F : Fit ρ κ) : κ.ε ≤ κ.narrow := by
  obtain ⟨⟨h0, h1, -⟩, ⟨e0, -⟩, ⟨z0, z1⟩, -⟩ := F.smoothing
  have r : √κ.ζ' ≤ 1 := sqrt_le_one.2 z1.le
  have p : 0 < 1 - κ.ζ := sub_pos.2 h1
  rw [Choice.narrow, le_div_iff₀ (sqrt_pos.2 z0)]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (r.trans (one_le_exp (by positivity))) e0) (by positivity)
theorem Fit.e1_le_en (F : Fit ρ κ) : κ.e1 ≤ κ.en :=
  div_le_div_of_nonneg_right (add_le_add le_rfl F.eps_le_narrow) (sub_pos.2 F.eps_lt_one).le
theorem Fit.one_le_en (F : Fit ρ κ) : 1 ≤ κ.en := F.one_le_e1.trans F.e1_le_en

theorem Fit.clip_nonneg (F : Fit ρ κ) (ν : ℝ) : 0 ≤ κ.clip ρ.M ν := by
  obtain ⟨hM, -, -, -, -, d0, -⟩ := F.orders
  have := ramp_max.meanOf_nonneg κ ρ.M ν; have := F.one_le_en
  rw [clip_eq]; positivity
theorem Fit.clip_mono (F : Fit ρ κ) {ν ν' : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ν') : κ.clip ρ.M ν ≤ κ.clip ρ.M ν' :=
  mul_le_mul_of_nonneg_left (add_le_add (ramp_max.meanOf_mono F.smoothing.2.2.1.2 _ h0 l) le_rfl) (zero_le_one.trans F.one_le_en)
theorem Fit.clip_le (F : Fit ρ κ) {ν : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ρ.level ρ.Z) : κ.clip ρ.M ν ≤ 1 / 2 :=
  (F.clip_mono h0 l).trans F.orders.2.2.2.2.2.2
theorem Fit.flagCost_nonneg (F : Fit ρ κ) (ν : ℝ) : 0 ≤ κ.flagCost ρ.M ν := by
  have := sub_pos.2 F.orders.1
  unfold Choice.flagCost; positivity
theorem Fit.flagCost_mono (F : Fit ρ κ) {ν ν' : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ν') : κ.flagCost ρ.M ν ≤ κ.flagCost ρ.M ν' := by
  have := sub_pos.2 F.orders.1; have := F.clip_mono h0 l; have := F.clip_nonneg ν; have := F.one_le_en
  have := F.smoothing.2.1.1; have : 0 ≤ κ.a := zero_le_two.trans F.orders.2.1
  unfold Choice.flagCost
  dsimp only
  gcongr
theorem Fit.releaseCost_nonneg (F : Fit ρ κ) {ν : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ρ.level ρ.Z) : 0 ≤ κ.releaseCost ρ.M ν := by
  have a0 : 0 ≤ κ.a := zero_le_two.trans F.orders.2.1
  have := (ramp_clipped a0).meanOf_nonneg κ ρ.M ν; have := F.one_le_en; have := F.orders.1
  rw [releaseCost_eq]
  refine le_min (by positivity) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 a0) (log_nonpos ?_ ?_))
  · linarith [F.clip_le h0 l]
  · linarith [F.clip_nonneg ν]
theorem Fit.releaseCost_mono (F : Fit ρ κ) {ν ν' : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ν') (l' : ν' ≤ ρ.level ρ.Z) :
    κ.releaseCost ρ.M ν ≤ κ.releaseCost ρ.M ν' := by
  have a0 : 0 ≤ κ.a := zero_le_two.trans F.orders.2.1
  have := (ramp_clipped a0).meanOf_nonneg κ ρ.M ν; have := F.one_le_en; have := F.orders.1
  have := (ramp_clipped a0).meanOf_mono F.smoothing.2.2.1.2 ρ.M h0 l; have := F.clip_mono h0 l
  have := F.clip_le (h0.trans l) l'
  rw [releaseCost_eq, releaseCost_eq]
  refine min_le_min (by gcongr) (mul_le_mul_of_nonpos_left (log_le_log (by linarith) (by linarith)) (neg_nonpos.2 a0))
theorem Fit.level_nonneg (F : Fit ρ κ) : ∀ z ≤ ρ.Z, 0 ≤ ρ.level z
  | 0, _ => F.levels.1
  | z + 1, h => (F.level_nonneg z (Nat.le_of_succ_le h)).trans (F.levels.2 z h).1
theorem Fit.costs (F : Fit ρ κ) :
    ∀ f ∈ [κ.clip ρ.M, κ.flagCost ρ.M, κ.releaseCost ρ.M], MonotoneOn f (Icc 0 (ρ.level ρ.Z)) ∧ 0 ≤ f 0 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨fun _ h _ _ l => F.clip_mono h.1 l, F.clip_nonneg 0⟩, ⟨fun _ h _ _ l => F.flagCost_mono h.1 l, F.flagCost_nonneg 0⟩,
    fun _ h _ h' l => F.releaseCost_mono h.1 l h'.2, F.releaseCost_nonneg le_rfl (F.level_nonneg _ le_rfl)⟩
end RimeCapped.Levers
