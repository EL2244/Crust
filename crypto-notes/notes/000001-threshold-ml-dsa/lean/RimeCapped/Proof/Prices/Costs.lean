import RimeCapped.Proof.Prices.Cosets
import Rime.Proof.Lemmas.Renyi.Resp
/-! # The clipped mass and the costs do not fall as the shift grows -/
noncomputable section
namespace RimeCapped
open Classical Real Common MeasureTheory ProbabilityTheory Set
open Rime.Lemmas.Renyi
variable {ρ : Row} {κ : Choice} {H : ℝ → ℝ}

/-- A convex function that is 0 up to 0, does not fall, and grows at most linearly. -/
structure Ramp (H : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ H
  mono : Monotone H
  nonneg : ∀ y, 0 ≤ H y
  zero : ∀ y ≤ 0, H y = 0
  bound : ∃ c, ∀ y, H y ≤ c * |y|
/-- The part of the Rényi moment of order a that comes from a clipped ratio e^y. -/
def clipped (a y : ℝ) : ℝ := if 0 < y then exp (-a * y) - 1 + a * y else 0
/-- The mean of H(Θ). -/
def Choice.meanOf (κ : Choice) (M : ℝ) (H : ℝ → ℝ) (ν : ℝ) : ℝ := ∫ z, H (κ.wide M ν z) ∂gaussianReal 0 1

theorem ramp_max : Ramp fun y => max y 0 :=
  ⟨Resp.convexOn_posPart, fun _ _ h => max_le_max_right 0 h, fun _ => le_max_right _ _, fun _ h => max_eq_right h,
    1, fun y => by rw [one_mul]; exact max_le (le_abs_self y) (abs_nonneg y)⟩
theorem clipped_eq (a : ℝ) : clipped a = Resp.Ft2 a 1 := funext fun y => by simp [clipped, Resp.Ft2]
theorem ramp_clipped {a : ℝ} (ha : 0 ≤ a) : Ramp (clipped a) := by
  refine ⟨?_, ?_, fun y => ?_, fun y h => if_neg h.not_gt, a, fun y => ?_⟩
  · rw [clipped_eq]; exact Resp.convexOn_Ft2 (by linarith)
  · rw [clipped_eq]; exact Resp.monotone_Ft2 ha
  · rw [clipped_eq]; exact Resp.Ft2_nonneg _ _ _
  · unfold clipped
    split_ifs with h
    · have : exp (-a * y) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      rw [abs_of_pos h]; linarith
    · positivity

theorem Ramp.integrable (h : Ramp H) (κ : Choice) (M ν : ℝ) : Integrable (fun z => H (κ.wide M ν z)) (gaussianReal 0 1) := by
  obtain ⟨c, hc⟩ := h.bound
  have m : Measurable fun z => κ.wide M ν z := by unfold Choice.wide; fun_prop
  have i : Integrable (fun z => κ.wide M ν z) (gaussianReal 0 1) :=
    (((Resp.integrable_id_std.const_mul ν).div_const _).add (integrable_const _)).sub (integrable_const _)
  exact (i.abs.const_mul c).mono' (h.mono.measurable.comp m).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [norm_of_nonneg (h.nonneg _)]; exact hc _)
theorem Ramp.ofReal_meanOf (h : Ramp H) (κ : Choice) (M ν : ℝ) :
    ENNReal.ofReal (κ.meanOf M H ν) = ∫⁻ z, .ofReal (H (κ.wide M ν z)) ∂gaussianReal 0 1 :=
  ofReal_integral_eq_lintegral_ofReal (h.integrable κ M ν) (ae_of_all _ fun _ => h.nonneg _)
theorem Ramp.meanOf_nonneg (h : Ramp H) (κ : Choice) (M ν : ℝ) : 0 ≤ κ.meanOf M H ν := integral_nonneg fun _ => h.nonneg _
/-- A wider centred normal value is larger in the convex order, and the mean of Θ grows. -/
theorem Ramp.meanOf_mono (h : Ramp H) (hz : κ.ζ' < 1) (M : ℝ) {ν ν' : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ν') :
    κ.meanOf M H ν ≤ κ.meanOf M H ν' := by
  rcases l.eq_or_lt with rfl | l
  · exact le_rfl
  have r : 0 < √(1 - κ.ζ') := sqrt_pos.2 (sub_pos.2 hz)
  have e (ν z : ℝ) : κ.wide M ν z = ν ^ 2 / 2 - log M + ν / √(1 - κ.ζ') * (z / (1 : NNReal)) := by
    rw [Choice.wide, NNReal.coe_one]; ring
  rw [← ENNReal.ofReal_le_ofReal_iff (h.meanOf_nonneg κ M ν'), h.ofReal_meanOf, h.ofReal_meanOf]
  simp only [e]
  exact Resp.gauss_convex_mono h.convex h.nonneg h.mono 1 (div_nonneg h0 r.le) (div_le_div_of_nonneg_right l.le r.le)
    (div_pos (h0.trans_lt l) r) (by gcongr)

theorem Fit.eps_le_narrow (F : Fit ρ κ) : κ.ε ≤ κ.narrow := by
  obtain ⟨⟨h0, h1, -⟩, ⟨e0, -⟩, ⟨z0, z1⟩, -⟩ := F.smoothing
  have r : √κ.ζ' ≤ 1 := sqrt_le_one.2 z1.le
  have p : 0 < 1 - κ.ζ := sub_pos.2 h1
  rw [Choice.narrow, le_div_iff₀ (sqrt_pos.2 z0)]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (r.trans (one_le_exp (by positivity))) e0) (by positivity)
theorem Fit.e1_le_en (F : Fit ρ κ) : κ.e1 ≤ κ.en :=
  div_le_div_of_nonneg_right (add_le_add le_rfl F.eps_le_narrow) (sub_pos.2 F.eps_lt_one).le
theorem Fit.one_le_en (F : Fit ρ κ) : 1 ≤ κ.en := F.one_le_e1.trans F.e1_le_en

theorem clip_eq (M ν : ℝ) : κ.clip M ν = κ.en * (κ.meanOf M (max · 0) ν + M * κ.d0) := rfl
theorem releaseCost_eq (M ν : ℝ) : κ.releaseCost M ν = min (exp (2 * κ.a * κ.clip M ν) * κ.en * M *
    (1 / M * κ.meanOf M (clipped κ.a) ν + κ.a ^ 2 * κ.d0 ^ 2 * M * exp (ν ^ 2) / 2)) (-κ.a * log (1 - κ.clip M ν)) := rfl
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
end RimeCapped
