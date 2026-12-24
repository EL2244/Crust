import LowerBounds.Reject.Rests.Proof.Anova
import LowerBounds.Reject.Rests.Proof.PointKeep
/-! # The bound at fixed hidden values -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Early Anova
open scoped ENNReal NNReal InnerProductSpace

namespace Point
variable {α : Type} [Fintype α]

theorem pair_law {ν s t : Euc α} (h1 : ‖ν‖ ^ 2 = 1) (h2 : ⟪ν, s⟫_ℝ = 0) (h3 : ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1) :
    ((normal α).prod (normal α)).map (fun p => (⟪ν, p.1⟫_ℝ, ⟪s, p.1⟫_ℝ + ⟪t, p.2⟫_ℝ)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm : Measurable fun p : Euc α × Euc α => (⟪ν, p.1⟫_ℝ, ⟪s, p.1⟫_ℝ + ⟪t, p.2⟫_ℝ) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := (normal α).prod (normal α)) hm.aemeasurable).2 inferInstance
  refine charFun_eq_prod_iff.1 fun u => ?_
  rw [Measure.map_map (by fun_prop) hm, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    Char.two (u.ofLp.1 • ν + u.ofLp.2 • s) (u.ofLp.2 • t) fun x => by
      rw [WithLp.prod_inner_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm ν, real_inner_comm s, real_inner_comm t]; simp; ring,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, h1, h2]
  rw [show u.ofLp.1 ^ 2 * 1 + 2 * (u.ofLp.2 * (u.ofLp.1 * 0)) + u.ofLp.2 ^ 2 * ‖s‖ ^ 2 + u.ofLp.2 ^ 2 * ‖t‖ ^ 2 =
    u.ofLp.1 ^ 2 + u.ofLp.2 ^ 2 by linear_combination u.ofLp.2 ^ 2 * h3]
  congr 1; push_cast; ring

/-- The weight: one over the tail above `K`, and 0 elsewhere. -/
def cutAt (ν : Euc α) (K : ℝ) : Euc α → ℝ := {z | K < ⟪ν, z⟫_ℝ}.indicator fun _ => 1 / tail K

theorem half (ν : Euc α) (K : ℝ) : MeasurableSet {z : Euc α | K < ⟪ν, z⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)

theorem cutAt_memLp (ν : Euc α) (K : ℝ) : MemLp (cutAt ν K) 2 (normal α) := (memLp_const _).indicator (half ν K)

theorem cutAt_mean {ν : Euc α} (hν : ‖ν‖ ^ 2 = 1) (K : ℝ) : ∫ z, cutAt ν K z ∂normal α = 1 := by
  rw [cutAt, integral_indicator_const _ (half ν K), chance_eq one_pos hν, sqrt_one, div_one, smul_eq_mul,
    mul_one_div_cancel (tail_pos K).ne']

theorem cutAt_both {ν : Euc α} (hν : ‖ν‖ ^ 2 = 1) (K : ℝ) (U : Submodule ℝ (Euc α)) :
    ∫ p, cutAt ν K p.1 * cutAt ν K (mix U p.1 p.2) ∂(normal α).prod (normal α) = both K (‖Uᗮ.starProjection ν‖ ^ 2) := by
  have sp := U.norm_sq_eq_add_norm_sq_starProjection ν
  have i1 : ⟪ν, Uᗮ.starProjection ν⟫_ℝ = ‖Uᗮ.starProjection ν‖ ^ 2 := by
    rw [← Gap.inner_proj, real_inner_self_eq_norm_sq]
  set ϱ := ‖Uᗮ.starProjection ν‖ ^ 2 with hϱ
  have h0 : 0 ≤ ϱ := sq_nonneg _
  have h1 : ϱ ≤ 1 := by linarith [sq_nonneg ‖U.starProjection ν‖]
  have hq : √(1 - ϱ ^ 2) ^ 2 = 1 - ϱ ^ 2 := sq_sqrt (by nlinarith)
  obtain ⟨s, t, a1, a2, a3, a4⟩ : ∃ s t : Euc α, ⟪ν, s⟫_ℝ = 0 ∧ ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1 ∧
      √(1 - ϱ ^ 2) • s = Uᗮ.starProjection ν - ϱ • ν ∧ √(1 - ϱ ^ 2) • t = U.starProjection ν := by
    rcases h1.eq_or_lt with e | e
    · have z : U.starProjection ν = 0 := by
        rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero]; linarith
      exact ⟨0, ν, by simp, by simpa using hν, by simp [e, Submodule.starProjection_orthogonal_val, z], by simp [e, z]⟩
    · have hp : 0 < √(1 - ϱ ^ 2) := sqrt_pos.2 (by nlinarith)
      refine ⟨(√(1 - ϱ ^ 2))⁻¹ • (Uᗮ.starProjection ν - ϱ • ν), (√(1 - ϱ ^ 2))⁻¹ • U.starProjection ν, ?_, ?_,
        smul_inv_smul₀ hp.ne' _, smul_inv_smul₀ hp.ne' _⟩
      · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, i1, real_inner_self_eq_norm_sq, hν]; ring
      · have : (1 - ϱ ^ 2) ≠ 0 := hq ▸ (pow_pos hp 2).ne'
        simp only [norm_smul, mul_pow, norm_sub_sq_real, real_inner_smul_right, real_inner_comm ν, i1, Real.norm_eq_abs,
          sq_abs, inv_pow, hq, hν, ← hϱ]
        rw [show ‖U.starProjection ν‖ ^ 2 = 1 - ϱ by linarith]
        field_simp; ring
  have e : ∀ p : Euc α × Euc α, ⟪ν, mix U p.1 p.2⟫_ℝ = ϱ * ⟪ν, p.1⟫_ℝ + √(1 - ϱ ^ 2) * (⟪s, p.1⟫_ℝ + ⟪t, p.2⟫_ℝ) := fun p => by
    rw [real_inner_comm, inner_mix, mul_add, ← real_inner_smul_left s, ← real_inner_smul_left t, a3, a4, inner_sub_left,
      real_inner_smul_left, ← Submodule.starProjection_orthogonal_val, real_inner_comm p.1 (Uᗮ.starProjection ν),
      real_inner_comm p.2 (U.starProjection ν)]
    ring
  have hS : MeasurableSet {p : ℝ × ℝ | K < p.1 ∧ K < ϱ * p.1 + √(1 - ϱ ^ 2) * p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const
      ((measurable_fst.const_mul ϱ).add (measurable_snd.const_mul _)))
  have hm : Measurable fun p : Euc α × Euc α => (⟪ν, p.1⟫_ℝ, ⟪s, p.1⟫_ℝ + ⟪t, p.2⟫_ℝ) := by fun_prop
  rw [both, ← pair_law hν a1 a2, map_measureReal_apply hm hS, div_eq_mul_one_div, ← smul_eq_mul,
    ← integral_indicator_const _ (hm hS)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [cutAt, Set.indicator, Set.mem_ofPred_eq, Set.mem_preimage, e]
  by_cases b1 : K < ⟪ν, p.1⟫_ℝ <;> by_cases b2 : K < ϱ * ⟪ν, p.1⟫_ℝ + √(1 - ϱ ^ 2) * (⟪s, p.1⟫_ℝ + ⟪t, p.2⟫_ℝ) <;>
    simp only [b1, b2, if_true, if_false, and_self, and_false, false_and, mul_zero, zero_mul]
  ring

/-- The weighted mean of the root of the density. -/
theorem weigh {ν δ : Euc α} (hν : ‖ν‖ ^ 2 = 1) {Φ : Euc α → ℝ} (hΦ : ∀ z, Φ z ≤ exp (⟪δ, z⟫_ℝ - ‖δ‖ ^ 2 / 2)) (K : ℝ)
    (hi : Integrable (fun z => cutAt ν K z * √(Φ z)) (normal α)) :
    ∫ z, cutAt ν K z * √(Φ z) ∂normal α ≤ exp (-‖δ‖ ^ 2 / 8) * (tail (K - ⟪ν, δ⟫_ℝ / 2) / tail K) := by
  have ht := tail_pos K
  have c0 : ∀ z, 0 ≤ cutAt ν K z := fun z => Set.indicator_nonneg (fun _ _ => by positivity) z
  have h := shifted hν ((1 / 2 : ℝ) • δ) K
  rw [real_inner_smul_right, show 1 / 2 * ⟪ν, δ⟫_ℝ = ⟪ν, δ⟫_ℝ / 2 by ring] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_pos _).le (div_nonneg (tail_pos _).le ht.le)),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_nonneg (c0 z) (sqrt_nonneg _)), ← mul_div_assoc,
    mul_div_right_comm, ENNReal.ofReal_mul (by positivity), ← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (half ν K)]
  refine lintegral_mono fun z => ?_
  by_cases hz : K < ⟪ν, z⟫_ℝ
  · simp only [cutAt, Set.indicator, Set.mem_ofPred_eq, if_pos hz]
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm, mul_one_div, div_mul_eq_mul_div, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (sqrt_le_iff.2 ⟨(exp_pos _).le, (hΦ z).trans_eq ?_⟩) ht.le)
    rw [← exp_nat_mul, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1; push_cast; ring
  · simp [cutAt, hz]

theorem numbers {P m q D B u x : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m) (h1 : P - m ^ 2 ≤ D) (h2 : (q - m) ^ 2 ≤ B * D)
    (h3 : q ^ 2 ≤ u) (hx : 0 < x) (hx1 : x < 1) : P ≤ 1 / (1 - x) * u + (1 + √B) ^ 2 / (2 * x) * (2 * D) := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ D = v ^ 2 := ⟨√D, sqrt_nonneg _, (sq_sqrt hD).symm⟩
  have h4 := abs_le_sqrt h2
  rw [sqrt_mul' _ hD, sqrt_sq hv] at h4
  have h5 : m + v ≤ q + (1 + √B) * v := by linarith [(abs_le.1 h4).1]
  have h6 : P ≤ (q + (1 + √B) * v) ^ 2 :=
    le_trans (by nlinarith [mul_nonneg hm hv]) (pow_le_pow_left₀ (by positivity) h5 2)
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have : 1 / (1 - x) * q ^ 2 + (1 + √B) ^ 2 / (2 * x) * (2 * v ^ 2) - (q + (1 + √B) * v) ^ 2 =
      (x * q - (1 - x) * ((1 + √B) * v)) ^ 2 / (x * (1 - x)) := by field_simp; ring
  have h7 : 0 ≤ (x * q - (1 - x) * ((1 + √B) * v)) ^ 2 / (x * (1 - x)) := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / (1 - x) by positivity)]

theorem exists_dir {T : ℕ} {σ : Type} [Fintype σ] [Nonempty σ] (ω : Fin T → ℝ) (δ : Euc (Fin T × σ)) :
    ∃ ν : Euc (Fin T × σ), ∀ h, ‖row h ν‖ ^ 2 = ω h ^ 2 ∧ ⟪row h ν, row h δ⟫_ℝ = -(ω h * ‖row h δ‖) := by
  classical
  have : ∀ r : Euc σ, ∃ u : Euc σ, ‖u‖ = 1 ∧ ⟪u, r⟫_ℝ = ‖r‖ := fun r => by
    rcases eq_or_ne r 0 with rfl | hr
    · exact ⟨EuclideanSpace.single (Classical.arbitrary σ) 1, by simp, by simp⟩
    · have := norm_ne_zero_iff.2 hr
      exact ⟨‖r‖⁻¹ • r, norm_smul_inv_norm hr, by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp⟩
  choose u hu using this
  refine ⟨WithLp.toLp 2 fun q => -ω q.1 * u (row q.1 δ) q.2, fun h => ?_⟩
  rw [show row h (WithLp.toLp 2 fun q : Fin T × σ => -ω q.1 * u (row q.1 δ) q.2) = -ω h • u (row h δ) from rfl, norm_smul,
    real_inner_smul_left, (hu _).1, (hu _).2]
  simp

end Point
open Point

theorem point_holds : Point := by
  intro T σ _ _ ω δ Φ K x hω h1 hm hΦ hK hx hx1
  obtain ⟨ν, hν⟩ := exists_dir ω δ
  have n1 : ‖ν‖ ^ 2 = 1 := by simp only [norm_sq_rows, (hν _).1, h1]
  have sq' : ∀ z, √(Φ z) ^ 2 = Φ z := fun z => sq_sqrt (hΦ z).1
  have h2 : MemLp (fun z => √(Φ z)) 2 (normal _) := by
    refine memLp_of_sq hm.sqrt (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    have e := lintegral_shift δ (F := fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at e
    exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ((sq' z).trans_le (hΦ z).2)).trans_eq e.symm
  have w2 := cutAt_memLp ν K
  set D := ∑ h, (shared univ h2.toLp h2.toLp - shared {h}ᶜ h2.toLp h2.toLp) with hD
  have D0 : 0 ≤ D := sum_nonneg fun h _ => (shared_single h hm.sqrt h2).2
  have eD : ∑ h, moved (rows σ {h}) (fun z => √(Φ z)) = ENNReal.ofReal (2 * D) := by
    rw [hD, mul_sum, ENNReal.ofReal_sum_of_nonneg fun h _ => mul_nonneg zero_le_two (shared_single h hm.sqrt h2).2]
    exact sum_congr rfl fun h _ => (shared_single h hm.sqrt h2).1
  have eB : ∀ A, shared A w2.toLp w2.toLp - shared ∅ w2.toLp w2.toLp = both K (∑ h ∈ A, ω h ^ 2) - 1 := fun A => by
    rw [shared_empty, cutAt_mean n1, mul_one, shared_toLp, cutAt_both n1, proj_perp, ← real_inner_self_eq_norm_sq, inner_keep]
    simp only [real_inner_self_eq_norm_sq, (hν _).1]
  have cov := discrim_le_zero (a := weightOf K ω) (c := D)
    (b := -(2 * (∫ z, cutAt ν K z * √(Φ z) ∂normal _ - ∫ z, √(Φ z) ∂normal _))) fun t => by
      have := cov_Lp t w2.toLp h2.toLp
      simp only [eB] at this
      rw [shared_univ w2 h2, shared_empty w2 h2, cutAt_mean n1, ← hD, ← weightOf] at this
      linarith
  rw [discrim] at cov
  have var := var_le_moved hm.sqrt h2
  rw [eD, lintegral_sq (a := fun z => √(Φ z) - ∫ y, √(Φ y) ∂normal _) (h2.sub (memLp_const _)),
    ← variance_eq_integral hm.sqrt.aemeasurable, variance_eq_sub h2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, ENNReal.ofReal_le_ofReal_iff D0] at var
  have q0 : 0 ≤ ∫ z, cutAt ν K z * √(Φ z) ∂normal _ := integral_nonneg fun z =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => (one_div_pos.2 (tail_pos K)).le) z) (sqrt_nonneg _)
  have q1 := weigh n1 (fun z => (hΦ z).2) K (w2.integrable_mul h2)
  have q2 : (∫ z, cutAt ν K z * √(Φ z) ∂normal _) ^ 2 ≤ keep K (∑ h, ω h ^ 2 * (‖row h δ‖ / ω h)) := by
    have e : ∀ h, ω h ^ 2 * (‖row h δ‖ / ω h) = ω h * ‖row h δ‖ := fun h => by have := (hω h).ne'; field_simp
    have cs := sum_mul_sq_le_sq_mul_sq univ ω fun h => ‖row h δ‖
    rw [h1, one_mul, ← norm_sq_rows] at cs
    refine (pow_le_pow_left₀ q0 q1 2).trans ?_
    simp only [e]
    rw [keep_eq, mul_pow, ← exp_nat_mul, inner_rows, sum_congr rfl fun h _ => (hν h).2, sum_neg_distrib, neg_div 2,
      sub_neg_eq_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by push_cast; linarith)) (sq_nonneg _)
  have fin := numbers (B := weightOf K ω) D0 (integral_nonneg fun z => sqrt_nonneg (Φ z)) var (by linarith) q2 hx hx1
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  rw [← lintegral_congr fun z => congrArg ENNReal.ofReal (sq' z), lintegral_sq h2, eD]
  refine (ENNReal.ofReal_le_ofReal fin).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (keep_nonneg _ _)) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  exact add_le_add_left (mul_le_mul_right (keep_sum hK (fun h => sq_nonneg _) h1 fun h =>
    div_nonneg (norm_nonneg _) (hω h).le) _) _

end LowerBounds.Reject.Rests
