import RimeCapped.Witness.RowsAdmitFlat
/-! # Each row admits the challenge flat on the first places -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Matrix Common Row
variable {n m : ℕ}

theorem normal_scale {σ : ℝ} {f : Vec n ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂normal n σ = ∫⁻ y, f (σ • y) ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  have : normal n σ = (Measure.pi fun _ => gaussianReal 0 1).map fun y i => σ * y i := by
    rw [Measure.pi_map_pi fun _ => (measurable_const_mul σ).aemeasurable, normal]
    congr 1; funext i
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg σ))
  rw [this, lintegral_map hf (by fun_prop)]; rfl
theorem measurable_form (d : Fin (n * 256) → ℝ) (t : ℝ) :
    Measurable fun x : Vec n ℝ => ENNReal.ofReal (exp (∑ p, d p * scale flat x p ^ 2 - t * energy x)) := by
  simp only [← times_mulVec, mulVec, dotProduct, energy]; fun_prop
/-- One part of the piece, of variance v, with the weight k at all places and k + δ on the first m places of each polynomial. -/
theorem flat_part (h : Quadratic) (hm : m ≤ 40) {v k δ t : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) (hδ : 0 ≤ δ) (L0 : 0 ≤ v * k * 307 + v * δ * 68 - v * t)
    (L1 : 2 * (v * k * 307 + v * δ * 68 - v * t) < 1) :
    ∫⁻ x, .ofReal (exp (∑ p, (k + if p.modNat.val < m then δ else 0) * scale flat x p ^ 2 - t * energy x)) ∂normal n √v ≤
      .ofReal (exp (expo (v * k) (v * δ) (v * t) 49 307 2875 68 2422 (n * 256 : ℕ) (n * m : ℕ))) := by
  have c : #({p | p.modNat.val < m} : Finset (Fin (n * 256))) = n * m := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.divNat) (t := univ) fun _ _ => mem_univ _]
    simp only [Early.card_low_places (hm.trans (by norm_num : 40 ≤ 256)), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have := part (times n flat) {p | p.modNat.val < m} h (mul_nonneg hv hk) (mul_nonneg hv hδ) (by norm_num) (by norm_num) gram_diag
    (fun p => (gram_all p).1) (fun p => (gram_all p).2) (fun p hp => (gram_near hm p (mem_filter.1 hp).2).1)
    (fun p hp => (gram_near hm p (mem_filter.1 hp).2).2) L0 L1
  rw [c] at this
  rw [normal_scale (measurable_form _ t)]
  refine le_of_eq_of_le (lintegral_congr fun y => ?_) this
  simp only [← times_mulVec, mulVec_smul, energy_eq_dot, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt hv,
    mem_filter, mem_univ, true_and]
  congr 3
  · exact sum_congr rfl fun p _ => by split_ifs <;> ring
  · rw [← mul_assoc √v, mul_self_sqrt hv]; ring
/-- Ω ≤ Ω₀ from the two parts. -/
theorem admissible_of (h : Quadratic) {ρ : Row} (hm : ρ.m ≤ 40) (hm' : ρ.m ≤ 256) {v1 v2 k1 k2 δ : ℝ} (σ1 : ρ.σ1 = √v1) (σ2 : ρ.σ2 = √v2)
    (e1 : k1 = ρ.χ * (1 - ρ.υ1) ^ 2 / ρ.V1) (e2 : k2 = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VA) (e3 : k2 + δ = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VB)
    (pos : 0 < ρ.V1 ∧ 0 < ρ.VA ∧ 0 < ρ.VB ∧ 0 ≤ v1 ∧ 0 ≤ v2 ∧ 0 ≤ k1 ∧ 0 ≤ k2 ∧ 0 ≤ δ)
    (L1 : 0 ≤ v1 * k1 * 307 + v1 * 0 * 68 - v1 * ρ.ϑ1 ∧ 2 * (v1 * k1 * 307 + v1 * 0 * 68 - v1 * ρ.ϑ1) < 1)
    (L2 : 0 ≤ v2 * k2 * 307 + v2 * δ * 68 - v2 * ρ.ϑ2 ∧ 2 * (v2 * k2 * 307 + v2 * δ * 68 - v2 * ρ.ϑ2) < 1)
    (sum : ρ.B + expo (v1 * k1) (v1 * 0) (v1 * ρ.ϑ1) 49 307 2875 68 2422 (5 * 256 : ℕ) (5 * ρ.m : ℕ) +
      expo (v2 * k2) (v2 * δ) (v2 * ρ.ϑ2) 49 307 2875 68 2422 (6 * 256 : ℕ) (6 * ρ.m : ℕ) ≤ ρ.Ω0) : ρ.Admissible (first hm') flat := by
  obtain ⟨V1, VA, VB, p1, p2, p3, p4, p5⟩ := pos
  have a := flat_part (n := 5) h hm p1 p3 le_rfl L1.1 L1.2
  have b := flat_part (n := 6) h hm p2 p4 p5 L2.1 L2.2
  have e (x : Centre) : ENNReal.ofReal (exp (ρ.χ * nu (first hm') flat x ^ 2 - ρ.excess x)) = .ofReal (exp ρ.B) *
      (.ofReal (exp (∑ p, (k1 + if p.modNat.val < ρ.m then 0 else 0) * scale flat x.1 p ^ 2 - ρ.ϑ1 * energy x.1)) *
        .ofReal (exp (∑ p, (k2 + if p.modNat.val < ρ.m then δ else 0) * scale flat x.2 p ^ 2 - ρ.ϑ2 * energy x.2))) := by
    have v (p) : 0 < var (first hm' : Places ρ.m) p := by unfold var; split_ifs <;> assumption
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, nu, Row.inner, sq_sqrt (add_nonneg
      (sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) V1.le) (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (v p).le)),
      Row.excess, mul_add, mul_sum, mul_sum]
    have s1 : ∑ i, ρ.χ * ((ρ.shift flat x).1 i * (ρ.shift flat x).1 i / ρ.V1) =
        ∑ p, (k1 + if p.modNat.val < ρ.m then 0 else 0) * scale flat x.1 p ^ 2 := sum_congr rfl fun p _ => by
      simp only [shift, turn, Pi.smul_apply, smul_eq_mul, ite_self, e1]; ring
    have s2 : ∑ p, ρ.χ * ((ρ.shift flat x).2 p * (ρ.shift flat x).2 p / var (first hm') p) =
        ∑ p, (k2 + if p.modNat.val < ρ.m then δ else 0) * scale flat x.2 p ^ 2 := sum_congr rfl fun p _ => by
      simp only [shift, turn, Pi.smul_apply, smul_eq_mul, var, first, mem_filter, mem_univ, true_and]
      split_ifs
      · rw [e3]; ring
      · rw [e2]; ring
    rw [s1, s2]
    exact congrArg (fun t => ENNReal.ofReal (exp t)) (by ring)
  rw [Admissible, σ1, σ2]
  simp only [e]
  have : IsProbabilityMeasure (normal 6 √v2) := by unfold normal; infer_instance
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_mul (measurable_form _ _).aemeasurable (measurable_form _ _).aemeasurable]
  refine (mul_le_mul_right (mul_le_mul' a b) _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← add_assoc]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 sum)
theorem log_le {fm fe : ℕ} (h0 : 0 < fm) (h : fm ≤ 2 ^ 16) (he : 16 ≤ fe) : log (fm / 2 ^ fe) ≤ -(0.693 * (fe - 16)) := by
  have he : (16 : ℝ) ≤ fe := by exact_mod_cast he
  have : log fm ≤ log (2 ^ 16) := log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
  rw [log_div (by positivity) (by positivity), log_pow]
  rw [log_pow] at this
  push_cast at this
  nlinarith [log_two_gt_d9]

attribute [local irreducible] Ball in
set_option linter.constructorNameAsVariable false in
theorem rowsAdmit_of (h : Quadratic) : RowsAdmit := fun r hr hm => by
  refine ⟨⟨flat_ball, flat_peak⟩, ?_⟩
  have key (a : r.m ≤ 40 ∧ 0 < r.fm ∧ r.fm ≤ 2 ^ 16 ∧ 16 ≤ r.fe) := fun pos L1 L2 sum => admissible_of h (ρ := bare r) a.1 hm
    (v1 := r.X1 / 2 ^ 20) (v2 := r.X2 / 2 ^ 20) (δ := r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bB) - r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bA))
    rfl rfl rfl rfl (add_sub_cancel _ _) pos L1 L2 (le_trans sum (sub_le_sub_left (log_le a.2.1 a.2.2.1 a.2.2.2) (r.nr / 2 ^ 16)))
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact key (by decide) (by norm_num [bare]) (by norm_num [bare]) (by norm_num [bare]) (by norm_num [bare, expo])
end RimeCapped.Wit
