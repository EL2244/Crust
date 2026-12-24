import LowerBounds.Reject.Masked.Proof.WeighPoint
/-! # The weighted density -/
noncomputable section
namespace LowerBounds.Reject.Masked
namespace Weigh
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [MeasurableSpace D] {F : Frame α β ι D T L}
  {θ Γ : Fin (L + 1) → ℝ} {b2 l j : ℝ}

theorem score_zero (h : F.Sound θ Γ b2 l j) (d : D) {r : Fin (L + 1)} (hr : θ r = 0) (z : Euc β) : F.score d r z = 0 := by
  have := h.2.2.2.2.2.2.2.2.2.2.2.2.1 d r z
  rw [hr, zero_mul, zero_mul] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))

theorem inner_score (h : F.Sound θ Γ b2 l j) (d : D) (z : Euc β) (r r' : Fin (L + 1)) :
    ⟪F.score d r z, F.score d r' z⟫_ℝ = if r = r' then ‖F.score d r z‖ ^ 2 else 0 := by
  split_ifs with e
  · rw [← e, real_inner_self_eq_norm_sq]
  · exact (h.2.2.2.2.2.1 e).inner_eq (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

theorem inner_sums (h : F.Sound θ Γ b2 l j) (d : D) (z : Euc β) (a b : Fin (L + 1) → ℝ) :
    ⟪∑ r, a r • F.score d r z, ∑ r, b r • F.score d r z⟫_ℝ = ∑ r, a r * b r * ‖F.score d r z‖ ^ 2 := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_score h, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  exact sum_congr rfl fun r _ => by ring

/-- At a point where no level of positive share vanishes. -/
theorem at_point (h : F.Sound θ Γ b2 l j) (d : D) {z : Euc β} (hz : ∀ r, 0 < θ r → F.score d r z ≠ 0) {K κ : ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hj : 0 < j) :
    ∫⁻ g in {g | K < ⟪∑ r, F.dir θ d z r, g⟫_ℝ}, ENNReal.ofReal (exp ⟪F.B d z, g⟫_ℝ / tail K) ∂normal α ≤
      ENNReal.ofReal (exp (-κ) * κ ^ κ * depth K κ ^ (-κ)) *
        (∏ r, (ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j)) ^ (κ * θ r / (2 * j))) *
        ENNReal.ofReal (exp ((∑ r, ‖F.score d r z‖ ^ 2 - (∑ r, √(θ r) * ‖F.score d r z‖) ^ 2) / 2)) := by
  obtain ⟨-, -, -, -, -, -, hB, h0, h1, -⟩ := id h
  set χ := fun r => ‖F.score d r z‖ with hχ
  have hq : ∀ r, √(θ r) / χ r * χ r = √(θ r) := fun r => by
    rcases (h0 r).eq_or_lt with e | e
    · simp [← e]
    · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hz r e))
  have hB' : F.B d z = ∑ r, (1 : ℝ) • F.score d r z := by simpa using hB d z
  have hd : ‖∑ r, F.dir θ d z r‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, ← h1]
    refine (inner_sums h d z _ _).trans (sum_congr rfl fun r _ => ?_)
    rw [neg_mul_neg, ← sq, ← mul_pow, hq, sq_sqrt (h0 r)]
  have hv : ⟪F.B d z, ∑ r, F.dir θ d z r⟫_ℝ = -∑ r, √(θ r) * χ r := by
    rw [hB', ← sum_neg_distrib]
    refine (inner_sums h d z _ _).trans (sum_congr rfl fun r _ => ?_)
    rw [one_mul, sq, neg_mul, ← mul_assoc, hq]
  have hn : ‖F.B d z‖ ^ 2 = ∑ r, χ r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hB', inner_sums h]; simp [hχ]
  have hx : ∀ r, 0 ≤ χ r / √(θ r) := fun r => by positivity
  have hp : ∀ r, 0 < (χ r / √(θ r)) ^ θ r := fun r => by
    rcases (h0 r).eq_or_lt with e | e
    · simp [← e]
    · exact rpow_pos_of_pos (div_pos (norm_pos_iff.2 (hz r e)) (sqrt_pos.2 e)) _
  have hm : ∏ r, (χ r / √(θ r)) ^ θ r ≤ ∑ r, √(θ r) * χ r := by
    refine (geom_mean_le_arith_mean_weighted univ θ _ (fun r _ => h0 r) h1 fun r _ => hx r).trans_eq
      (sum_congr rfl fun r _ => ?_)
    rw [mul_div_assoc', mul_div_right_comm, div_sqrt]
  have hP := prod_pos fun r (_ : r ∈ univ) => hp r
  refine (point hd hK hκ (hP.trans_le hm) hv).trans ?_
  have hc : 0 ≤ exp (-κ) * κ ^ κ * depth K κ ^ (-κ) := by have := depth_nonneg (κ := κ) hK; positivity
  rw [hn, ENNReal.ofReal_mul (mul_nonneg hc (rpow_nonneg (hP.trans_le hm).le _)), ENNReal.ofReal_mul hc]
  refine mul_le_mul_left (mul_le_mul_right ?_ _) _
  refine (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hP hm (by linarith))).trans_eq ?_
  rw [← finsetProd_rpow _ _ fun r _ => (hp r).le, ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (hp r).le _]
  refine prod_congr rfl fun r _ => ?_
  rcases (h0 r).eq_or_lt with e | e
  · simp [← e]
  have hr : 0 < χ r / √(θ r) := div_pos (norm_pos_iff.2 (hz r e)) (sqrt_pos.2 e)
  rw [← ENNReal.rpow_mul, show χ r ^ 2 / θ r = (χ r / √(θ r)) ^ (2 : ℝ) by rw [rpow_two, div_pow, sq_sqrt e.le],
    ENNReal.ofReal_rpow_of_pos (rpow_pos_of_pos hr _), ← rpow_mul hr.le, ← rpow_mul hr.le]
  congr 2; field_simp

theorem good (h : F.Sound θ Γ b2 l j) (d : D) (hj : 0 < j) : ∀ᵐ z ∂normal β, ∀ r, 0 < θ r → F.score d r z ≠ 0 := by
  refine ae_all_iff.2 fun r => ?_
  by_cases e : 0 < θ r
  · have := ae_lt_top (μ := normal β) (f := fun z => ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j)) (by fun_prop)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2.2.2.2.2.2.2.2.2.2.2.2.2 d r e))
    filter_upwards [this] with z hz _ h0
    simp [h0, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hj)] at hz
  · exact ae_of_all _ fun z e' => absurd e' e

/-- The inverse moments pay for the power. -/
theorem moments_le (h : F.Sound θ Γ b2 l j) (d : D) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hj : 0 < j)
    (hb : κ ≤ depth K κ * √b2 * ∏ r, Γ r ^ (θ r / 2)) :
    ENNReal.ofReal (exp (-κ) * κ ^ κ * depth K κ ^ (-κ)) *
      ∏ r, (∫⁻ z, ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j) ∂normal β) ^ (κ * θ r / (2 * j)) ≤
      ENNReal.ofReal (exp (-κ)) := by
  obtain ⟨-, -, -, -, -, -, -, h0, h1, h2, hΓ, -, -, hI⟩ := id h
  have hd := depth_nonneg (κ := κ) hK
  have hc : 0 ≤ exp (-κ) * κ ^ κ * depth K κ ^ (-κ) := by positivity
  have one : ∀ r, (∫⁻ z, ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j) ∂normal β) ^ (κ * θ r / (2 * j)) ≤
      ENNReal.ofReal ((Γ r ^ (θ r / 2) * b2 ^ (θ r / 2)) ^ (-κ)) := fun r => by
    rcases (h0 r).eq_or_lt with e | e
    · simp [← e]
    have hg := mul_pos (hΓ r) h2
    refine (ENNReal.rpow_le_rpow (hI d r e) (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (rpow_pos_of_pos hg _), ← mul_rpow (hΓ r).le h2.le, ← rpow_mul hg.le, ← rpow_mul hg.le]
    congr 2; field_simp
  have hp : ∀ r, 0 < Γ r ^ (θ r / 2) * b2 ^ (θ r / 2) := fun r => mul_pos (rpow_pos_of_pos (hΓ r) _) (rpow_pos_of_pos h2 _)
  refine (mul_le_mul_right (prod_le_prod' fun r _ => one r) _).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (hp r).le _, ← ENNReal.ofReal_mul hc,
    finsetProd_rpow _ _ fun r _ => (hp r).le, prod_mul_distrib, ← rpow_sum_of_pos h2, ← sum_div, h1, ← sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal ?_
  have hG : 0 ≤ (∏ r, Γ r ^ (θ r / 2)) * √b2 := mul_nonneg (prod_nonneg fun r _ => rpow_nonneg (hΓ r).le _) (sqrt_nonneg _)
  rw [mul_assoc, mul_assoc, ← mul_rpow hd hG]
  refine mul_le_of_le_one_right (exp_pos _).le ?_
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hκ (hb.trans_eq (by ring)) (by linarith))
    (rpow_nonneg hκ.le _)).trans_eq ?_
  rw [← rpow_add hκ, add_neg_cancel, rpow_zero]

/-- The whole shift lies on the first level. -/
theorem whole (h : F.Sound θ Γ b2 l j) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hb : κ ≤ depth K κ * √b2 * ∏ r, Γ r ^ (θ r / 2)) (e : θ 0 = 1) (hj : κ / 2 ≤ j) :
    F.weighed θ K ≤ ENNReal.ofReal (exp (-κ)) := by
  obtain ⟨hμ, -, -, -, -, -, -, h0, h1, -⟩ := id h
  have hj0 : 0 < j := by linarith
  have hr : ∀ r : Fin L, θ r.succ = 0 := fun r => by
    rw [Fin.sum_univ_succ, e, add_eq_left] at h1
    exact (sum_eq_zero_iff_of_nonneg fun r _ => h0 _).1 h1 r (mem_univ _)
  refine (lintegral_mono fun d => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  refine le_trans ?_ (moments_le h d hK hκ hj0 hb)
  refine le_trans ?_ (mul_le_mul_right (holder (normal β) (fun r => by fun_prop) (fun r => by have := h0 r; positivity) ?_) _)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((good h d hj0).mono fun z hz => (at_point h d hz hK hκ hj0).trans_eq ?_)
    simp [Fin.sum_univ_succ, e, hr, score_zero h d (hr _)]
  · rw [← sum_div, ← mul_sum, h1, div_le_one (by positivity)]; linarith

theorem frob_smul (c : ℝ) (B : Euc β →L[ℝ] Euc α) : frob (c • B) = c ^ 2 * frob B := by
  simp [frob, norm_smul, mul_pow, mul_sum]

/-- The general case. -/
theorem general (hS : Spread) (h : F.Sound θ Γ b2 l j) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hb : κ ≤ depth K κ * √b2 * ∏ r, Γ r ^ (θ r / 2)) {a a' ω : ℝ} (ha : a.HolderConjugate a') (hj : κ * a / 2 ≤ j)
    (hl : 2 * a' * l < 1) (hω : 1 / √(1 - a' * l) + 1 / √(1 - 2 * a' * l) - 1 ≤ exp (a' * ω)) :
    F.weighed θ K ≤ ENNReal.ofReal (exp (-κ + ω)) := by
  obtain ⟨hμ, -, -, -, -, -, -, h0, h1, h2, -, hf, hs, -⟩ := id h
  have ha0 := ha.pos
  have ha' := ha.symm.pos
  have hj0 : 0 < j := lt_of_lt_of_le (by positivity) hj
  refine (lintegral_mono fun d => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  let q := fun r z => ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j)
  let e := fun r z => ENNReal.ofReal (exp (a' / 2 * (‖((√(θ r))⁻¹ • F.score d r) z‖ - √b2) ^ 2))
  have he : ∀ r, (∫⁻ z, e r z ∂normal β) ^ (θ r / a') ≤ ENNReal.ofReal (exp (θ r * ω)) := fun r => by
    rcases (h0 r).eq_or_lt with e0 | e0
    · simp [← e0]
    have := hS α β ((√(θ r))⁻¹ • F.score d r) l (√b2) (a' / 2) (fun z => ?_) ?_ (sqrt_pos.2 h2) (by positivity)
      (by linarith)
    · rw [show 2 * (a' / 2) * l = a' * l by ring, show 4 * (a' / 2) * l = 2 * a' * l by ring] at this
      refine (ENNReal.rpow_le_rpow (this.trans (ENNReal.ofReal_le_ofReal hω)) (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
      congr 2; field_simp
    · rw [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt e0.le,
        inv_mul_le_iff₀ e0, ← mul_assoc]
      exact hs d r z
    · rw [frob_smul, hf, inv_pow, sq_sqrt e0.le, sq_sqrt h2.le, inv_mul_cancel_left₀ e0.ne']
  have hH := holder (normal β) (f := Sum.elim q e) (p := Sum.elim (fun r => κ * θ r / (2 * j)) fun r => θ r / a')
    (fun i => by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, q, e] <;> fun_prop)
    (fun i => by rcases i with r | r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> have := h0 r <;> positivity) (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← sum_div, ← mul_sum, ← sum_div, h1, mul_one, one_div]
      have : κ / (2 * j) ≤ a⁻¹ := by rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ha0]; linarith
      linarith [ha.inv_add_inv_eq_one])
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] at hH
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (exp (-κ) * κ ^ κ * depth K κ ^ (-κ)) *
        ((∏ r, q r z ^ (κ * θ r / (2 * j))) * ∏ r, e r z ^ (θ r / a')) ∂normal β := by
        refine lintegral_mono_ae ((good h d hj0).mono fun z hz => (at_point h d hz hK hκ hj0).trans ?_)
        rw [mul_assoc]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        have e1 : ∀ r, e r z ^ (θ r / a') =
            ENNReal.ofReal (exp ((‖F.score d r z‖ - √(θ r) * √b2) ^ 2 / 2)) := fun r => by
          rcases (h0 r).eq_or_lt with e0 | e0
          · simp [← e0, score_zero h d e0.symm]
          have hs0 := sqrt_pos.2 e0
          simp only [e]
          rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, smul_apply, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          congr 2
          have := sq_sqrt e0.le
          generalize √(θ r) = t at *
          rw [← this]; field_simp
        simp_rw [e1]
        rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => (exp_pos _).le, ← exp_sum, ← sum_div]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ zero_le_two))
        have e2 : ∑ r, (‖F.score d r z‖ - √(θ r) * √b2) ^ 2 =
            ∑ r, ‖F.score d r z‖ ^ 2 - 2 * √b2 * ∑ r, √(θ r) * ‖F.score d r z‖ + √b2 ^ 2 * ∑ r, θ r := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun r _ => by have := sq_sqrt (h0 r); linear_combination √b2 ^ 2 * this
        rw [e2, h1]
        nlinarith [sq_nonneg (∑ r, √(θ r) * ‖F.score d r z‖ - √b2)]
    _ ≤ ENNReal.ofReal (exp (-κ)) * ∏ r, ENNReal.ofReal (exp (θ r * ω)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right hH _).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul' (moments_le h d hK hκ hj0 hb) (prod_le_prod' fun r _ => he r)
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => (exp_pos _).le, ← exp_sum, ← sum_mul, h1, one_mul,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]

end Weigh

theorem weighStep_of (h : Spread) : WeighStep := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hK hκ hb =>
  ⟨Weigh.whole hF hK hκ hb, fun _ _ _ ha hj hl hω => Weigh.general h hF hK hκ hb ha hj hl hω⟩

end LowerBounds.Reject.Masked
