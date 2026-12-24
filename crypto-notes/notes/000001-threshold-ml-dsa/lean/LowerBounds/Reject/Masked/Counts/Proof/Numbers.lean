import LowerBounds.Reject.Masked.Counts.Proof.Defs
import LowerBounds.Reject.Masked.Counts.Proof.NumbersTail
import LowerBounds.Reject.Gauss.Proof.Challenge
/-! # Bounds on the normal tail and on the discounts -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (discount phi phi_pos)
open scoped ENNReal

theorem tail_pos (K : ℝ) : 0 < tail K := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

theorem tail_ge {K : ℝ} (hK : 2 ≤ K) :
    gaussianPDFReal 0 1 K * (1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7) ≤ tail K := by
  rw [mul_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (Numbers.mills_ge hK)

theorem depth_ge {K κ m : ℝ} (hK : 2 ≤ K) (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hm : 0 < m)
    (h : m ^ 4 * (1 / K ^ 5 - 5 / K ^ 7 + 35 / K ^ 9) ≤ 1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7) : m ≤ depth K κ := by
  have hK0 : 0 < K := by linarith
  have hae : ∀ᵐ y ∂(gaussianReal 0 1).restrict (Set.Ioi K), K < y := ae_restrict_mem measurableSet_Ioi
  have i1 : IntegrableOn (fun y : ℝ => y ^ (-κ)) (Set.Ioi K) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) (K ^ (-κ)) (hae.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (by linarith) _)]
    exact rpow_le_rpow_of_nonpos hK0 hy.le (by linarith)
  have i4 : IntegrableOn (fun y : ℝ => 1 / y ^ 4) (Set.Ioi K) (gaussianReal 0 1) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (1 / K ^ 4) (hae.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  have b4 : m ^ 4 * ∫ y in Set.Ioi K, 1 / y ^ 4 ∂gaussianReal 0 1 ≤ tail K := by
    have e := Numbers.inv_four_le hK
    rw [← ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun y => by positivity)] at e
    have p : 0 ≤ (1 / K ^ 5 - 5 / K ^ 7 + 35 / K ^ 9) * phi K := by
      refine mul_nonneg ?_ (phi_pos K).le
      rw [show 1 / K ^ 5 - 5 / K ^ 7 + 35 / K ^ 9 = (K ^ 4 - 5 * K ^ 2 + 35) / K ^ 9 by field_simp]
      exact div_nonneg (by nlinarith [sq_nonneg (K ^ 2 - 3)]) (by positivity)
    refine (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff p).1 e) (by positivity)).trans
      (le_trans ?_ (tail_ge hK))
    rw [← mul_assoc, mul_comm (gaussianPDFReal 0 1 K)]
    exact mul_le_mul_of_nonneg_right h (phi_pos K).le
  have bκ : m ^ κ * ∫ y in Set.Ioi K, y ^ (-κ) ∂gaussianReal 0 1 ≤ tail K := by
    have : ∫ y in Set.Ioi K, m ^ κ * y ^ (-κ) ∂gaussianReal 0 1 ≤
        ∫ y in Set.Ioi K, (1 - κ / 4) + κ / 4 * m ^ 4 * (1 / y ^ 4) ∂gaussianReal 0 1 := by
      refine integral_mono_ae (i1.const_mul _) ((integrable_const _).add (i4.const_mul _)) (hae.mono fun y hy => ?_)
      have hy0 : 0 < y := hK0.trans hy
      have t := Gauss.rpow_le_tangent (x := (m / y) ^ 4) (p := κ / 4) (by positivity) (by positivity) (by linarith)
      rw [← rpow_natCast (m / y) 4, ← rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (κ / 4) = κ by push_cast; ring,
        div_rpow hm.le hy0.le, rpow_natCast, div_pow] at t
      show m ^ κ * y ^ (-κ) ≤ (1 - κ / 4) + κ / 4 * m ^ 4 * (1 / y ^ 4)
      rw [rpow_neg hy0.le, ← div_eq_mul_inv]
      refine t.trans_eq (by ring)
    rw [integral_const_mul, integral_add (integrable_const _) (i4.const_mul _), integral_const_mul, integral_const,
      smul_eq_mul, measureReal_restrict_apply_univ] at this
    have e : (gaussianReal 0 1).real (Set.Ioi K) = tail K := rfl
    rw [e] at this
    nlinarith [mul_le_mul_of_nonneg_left b4 (show 0 ≤ κ / 4 by positivity)]
  have pos : 0 < ∫ y in Set.Ioi K, y ^ (-κ) ∂gaussianReal 0 1 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (hae.mono fun y hy => rpow_nonneg (by linarith) _) i1]
    refine lt_of_lt_of_le (ENNReal.toReal_pos_iff.1 (tail_pos K)).1 (measure_mono fun y hy => ⟨?_, hy⟩)
    exact (rpow_pos_of_pos (hK0.trans hy) _).ne'
  have hmκ : 0 < m ^ κ := rpow_pos_of_pos hm _
  have le : (∫ y in Set.Ioi K, y ^ (-κ) ∂gaussianReal 0 1) / tail K ≤ m ^ (-κ) := by
    rw [div_le_iff₀ (tail_pos K), rpow_neg hm.le, ← div_eq_inv_mul, le_div_iff₀ hmκ, mul_comm]; exact bκ
  have := rpow_le_rpow_of_nonpos (div_pos pos (tail_pos K)) le (show -1 / κ ≤ 0 by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  rwa [← rpow_mul hm.le, show -κ * (-1 / κ) = 1 by field_simp, rpow_one] at this

/-- Both normals exceed `K` with chance at most `φ(K) φ(t) (1 + ϱ) / (K t)`, where `t = K √((1 - ϱ) / (1 + ϱ))`. The bound
rises with `ϱ`, so any `ϱ' ≥ ϱ` and any `0 < t` under its value serve. -/
theorem both_le {K ϱ ϱ' t : ℝ} (hK : 0 < K) (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ ϱ') (h2 : ϱ' < 1) (ht : 0 < t)
    (htK : t ^ 2 * (1 + ϱ') ≤ K ^ 2 * (1 - ϱ')) :
    both K ϱ ≤ gaussianPDFReal 0 1 K * gaussianPDFReal 0 1 t * (1 + ϱ') / (K * t) / tail K ^ 2 := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  set σ := √(1 - ϱ ^ 2) with hσd
  have hϱ : ϱ < 1 := h1.trans_lt h2
  have hσ2 : σ ^ 2 = 1 - ϱ ^ 2 := sq_sqrt (by nlinarith)
  have hσ : 0 < σ := sqrt_pos.2 (by nlinarith)
  have htσ : t * σ ≤ K * (1 - ϱ) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have : t ^ 2 * (1 + ϱ) ≤ K ^ 2 * (1 - ϱ) := by nlinarith [sq_nonneg t, sq_nonneg K]
    rw [mul_pow, mul_pow, hσ2]; nlinarith
  set c := t * ϱ / σ with hcd
  have hc : c * (1 + ϱ') ≤ K * ϱ' := by
    have e1 : c * (1 + ϱ) ≤ K * ϱ := by
      rw [hcd, div_mul_eq_mul_div, div_le_iff₀ hσ]
      refine le_of_mul_le_mul_right ?_ hσ
      have : K * ϱ * σ * σ = K * (1 - ϱ) * (ϱ * (1 + ϱ)) := by rw [mul_assoc, ← sq, hσ2]; ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_right htσ (show 0 ≤ ϱ * (1 + ϱ) by positivity)]
    have e2 : c ≤ K := by nlinarith [show 0 ≤ c by positivity]
    nlinarith
  have hcK : c < K := by nlinarith [show 0 ≤ c by positivity]
  have hS : MeasurableSet {p : ℝ × ℝ | K < p.1 ∧ K < ϱ * p.1 + σ * p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const
      ((measurable_fst.const_mul ϱ).add (measurable_snd.const_mul σ)))
  have p1 := phi_pos t
  have p2 := phi_pos K
  have sect : ∀ y, gaussianReal 0 1 (Prod.mk y ⁻¹' {p : ℝ × ℝ | K < p.1 ∧ K < ϱ * p.1 + σ * p.2}) ≤
      (Set.Ioi K).indicator (fun y => ENNReal.ofReal (phi t * exp (t ^ 2 - t * K / σ) / t) * ENNReal.ofReal (exp (c * y))) y := by
    intro y
    by_cases hy : y ∈ Set.Ioi K
    · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
      have := Numbers.exp_tail_le (a := t) (c := 0) ((K - ϱ * y) / σ) ht
      simp only [zero_mul, exp_zero, ENNReal.ofReal_one, setLIntegral_one, sub_zero] at this
      refine (measure_mono fun z hz => ?_).trans (this.trans_eq ?_)
      · have : K < ϱ * y + σ * z := hz.2
        show (K - ϱ * y) / σ < z
        rw [div_lt_iff₀ hσ]; linarith
      · congr 1
        rw [show t ^ 2 - t * ((K - ϱ * y) / σ) = t ^ 2 - t * K / σ + c * y by rw [hcd]; ring, exp_add]; ring
    · rw [Set.indicator_of_notMem hy, show Prod.mk y ⁻¹' {p : ℝ × ℝ | K < p.1 ∧ K < ϱ * p.1 + σ * p.2} = ∅ from
        Set.eq_empty_of_forall_notMem fun z hz => hy hz.1, measure_empty]
  refine ENNReal.toReal_le_of_le_ofReal (by have : 0 ≤ ϱ' := h0.trans h1; change 0 ≤ phi K * phi t * _ / _; positivity) ?_
  rw [Measure.prod_apply hS]
  refine (lintegral_mono sect).trans ?_
  rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (Numbers.exp_tail_le K hcK) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hKc : 0 < K - c := sub_pos.2 hcK
  have e : phi t * exp (t ^ 2 - t * K / σ) / t * (phi K * exp (K ^ 2 - (K - c) * K) / (K - c)) =
      phi K * phi t / t * (exp (t * (t * σ - K * (1 - ϱ)) / σ) * (1 / (K - c))) := by
    rw [show t * (t * σ - K * (1 - ϱ)) / σ = t ^ 2 - t * K / σ + (K ^ 2 - (K - c) * K) by rw [hcd]; field_simp; ring, exp_add]
    ring
  rw [e, show gaussianPDFReal 0 1 K * gaussianPDFReal 0 1 t * (1 + ϱ') / (K * t) = phi K * phi t / t * (1 * ((1 + ϱ') / K)) by
    unfold phi; field_simp]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)) hσ.le)) ?_ (by positivity) zero_le_one) (by positivity)
  rw [div_le_div_iff₀ hKc hK]; nlinarith

theorem both_nonneg (K ϱ : ℝ) : 0 ≤ both K ϱ := div_nonneg measureReal_nonneg (sq_nonneg _)

/-- A weighted geometric mean is at least its least term. -/
theorem discount_ge {R : ℕ} {n τ c : ℝ} {w : Fin R → ℝ} (hn : 0 < n) (hτ : 0 ≤ τ) (h0 : ∀ r, 0 ≤ w r) (hc : ∀ r, w r ≤ c)
    (h1 : ∑ r, w r = 1) (h : 2 * τ * c < n) : 1 - 2 * τ * c / n ≤ discount n τ w := by
  have hm : 0 < 1 - 2 * τ * c / n := sub_pos.2 ((div_lt_one hn).2 h)
  refine le_trans (by rw [← rpow_sum_of_pos hm, h1, rpow_one] : _ ≤ ∏ r, (1 - 2 * τ * c / n) ^ w r) ?_
  refine prod_le_prod₀ (fun r _ => rpow_nonneg hm.le _) fun r _ => rpow_le_rpow hm.le ?_ (h0 r)
  have := hc r
  gcongr

theorem sum_weight {T R n M : ℕ} {D : Type} [MeasurableSpace D] (P : Model T R n M D) {τ : ℝ} (h : P.base τ ≠ 0) :
    ∑ r, P.weight τ r = 1 := by
  simp only [Model.weight, ← sum_div]; exact div_self h

/-- At the reference widths a hard pair is wide. -/
theorem wide_of_hard {M : ℕ} {D : Type} [MeasurableSpace D] (P : Model 17 11 256 M D) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂)
    (h : Gauss.Hard ρ₂ ρ₁) (hw : P.width = Gauss.width65) (hs : ∀ r, P.spread r = if r.val < 5 then ρ₁ else ρ₂) :
    Wide P := by
  set A := 256 * 49 * ρ₁ ^ 2 / 124000 ^ 2 with hA
  set B := 256 * 49 * ρ₂ ^ 2 / 24500 ^ 2 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have term : ∀ r : Fin 11, ((256 : ℕ) : ℝ) * 49 * P.spread r ^ 2 / P.width r ^ 2 = if r.val < 5 then A else B := fun r => by
    rw [hs, hw, Gauss.width65]; split_ifs <;> simp [hA, hB]
  have hb : P.base 49 = 5 * A + 6 * B := by
    simp only [Model.base, term]; simp [Fin.sum_univ_succ]; ring
  refine ⟨?_, fun r => ?_⟩
  · have line := Gauss.hard_line h
    have c := Gauss.log_le_of_pow (a := 0.020277 ^ 2) (k := 28) (l := 1) (b := (256 * 49 / 124000 ^ 2 / (11 / 140)) ^ 11 *
      (256 * 49 / 24500 ^ 2 / (17 / 168)) ^ 17 * (6.3 ^ 22 * 1.41 ^ 34)) (by norm_num) (by norm_num)
    rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow _ 11, log_pow _ 17, log_pow _ 22, log_pow _ 34] at c
    have t1 := log_le_sub_one_of_pos (show 0 < 256 * 49 / 124000 ^ 2 / (11 / 140) * ρ₁ ^ 2 / 0.020277 ^ 2 by positivity)
    have t2 := log_le_sub_one_of_pos (show 0 < 256 * 49 / 24500 ^ 2 / (17 / 168) * ρ₂ ^ 2 / 0.020277 ^ 2 by positivity)
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) (by positivity), log_pow ρ₁] at t1
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) (by positivity), log_pow ρ₂] at t2
    push_cast at c t1 t2
    have : 28 ≤ 11 * (256 * 49 / 124000 ^ 2 / (11 / 140) * ρ₁ ^ 2 / 0.020277 ^ 2) +
        17 * (256 * 49 / 24500 ^ 2 / (17 / 168) * ρ₂ ^ 2 / 0.020277 ^ 2) := by linarith
    rw [hb, hA, hB]
    norm_num at this ⊢
    linarith
  · rw [Model.weight, term, hb]
    split_ifs
    · exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩
    · exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩

end LowerBounds.Reject.Masked.Counts
