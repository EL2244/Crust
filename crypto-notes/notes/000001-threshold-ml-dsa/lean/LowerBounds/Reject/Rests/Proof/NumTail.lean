import LowerBounds.Reject.Rests.Statement
import LowerBounds.Reject.Masked.Counts.Proof.Numbers
import LowerBounds.Reject.Masked.Proof.PartBoth
import LowerBounds.Reject.Masked.Witness.Tails
/-! # Bounds on the normal tail, on two correlated tails and on the weight -/
noncomputable section
namespace LowerBounds.Reject.Rests.Num
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (phi phi_pos phi_eq)
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Counts
open scoped ENNReal

theorem tail_le_of {x : ℝ} (r r' : ℝ → ℝ) (hr : ∀ y ∈ Ici x, HasDerivAt r (r' y) y) (hm : Measurable fun y => y * r y - r' y)
    (h1 : ∀ y ∈ Ioi x, 1 ≤ y * r y - r' y) (hb : ∀ y, 2 ≤ y → 0 ≤ r y ∧ r y ≤ 2 * y) (h0 : 0 ≤ r x) : tail x ≤ r x * phi x := by
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg h0 (phi_pos x).le) ?_
  rw [← Numbers.tail_eq_two r r' hr hm (fun y hy => zero_le_one.trans (h1 y hy)) hb, ← setLIntegral_one]
  exact setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.one_le_ofReal.2 (h1 y hy)

/-- Mills's ratio from above, by three terms of its series. -/
theorem tail_le_three {x : ℝ} (hx : 1 ≤ x) : tail x ≤ (1 / x - 1 / x ^ 3 + 3 / x ^ 5) * phi x := by
  have e : ∀ y : ℝ, 1 ≤ y → 0 ≤ 1 / y - 1 / y ^ 3 + 3 / y ^ 5 ∧ 1 / y - 1 / y ^ 3 + 3 / y ^ 5 ≤ 4 := fun y hy => by
    have h1 : 1 / y ^ 3 ≤ 1 / y := one_div_le_one_div_of_le (by linarith) (le_self_pow₀ hy (by norm_num))
    have h2 : 1 / y ≤ 1 := (div_le_one (by linarith)).2 hy
    have h3 : 3 / y ^ 5 ≤ 3 := div_le_self (by norm_num) (one_le_pow₀ hy)
    have h4 : 0 ≤ 3 / y ^ 5 := by positivity
    have h5 : 0 ≤ 1 / y ^ 3 := by positivity
    constructor <;> linarith
  refine tail_le_of (fun y => 1 / y - 1 / y ^ 3 + 3 / y ^ 5) (fun y => -1 / y ^ 2 + 3 / y ^ 4 - 15 / y ^ 6) (fun y hy => ?_)
    (by fun_prop) (fun y hy => ?_) (fun y hy => ⟨(e y (by linarith)).1, (e y (by linarith)).2.trans (by linarith)⟩) (e x hx).1
  · have hy0 : y ≠ 0 := by have : x ≤ y := hy; linarith [this] |> fun h : 0 < y => h.ne'
    have := ((Numbers.hasDerivAt_inv_pow 0 hy0).sub (Numbers.hasDerivAt_inv_pow 2 hy0)).add
      ((Numbers.hasDerivAt_inv_pow 4 hy0).const_mul 3)
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  · have hy0 : 0 < y := by have : x < y := hy; linarith
    rw [show y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5) - (-1 / y ^ 2 + 3 / y ^ 4 - 15 / y ^ 6) = 1 + 15 / y ^ 6 by field_simp; ring]
    exact le_add_of_nonneg_right (by positivity)

/-- A convergent of the continued fraction for Mills's ratio. -/
def mills {F : Type} [Field F] (y : F) : F :=
  (y ^ 8 + 35 * y ^ 6 + 345 * y ^ 4 + 975 * y ^ 2 + 384) / (y ^ 9 + 36 * y ^ 7 + 378 * y ^ 5 + 1260 * y ^ 3 + 945 * y)

theorem mills_pos {y : ℝ} (hy : 0 < y) : 0 < mills y := by unfold mills; positivity

theorem tail_le_mills {x : ℝ} (hx : 0 < x) : tail x ≤ mills x * phi x := by
  refine tail_le_of mills (fun y => y * mills y - 1 -
    362880 / (y ^ 9 + 36 * y ^ 7 + 378 * y ^ 5 + 1260 * y ^ 3 + 945 * y) ^ 2) (fun y hy => ?_) (by unfold mills; fun_prop)
    (fun y hy => ?_) (fun y hy => ⟨(mills_pos (by linarith)).le, ?_⟩) (mills_pos hx).le
  · have hy0 : 0 < y := hx.trans_le hy
    have p := fun k => hasDerivAt_pow k y
    have h1 := (((((p 8).add ((p 6).const_mul 35)).add ((p 4).const_mul 345)).add ((p 2).const_mul 975)).add_const 384).div
      (((((p 9).add ((p 7).const_mul 36)).add ((p 5).const_mul 378)).add ((p 3).const_mul 1260)).add
        ((hasDerivAt_id' y).const_mul 945)) (by simp only [Pi.add_apply]; positivity)
    refine h1.congr_deriv ?_
    simp only [Pi.add_apply, mills]
    push_cast; field_simp; ring
  · have hy0 : 0 < y := hx.trans hy
    have : 0 ≤ 362880 / (y ^ 9 + 36 * y ^ 7 + 378 * y ^ 5 + 1260 * y ^ 3 + 945 * y) ^ 2 := by positivity
    linarith
  · have hy0 : 0 < y := by linarith
    rw [mills, div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ y ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hy0 4, pow_pos hy0 6, pow_pos hy0 8, pow_pos hy0 10]

/-- The mean of an exponential over a tail. -/
theorem tilt (x b : ℝ) : ∫⁻ y in Ioi x, ENNReal.ofReal (exp (-(b * y))) ∂gaussianReal 0 1 =
    ENNReal.ofReal (exp (b ^ 2 / 2) * tail (x + b)) := by
  rw [ENNReal.ofReal_mul (exp_pos _).le, tail, ofReal_measureReal (measure_ne_top _ _), gaussianReal_apply _ one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop) measurableSet_Ioi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self ((Ioi (x + b)).indicator _) b]
  refine lintegral_congr fun y => ?_
  simp only [indicator, mem_Ioi, add_lt_add_iff_right, Pi.mul_apply, gaussianPDF]
  split_ifs
  · rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (exp_pos _).le]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm (exp _), mul_assoc, ← exp_add, ← exp_add]
    congr 3; ring
  · rfl

theorem tail_shift (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : tail (x + δ) ≤ tail x * exp (-(x * δ) - δ ^ 2 / 2) := by
  have h : ENNReal.ofReal (exp (δ ^ 2 / 2) * tail (x + δ)) ≤ ENNReal.ofReal (exp (-(x * δ)) * tail x) := by
    rw [← tilt, ENNReal.ofReal_mul (exp_pos _).le, tail, ofReal_measureReal (measure_ne_top _ _), ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
      have : x < y := hy
      nlinarith))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_pos _).le (tail_pos x).le)] at h
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  linarith

theorem abs_mean (g : ℝ) : ∫⁻ d, ENNReal.ofReal (exp (-(g * |d|))) ∂gaussianReal 0 1 ≤
    ENNReal.ofReal (2 * (exp (g ^ 2 / 2) * tail g)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  let f : ℝ → ℝ≥0∞ := (Ioi 0).indicator fun y => ENNReal.ofReal (exp (-(g * y)))
  have mf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have e1 : ∫⁻ y, f y ∂gaussianReal 0 1 = ENNReal.ofReal (exp (g ^ 2 / 2) * tail g) := by
    rw [lintegral_indicator measurableSet_Ioi, tilt, zero_add]
  have e2 : ∫⁻ y, f (-y) ∂gaussianReal 0 1 = ∫⁻ y, f y ∂gaussianReal 0 1 := by
    rw [← lintegral_map mf measurable_neg, gaussianReal_map_neg, neg_zero]
  refine (lintegral_mono_ae (g := fun y => f y + f (-y)) ((Measure.ae_ne _ 0).mono fun y hy => ?_)).trans_eq ?_
  · rcases lt_or_gt_of_ne hy with h | h
    · exact le_add_left (by simp [f, h, abs_of_neg h])
    · exact le_add_right (by simp [f, h, abs_of_pos h])
  · rw [lintegral_add_left mf, e2, e1, two_mul, ENNReal.ofReal_add] <;> exact mul_nonneg (exp_pos _).le (tail_pos _).le

/-- Two correlated normals above `K`, for any `s ≥ (1 + ϱ) / 2` and `c² ≤ (1 - ϱ) / 2`. -/
theorem both_le {K ϱ s c : ℝ} (hK : 0 < K) (h0 : 0 ≤ ϱ) (hs : (1 + ϱ) / 2 ≤ s) (hc : 0 < c) (hc2 : c ^ 2 ≤ (1 - ϱ) / 2) :
    both K ϱ ≤ exp (-((K ^ 2 / s - K ^ 2) / 2)) * (2 * mills (K * c / s) / √(2 * π)) / tail K := by
  have ht := tail_pos K
  have h1 : 0 < (1 - ϱ) / 2 := (pow_pos hc 2).trans_le hc2
  obtain ⟨a, a0, ha⟩ : ∃ a, 0 < a ∧ a ^ 2 = (1 + ϱ) / 2 := ⟨√_, sqrt_pos.2 (by linarith), sq_sqrt (by linarith)⟩
  obtain ⟨b, b0, hb⟩ : ∃ b, 0 < b ∧ b ^ 2 = (1 - ϱ) / 2 := ⟨√_, sqrt_pos.2 h1, sq_sqrt h1.le⟩
  have s0 : 0 < s := by linarith
  have a1 : a ≤ 1 := by nlinarith
  have hσ : √(1 - ϱ ^ 2) = 2 * a * b := by
    rw [← sqrt_sq (show 0 ≤ 2 * a * b by positivity), mul_pow, mul_pow, ha, hb]; congr 1; ring
  have hS : MeasurableSet {p : ℝ × ℝ | K < p.1 ∧ K < ϱ * p.1 + √(1 - ϱ ^ 2) * p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const
      ((measurable_fst.const_mul ϱ).add (measurable_snd.const_mul _)))
  have hx : K ≤ K / a := le_div_self hK.le a0 a1
  have g0 : 0 < K * c / s := by positivity
  have hg : K * c / s ≤ K / a * (b / a) := by
    rw [div_mul_div_comm, ← sq]
    gcongr
    · exact abs_le_of_sq_le_sq' (hc2.trans_eq hb.symm) b0.le |>.2
    · exact ha.trans_le hs
  have t0 : tail (K / a) ≤ tail K * exp (-((K ^ 2 / s - K ^ 2) / 2)) := by
    have := tail_shift K (sub_nonneg.2 hx)
    rw [add_sub_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) ht.le)
    have : K ^ 2 / s ≤ (K / a) ^ 2 := by rw [div_pow]; gcongr; exact ha.trans_le hs
    nlinarith
  rw [both, div_le_div_iff₀ (by positivity) ht, pow_two (tail K), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by have := mills_pos g0; positivity) ?_) ht.le
  rw [← PartNorm.turn (a := a) (b := b) (by linarith), Measure.map_apply (by fun_prop) hS,
    Measure.prod_apply_symm (hS.preimage (by fun_prop))]
  refine (lintegral_mono (g := fun d => ENNReal.ofReal (tail (K / a)) * ENNReal.ofReal (exp (-(K * c / s * |d|))))
    fun d => ?_).trans ?_
  · refine (measure_mono (t := Ioi (K / a + b / a * |d|)) fun x hx => ?_).trans ?_
    · have h1 : K < a * x + b * d := hx.1
      have h2 : K < ϱ * (a * x + b * d) + √(1 - ϱ ^ 2) * (b * x - a * d) := hx.2
      have e : ϱ * (a * x + b * d) + √(1 - ϱ ^ 2) * (b * x - a * d) = a * x - b * d := by
        rw [hσ]; linear_combination (2 * a * x) * hb - (2 * b * d) * ha
      rw [e] at h2
      rw [mem_Ioi, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ a0]
      rcases abs_cases d with h | h <;> rw [h.1] <;> linarith
    · beta_reduce
      rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (tail_pos _).le]
      refine ENNReal.ofReal_le_ofReal ((tail_shift (K / a) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (tail_pos _).le))
      nlinarith [mul_le_mul_of_nonneg_right hg (abs_nonneg d), sq_nonneg (b / a * |d|)]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (abs_mean _) _).trans ?_
    rw [← ENNReal.ofReal_mul (tail_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have m : exp ((K * c / s) ^ 2 / 2) * tail (K * c / s) ≤ mills (K * c / s) / √(2 * π) := by
      refine (mul_le_mul_of_nonneg_left (tail_le_mills g0) (exp_pos _).le).trans_eq ?_
      rw [phi_eq, neg_div, exp_neg]; field_simp
    calc _ ≤ tail K * exp (-((K ^ 2 / s - K ^ 2) / 2)) * (2 * (mills (K * c / s) / √(2 * π))) :=
          mul_le_mul t0 (by linarith) (mul_nonneg zero_le_two (mul_nonneg (exp_pos _).le (tail_pos _).le)) (by positivity)
      _ = _ := by ring

/-- The weight, from a bound `β k` on two tails at the largest share of `k` signers. -/
theorem weightSq_le {T M : ℕ} {K top : ℝ} {v : Fin T → Fin M → ℝ} (hT : 0 < T) (h1 : ∀ h, 1 ≤ v h ⬝ᵥ v h) (hF : factor v ≤ top)
    (β : ℕ → ℝ) (hβ : ∀ k ∈ Finset.Icc 1 T, ∀ ϱ, 0 ≤ ϱ → ϱ ≤ 1 - (T - k) / (T * top) → both K ϱ ≤ β k) :
    weightSq K v ≤ ∑ k ∈ Finset.Icc 1 T, β k / k := by
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  have eF : T * factor v = ∑ h, v h ⬝ᵥ v h := by rw [factor]; field_simp
  have F1 : (T : ℝ) ≤ T * factor v := by rw [eF]; simpa using Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => h1 h
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_Icc.1 hk
  rw [one_div, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk'.2)]
  refine (Finset.sum_le_sum (g := fun _ => β k) fun A hA => ?_).trans_eq (by simp [mul_comm])
  refine (sub_le_self _ zero_le_one).trans (hβ k hk _
    (div_nonneg (Finset.sum_nonneg fun h _ => zero_le_one.trans (h1 h)) (by linarith)) ?_)
  have cA : (Aᶜ.card : ℝ) = T - k := by
    rw [Finset.card_compl, (Finset.mem_powersetCard.1 hA).2, Fintype.card_fin, Nat.cast_sub hk'.2]
  have c1 : (T : ℝ) - k ≤ ∑ h ∈ Aᶜ, v h ⬝ᵥ v h := by
    rw [← cA]; simpa using Finset.sum_le_sum fun h (_ : h ∈ Aᶜ) => h1 h
  have c2 : share v A = 1 - (∑ h ∈ Aᶜ, v h ⬝ᵥ v h) / (T * factor v) := by
    rw [share, eq_sub_iff_add_eq, ← add_div, Finset.sum_add_sum_compl, ← eF, div_self (by linarith)]
  rw [c2]
  have : (0 : ℝ) ≤ T - k := cA ▸ Nat.cast_nonneg _
  gcongr
  · linarith
  · linarith

end LowerBounds.Reject.Rests.Num
