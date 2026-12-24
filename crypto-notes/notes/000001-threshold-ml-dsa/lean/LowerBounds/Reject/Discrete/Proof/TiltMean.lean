import LowerBounds.Reject.Discrete.Proof.TiltPoint
import LowerBounds.Reject.Gauss.Proof.Bound
import LowerBounds.Reject.Gauss.Witness.Moment
/-! # The mean over responses of what a party with a tilted key part keeps -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Common Gauss
open scoped ENNReal NNReal

theorem integral_sq_std : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa using h

theorem lintegral_sq_std : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 1 = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (by rw [integral_sq_std]; norm_num))
    (ae_of_all _ fun y => sq_nonneg y), integral_sq_std, ENNReal.ofReal_one]

theorem lintegral_fourth_std : ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂gaussianReal 0 1 ≤ .ofReal 3.03 := by
  have hg := growth_one (a := 1 / 200) (by norm_num)
  have hv : (1 - 2 * (1 / 200) : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1.00503783 := by
    rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_le_comm₀ (by norm_num) (by norm_num)]
    exact le_sqrt_of_sq_le (by norm_num)
  have hi : Integrable (fun y : ℝ => exp (1 / 200 * y ^ 2)) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [hg]; positivity)
  have hi2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [integral_sq_std]; norm_num)
  have pt : ∀ y : ℝ, y ^ 4 ≤ 80000 * (exp (1 / 200 * y ^ 2) - 1 - 1 / 200 * y ^ 2) := fun y => by
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := 1 / 200 * y ^ 2) (by positivity)]
  have hi3 := ((hi.sub (integrable_const 1)).sub (hi2.const_mul (1 / 200))).const_mul 80000
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (pt y)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => 80000 * (exp (1 / 200 * y ^ 2) - 1 - 1 / 200 * y ^ 2)) hi3
    (ae_of_all _ fun y => le_trans (by positivity) (pt y)), integral_const_mul,
    integral_sub (f := fun y => exp (1 / 200 * y ^ 2) - 1) (hi.sub (integrable_const 1)) (hi2.const_mul _),
    integral_sub hi (integrable_const 1), integral_const_mul, integral_sq_std, hg]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [integral_const, probReal_univ, smul_eq_mul]; linarith

theorem lintegral_pow_gauss (v : ℝ≥0) (k : ℕ) : ∫⁻ y, ENNReal.ofReal (y ^ (2 * k)) ∂gaussianReal 0 v =
    .ofReal (v ^ k) * ∫⁻ y, ENNReal.ofReal (y ^ (2 * k)) ∂gaussianReal 0 1 := by
  have hv : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp
  rw [hv, lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [mul_pow, pow_mul, sq_sqrt v.coe_nonneg, ENNReal.ofReal_mul (by positivity)]

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (j : Fin T) (d : D) {τ : ℝ} {ρ w : Fin R → ℝ}

namespace Model

theorem measurable_coef (i : Fin R × Fin n) : Measurable fun z => (M.noisy ρ).coef j d z i := by
  unfold Gauss.Model.coef; fun_prop

theorem lintegral_coef (i : Fin R × Fin n) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal ((M.noisy ρ).coef j d z i ^ (2 * k)) ∂(M.noisy ρ).pieceDist j =
      .ofReal (((∑ a, (M.chal d a i.2 : ℝ) ^ 2) / M.lifted j i.1) ^ k) *
        ∫⁻ y, ENNReal.ofReal (y ^ (2 * k)) ∂gaussianReal 0 1 := by
  have hv := M.lifted_pos j i.1
  let α : Fin R × Fin n → ℝ := fun i' => if i'.1 = i.1 then M.chal d i'.2 i.2 / M.lifted j i.1 else 0
  have e1 : ∀ z, (M.noisy ρ).coef j d z i = ∑ i', α i' * z i' := fun z => by
    rw [Gauss.Model.coef, M.smooth_var, Fintype.sum_prod_type, Finset.sum_eq_single i.1 (fun r _ hr => by simp [α, hr])
      (by simp), Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [α, if_true, smooth]; ring
  have e2 : ∑ i', α i' ^ 2 * ((M.noisy ρ).pieceVar j i'.1 : ℝ) = (∑ a, (M.chal d a i.2 : ℝ) ^ 2) / M.lifted j i.1 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1 (fun r _ hr => by simp [α, hr]) (by simp), Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [α, if_true, M.smooth_var]; field_simp
  simp_rw [e1]
  rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal (y ^ (2 * k))) (by fun_prop) (by fun_prop),
    Gauss.Model.pieceDist, map_linear (fun i' : Fin R × Fin n => (M.noisy ρ).pieceVar j i'.1), e2, lintegral_pow_gauss,
    Real.coe_toNNReal _ (by positivity)]

theorem lintegral_sum_coef (c : Fin R → ℝ) (hc : ∀ r, 0 ≤ c r) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (∑ i, c i.1 * (M.noisy ρ).coef j d z i ^ (2 * k)) ∂(M.noisy ρ).pieceDist j =
      .ofReal (∑ i : Fin R × Fin n, c i.1 * ((∑ a, (M.chal d a i.2 : ℝ) ^ 2) / M.lifted j i.1) ^ k) *
        ∫⁻ y, ENNReal.ofReal (y ^ (2 * k)) ∂gaussianReal 0 1 := by
  have hm := fun i => ((M.measurable_coef j d (ρ := ρ) i).pow_const (2 * k)).ennreal_ofReal
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc _) ((even_two_mul k).pow_nonneg _),
    ENNReal.ofReal_mul (hc _)]
  rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _, ENNReal.ofReal_sum_of_nonneg fun i _ => by
    have := hc i.1; have := M.lifted_pos j i.1; positivity, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [lintegral_const_mul _ (hm i), lintegral_coef, ENNReal.ofReal_mul (hc _), mul_assoc]

theorem measurable_squares (c : Fin R → ℝ) : Measurable (M.squares j d ρ c) :=
  Finset.measurable_sum _ fun i _ => ((M.measurable_coef j d i).pow_const 2).const_mul _

theorem measurable_fourth : Measurable (M.fourth j d τ ρ w) :=
  Finset.measurable_sum _ fun i _ => ((M.measurable_coef j d i).pow_const 4).const_mul _

theorem measurable_keptAt (c l κ I J : ℝ) : Measurable (M.keptAt j d τ ρ w c l κ I J) := by
  have h1 := fun c => M.measurable_squares j d (ρ := ρ) c
  have h2 := M.measurable_fourth j d (τ := τ) (ρ := ρ) (w := w)
  unfold keptAt norm2; fun_prop

variable (hτ : 0 < τ) (hw : Weights n τ w) (hw0 : ∀ r, 0 < w r) (hρ : ∀ r, 0 < ρ r)
include hτ hw hw0 hρ

omit hw hρ in
theorem scale_sq (r : Fin R) : M.scale j τ ρ w r ^ 2 = n * τ * ρ r ^ 2 / (M.lifted j r * w r) :=
  sq_sqrt (by have := M.lifted_pos j r; have := hw0 r; positivity)

theorem scale_pos (r : Fin R) : 0 < M.scale j τ ρ w r := by
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by have := hw0 r; positivity) (hw.2.2 r)
  exact sqrt_pos.2 (by have := M.lifted_pos j r; have := hw0 r; have := hρ r; positivity)

theorem rho_sq_div (r : Fin R) : ρ r ^ 2 / M.lifted j r = M.scale j τ ρ w r ^ 2 * w r / (n * τ) := by
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by have := hw0 r; positivity) (hw.2.2 r)
  have := M.lifted_pos j r
  have := hw0 r
  rw [M.scale_sq j hτ hw0]; field_simp

theorem inverse_squares (hc : M.ChallengesOk τ) (f : Fin R → ℝ) (hf : ∀ r, 0 < f r) :
    ∫⁻ z, (ENNReal.ofReal (M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2 * f r) z))⁻¹
      ∂(M.noisy ρ).pieceDist j ≤ .ofReal ((discount n τ w * ∏ r, f r ^ w r)⁻¹) := by
  have hs := M.scale_pos j hτ hw hw0 hρ
  have hn : ∀ r, (0 : ℝ) < n := fun r => lt_of_le_of_lt (by have := hw0 r; positivity) (hw.2.2 r)
  have hcv : ∀ r, ρ r ^ 2 / M.scale j τ ρ w r ^ 2 * f r / M.lifted j r ^ 2 * (M.noisy ρ).pieceVar j r =
      w r * f r / (n * τ) := fun r => by
    have := M.lifted_pos j r
    have := hs r
    rw [M.smooth_var, show ρ r ^ 2 / M.scale j τ ρ w r ^ 2 * f r / M.lifted j r ^ 2 * M.lifted j r =
      ρ r ^ 2 / M.lifted j r * (f r / M.scale j τ ρ w r ^ 2) by field_simp, M.rho_sq_div j hτ hw hw0 hρ]
    field_simp
  simp_rw [squares_eq]
  refine (inverse_form ((M.noisy ρ).chal d) (fun r => (M.noisy ρ).pieceVar j r) (fun r => by have := hf r; positivity)
    hτ (hc d).1.ge (hc d).2 hw fun r hr => by
      rw [hcv]; have := hf r; have := hn r; positivity).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [discount, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 := sub_pos.2 (hw.2.2 r)
  have h2 := hn r
  have h3 := hf r
  have h4 := hw0 r
  have h5 : 1 - 2 * τ * w r / n = (n - 2 * τ * w r) / n := by field_simp
  rw [hcv, h5, ← mul_rpow (by positivity) h3.le, ← inv_rpow (by positivity)]
  congr 1; field_simp

theorem mean_norm2 (hc : M.ChallengesOk τ) (hd : 0 < discount n τ w) :
    ∫⁻ z, ENNReal.ofReal (M.norm2 j d τ ρ w z) ∂(M.noisy ρ).pieceDist j ≤
      .ofReal (1 + 9 / 16 * (1 / discount n τ w - 1)) := by
  have hs := M.scale_pos j hτ hw hw0 hρ
  have hQ := M.measurable_squares j d (ρ := ρ) fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2
  have i1 := M.inverse_squares j d hτ hw hw0 hρ hc (fun _ => 1) fun _ => one_pos
  simp only [mul_one, one_rpow, Finset.prod_const_one] at i1
  have i2 := M.lintegral_sum_coef j d (ρ := ρ) (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) (fun r => by positivity) 1
  have e : ∑ i : Fin R × Fin n, ρ i.1 ^ 2 / M.scale j τ ρ w i.1 ^ 2 *
      ((∑ a, (M.chal d a i.2 : ℝ) ^ 2) / M.lifted j i.1) ^ 1 = 1 := by
    rw [Fintype.sum_prod_type, ← hw.2.1]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hn : (0 : ℝ) < n := lt_of_le_of_lt (by have := hw0 r; positivity) (hw.2.2 r)
    have := hs r
    simp only [pow_one]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm, (hc d).1, div_mul_div_comm, mul_comm (_ ^ 2) (M.lifted j r),
      ← div_mul_div_comm, M.rho_sq_div j hτ hw hw0 hρ]
    field_simp
  rw [e, mul_one, lintegral_sq_std, ENNReal.ofReal_one, one_mul] at i2
  have pt : ∀ z, ENNReal.ofReal (M.norm2 j d τ ρ w z) + .ofReal (9 / 8) ≤
      .ofReal (25 / 16) * .ofReal (M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) z) +
      .ofReal (9 / 16) * (ENNReal.ofReal (M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) z))⁻¹ := fun z => by
    have h0 := M.squares_nonneg j d (ρ := ρ) (c := fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) (fun r => by positivity) z
    unfold norm2
    generalize M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) z = Q at *
    rcases h0.eq_or_lt with rfl | h0
    · rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne']; simp
    rw [← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (Q - 1) ^ 2 / Q := by positivity
    have h2 : 0 ≤ (5 / 4 * Q - 3 / 4) ^ 2 / Q := by positivity
    have h3 : (Q - 1) ^ 2 / Q = Q - 2 + Q⁻¹ := by field_simp; ring
    have h4 : (5 / 4 * Q - 3 / 4) ^ 2 / Q = 25 / 16 * Q - 15 / 8 + 9 / 16 * Q⁻¹ := by field_simp; ring
    rcases max_cases Q (3 / 4) with e | e <;> rw [e.1] <;> linarith
  have tot := lintegral_mono (μ := (M.noisy ρ).pieceDist j) pt
  rw [lintegral_add_right _ measurable_const, lintegral_add_left (hQ.ennreal_ofReal.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
    measure_univ, mul_one] at tot
  refine ENNReal.le_of_add_le_add_right (a := .ofReal (9 / 8)) ENNReal.ofReal_ne_top
    (tot.trans ((add_le_add (mul_le_mul_right i2.le _) (mul_le_mul_right i1 _)).trans (le_of_eq ?_)))
  have : 0 < 1 / discount n τ w := by positivity
  rw [mul_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by linarith) (by norm_num), one_div]
  congr 1; ring

theorem mean_fourth (h : M.PiecesOk) (hcol : ∀ d b, ∑ a, (M.chal d a b : ℝ) ^ 2 ≤ τ) :
    ∫⁻ z, ENNReal.ofReal (M.fourth j d τ ρ w z) ∂(M.noisy ρ).pieceDist j ≤
      .ofReal (3.03 / n * ∑ r, w r ^ 2 * √(27 / 8 * T * M.shiftSq τ ρ r / w r)) := by
  have hs := M.scale_pos j hτ hw hw0 hρ
  have i := M.lintegral_sum_coef j d (ρ := ρ) (fun r => ρ r ^ 4 / M.scale j τ ρ w r ^ 3)
    (fun r => by have := hs r; positivity) 2
  refine i.trans_le ((mul_le_mul_right lintegral_fourth_std _).trans ?_)
  rw [← ENNReal.ofReal_mul' (by norm_num), Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun r _ => ?_)
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by have := hw0 r; positivity) (hw.2.2 r)
  have h1 := hs r
  have h2 := M.lifted_pos j r
  have h3 := hw0 r
  have h4 : M.scale j τ ρ w r ≤ √(27 / 8 * T * M.shiftSq τ ρ r / w r) := by
    refine sqrt_le_sqrt ?_
    rw [← div_div, shiftSq]
    exact div_le_div_of_nonneg_right ((M.div_lifted_le j h (by positivity) r).trans (le_of_eq (by ring))) h3.le
  calc (∑ k : Fin n, ρ r ^ 4 / M.scale j τ ρ w r ^ 3 * ((∑ a, (M.chal d a k : ℝ) ^ 2) / M.lifted j r) ^ 2) * 3.03
      ≤ (∑ _k : Fin n, ρ r ^ 4 / M.scale j τ ρ w r ^ 3 * (τ / M.lifted j r) ^ 2) * 3.03 := by
        gcongr with k; exact hcol d k
    _ = n * ((ρ r ^ 2 / M.lifted j r) ^ 2 * τ ^ 2 / M.scale j τ ρ w r ^ 3) * 3.03 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    _ = 3.03 / n * (w r ^ 2 * M.scale j τ ρ w r) := by rw [M.rho_sq_div j hτ hw hw0 hρ]; field_simp
    _ ≤ _ := by gcongr

omit hw hw0 hρ in
theorem mean_square (h : M.PiecesOk) (hc : M.ChallengesOk τ) (hW : ∀ r, 57 * T * ρ r ^ 2 * τ ^ 2 ≤ M.width r ^ 2) :
    ∫⁻ z, ENNReal.ofReal (exp (M.squares j d ρ (fun r => ρ r ^ 2 / 4) z) - 1) ∂(M.noisy ρ).pieceDist j ≤
      .ofReal (exp (0.87 * T * ∑ r, M.shiftSq τ ρ r) - 1) := by
  have hq := M.measurable_squares j d (ρ := ρ) fun r => ρ r ^ 2 / 4
  have hf : ∀ r, Measurable fun y : Fin n → ℝ =>
      ENNReal.ofReal (exp (ρ r ^ 2 / 4 / M.lifted j r ^ 2 * seen ((M.noisy ρ).chal d) y)) := fun r => by
    unfold seen; fun_prop
  have hc' := Measure.infinitePi_map_curry (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 ((M.noisy ρ).pieceVar j r))
  simp only [Measure.infinitePi_eq_pi] at hc'
  have pr := Gauss.lintegral_pi_prod
    (fun r : Fin R => Measure.pi fun _ : Fin n => gaussianReal 0 ((M.noisy ρ).pieceVar j r)) hf
  rw [← hc', lintegral_map_equiv] at pr
  have main : ∫⁻ z, ENNReal.ofReal (exp (M.squares j d ρ (fun r => ρ r ^ 2 / 4) z)) ∂(M.noisy ρ).pieceDist j ≤
      .ofReal (exp (0.87 * T * ∑ r, M.shiftSq τ ρ r)) := by
    simp_rw [squares_eq, form, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    refine pr.trans_le ?_
    rw [Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    refine Finset.prod_le_prod' fun r _ => ?_
    have h0 := h.1 r
    have h1 := M.lifted_pos j r
    obtain ⟨x, hx⟩ : ∃ x, x = 2 * (ρ r ^ 2 / 4 / M.lifted j r ^ 2 * (M.noisy ρ).pieceVar j r) * τ ^ 2 := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have x1 : x ≤ 27 / 16 * (T * ρ r ^ 2 * τ ^ 2 / M.width r ^ 2) := by
      calc x = ρ r ^ 2 / M.lifted j r * (τ ^ 2 / 2) := by rw [hx, M.smooth_var]; field_simp; ring
        _ ≤ 27 / 8 * T * ρ r ^ 2 * (1 / M.width r ^ 2) * (τ ^ 2 / 2) := by
            gcongr; exact M.div_lifted_le j h (sq_nonneg _) r
        _ = _ := by ring
    have x2 : T * ρ r ^ 2 * τ ^ 2 / M.width r ^ 2 ≤ 1 / 57 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hW r]
    refine (mgf_block _ _ hτ (by positivity) (by rw [← hx]; linarith) (hc d).1.le (hc d).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hx, rpow_def_of_pos (by linarith), exp_le_exp]
    have l1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have l2 : (1 - x)⁻¹ ≤ 1 + 1.031 * x := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    calc log (1 - x) * -(n / (2 * τ)) = n / (2 * τ) * -log (1 - x) := by ring
      _ ≤ n / (2 * τ) * (1.031 * (27 / 16 * (T * ρ r ^ 2 * τ ^ 2 / M.width r ^ 2))) := by gcongr; linarith
      _ = 1.031 * 27 / 32 * T * M.shiftSq τ ρ r := by rw [shiftSq]; field_simp; ring
      _ ≤ _ := by unfold shiftSq; gcongr; norm_num
  simp_rw [ENNReal.ofReal_sub _ zero_le_one]
  rw [lintegral_sub measurable_const (by simp) (ae_of_all _ fun z => ENNReal.ofReal_le_ofReal
    (one_le_exp (M.squares_nonneg j d (fun r => by positivity) z))), lintegral_const, measure_univ, mul_one]
  exact tsub_le_tsub_right main _

end Model
end LowerBounds.Reject.Discrete
