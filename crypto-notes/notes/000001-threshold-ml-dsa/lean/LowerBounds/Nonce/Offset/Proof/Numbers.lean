import LowerBounds.Nonce.Offset.Proof.Bound
/-! # The share of the window, and the second block of ML-DSA-65 -/
noncomputable section
namespace LowerBounds.Nonce.Offset
open MeasureTheory ProbabilityTheory Real Set Common LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

theorem abs_mean : ENNReal.ofReal 0.797 ≤ ∫⁻ y, ENNReal.ofReal |y| ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ≥0∞ := (Ioi (1 / 100)).indicator ENNReal.ofReal
  have hf : Measurable f := ENNReal.measurable_ofReal.indicator measurableSet_Ioi
  have h1 : ∫⁻ y, f y ∂gaussianReal 0 1 = ENNReal.ofReal (phi (1 / 100)) :=
    (lintegral_indicator measurableSet_Ioi _).trans (tail_one _ (by norm_num))
  have h2 : ∫⁻ y, f (-y) ∂gaussianReal 0 1 = ENNReal.ofReal (phi (1 / 100)) := by
    rw [← lintegral_map hf measurable_neg, gaussianReal_map_neg, neg_zero, h1]
  have hp : 0.3985 ≤ phi (1 / 100) := by
    have a : √(2 * π) ≤ 2.50663 := sqrt_le_iff.2 ⟨by norm_num, by have := pi_lt_d6; norm_num at this ⊢; linarith⟩
    have b := add_one_le_exp (-(1 / 100 : ℝ) ^ 2 / 2)
    have c : (2.50663 : ℝ)⁻¹ ≤ (√(2 * π))⁻¹ := inv_anti₀ (by positivity) a
    rw [phi_eq]
    exact le_trans (by norm_num) (mul_le_mul c b (by norm_num) (by positivity))
  refine le_trans ?_ (lintegral_mono (f := fun y => f y + f (-y)) fun y => ?_)
  · rw [lintegral_add_left hf, h1, h2, ← ENNReal.ofReal_add (phi_pos _).le (phi_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have z : ∀ y : ℝ, y ≤ 0 → f y = 0 := fun y hy => indicator_of_notMem (by simp only [mem_Ioi]; linarith) _
    have le : ∀ y, f y ≤ ENNReal.ofReal y := fun y => indicator_le_self _ _ y
    rcases le_total 0 y with h | h
    · simpa only [z (-y) (by linarith), add_zero, abs_of_nonneg h] using le y
    · simpa only [z y h, zero_add, abs_of_nonpos h] using le (-y)

theorem sq_mean : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 1 = 1 := by
  have v := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at v
  simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at v
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y : ℝ => y ^ 2) (memLp_id_gaussianReal 2).integrable_sq (ae_of_all _ fun y => sq_nonneg y), v,
    ENNReal.ofReal_one]

/-- The mean over a cell of the chance to stay in the window. -/
theorem cell_le {γ w σ σ₀ : ℝ} (hγ : 0 < γ) (hw : 0 < w) (h0 : 0 ≤ σ₀) (h : σ₀ ≤ σ) :
    ∫⁻ a, gaussianReal 0 (1 * σ ^ 2).toNNReal {y | |a + y| < w} ∂volume[|Icc (-γ) γ] ≤
      ENNReal.ofReal ((γ + w - 0.797 * σ₀ + σ₀ ^ 2 / (4 * (γ + w))) / (2 * γ)) := by
  have vol : volume (Icc (-γ) γ) = ENNReal.ofReal (2 * γ) := by rw [Real.volume_Icc]; congr 1; ring
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1 + p.2| < w} := measurableSet_lt (by fun_prop) measurable_const
  have hv : gaussianReal 0 (1 * σ ^ 2).toNNReal = (gaussianReal 0 1).map (fun x => σ * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp [sq_nonneg]
  have one : ∀ y, volume[|Icc (-γ) γ] {a | |a + y| < w} ≤ (ENNReal.ofReal (2 * γ))⁻¹ * ENNReal.ofReal (γ + w - |y|) :=
    fun y => by
      rw [cond_apply measurableSet_Icc, vol]
      refine mul_le_mul_right ?_ _
      rcases le_total 0 y with c | c
      · refine (measure_mono (t := Icc (-γ) (w - y)) fun a ha => ⟨ha.1.1, ?_⟩).trans_eq ?_
        · have := (abs_lt.1 (show |a + y| < w from ha.2)).2; linarith
        · rw [Real.volume_Icc, abs_of_nonneg c]; congr 1; ring
      · refine (measure_mono (t := Icc (-w - y) γ) fun a ha => ⟨?_, ha.1.2⟩).trans_eq ?_
        · have := (abs_lt.1 (show |a + y| < w from ha.2)).1; linarith
        · rw [Real.volume_Icc, abs_of_nonpos c]; congr 1; ring
  set c := γ + w
  have c0 : 0 < c := by positivity
  have main : ∫⁻ y, ENNReal.ofReal (c - |σ * y|) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (c - 0.797 * σ₀ + σ₀ ^ 2 / (4 * c)) := by
    have pt : ∀ y : ℝ, ENNReal.ofReal (c - |σ * y|) + ENNReal.ofReal σ₀ * ENNReal.ofReal |y| ≤
        ENNReal.ofReal c + ENNReal.ofReal (σ₀ ^ 2 / (4 * c)) * ENNReal.ofReal (y ^ 2) := fun y => by
      have a : σ₀ * |y| ≤ |σ * y| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self σ)) (abs_nonneg y)
      have b : σ₀ * |y| ≤ c + σ₀ ^ 2 / (4 * c) * y ^ 2 := by
        have : c + σ₀ ^ 2 / (4 * c) * y ^ 2 - σ₀ * |y| = (σ₀ * |y| - 2 * c) ^ 2 / (4 * c) := by
          rw [← sq_abs y]; field_simp; ring
        have : 0 ≤ (σ₀ * |y| - 2 * c) ^ 2 / (4 * c) := by positivity
        linarith
      have e : 0 ≤ σ₀ ^ 2 / (4 * c) * y ^ 2 := by positivity
      rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add c0.le e]
      rcases le_total (c - |σ * y|) 0 with k | k
      · rw [ENNReal.ofReal_of_nonpos k, zero_add]; exact ENNReal.ofReal_le_ofReal b
      · rw [← ENNReal.ofReal_add k (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have := lintegral_mono (μ := gaussianReal 0 1) pt
    rw [lintegral_add_left (by fun_prop), lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop), sq_mean, lintegral_const, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add c0.le (by positivity)] at this
    replace this := (add_le_add_right (mul_le_mul_right abs_mean _) _).trans this
    rw [← ENNReal.ofReal_mul h0] at this
    refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top this).trans_eq ?_
    rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
  refine ((Measure.prod_apply hS).symm.trans (Measure.prod_apply_symm hS)).trans_le ((lintegral_mono one).trans ?_)
  rw [lintegral_const_mul _ (by fun_prop), hv, lintegral_map (by fun_prop) (by fun_prop),
    ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_left main _

theorem exp_low (k : ℕ) {x N : ℝ} (hx : 0 ≤ x) (hN : 0 < N) (h : N ≤ 2.7182818283 ^ k * (1 + x + x ^ 2 / 2)) :
    exp (-(k + x)) ≤ 1 / N := by
  rw [exp_neg, one_div]
  refine inv_anti₀ hN (h.trans ?_)
  rw [exp_add, ← mul_one (k : ℝ), exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le k) (quadratic_le_exp_of_nonneg hx) (by positivity)
    (by positivity)

theorem secondBlock : SecondBlock := fun D M X σ ht h hc hM hI hS hk => by
  have σ0 : 0 < σ := (hM 0).1 ▸ h.1 0
  have var : ∀ r, M.pieceVar 0 r = (1 * σ ^ 2).toNNReal := fun r => by rw [Model.pieceVar, (hM r).1, (hM r).2.1]
  have g := gain_eight
  have key : ∀ {t ρ b σ₀ : ℝ}, 0 ≤ t → t ≤ 8 → 0 ≤ ρ → 0 ≤ b → t ≤ b * σ ^ 2 * ρ → 0 ≤ σ₀ → σ₀ ≤ σ → σ₀ ≤ 2500 →
      exp (-(t * ρ)) * (exp (-(0.574 + 0.002333 * σ₀)) + exp (b * σ ^ 2 * ρ ^ 2) *
        ((1 + 2 * (20 / 3) * 49 ^ 2 * b) ^ (-(256 / (2 * 49)) : ℝ)) ^ 6) ≤ 1 / 492 + 1 / 1518 → M.passHonest ≤ 1 / 350 :=
    fun {t ρ b σ₀} t0 t1 ρ0 b0 ts s0 s1 s2 fin => by
      have B := offsetBound 6 256 D M X 1 49 _ 8 t ρ (b * σ ^ 2) 1 ht h (by norm_num) hc hI hS (by positivity) hk
        (by norm_num) (by linarith) t0 t1 ρ0 (by positivity) ts le_rfl
      have sh : ∀ r, X.share M r 1 ≤ ENNReal.ofReal (exp (-((0.574 + 0.002333 * σ₀) / 1536))) := fun r => by
        simp only [Offsets.share, pow_one, var, (hM r).2.2.2.1, (hM r).2.2.2.2]
        refine (cell_le (by norm_num) (by norm_num) s0 s1).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left s2 s0]
      have W : ((1 : ℝ≥0∞) * ∏ r, X.share M r 1 ^ 256) ^ (1 / (1 : ℕ) : ℝ) ≤ ENNReal.ofReal (exp (-(0.574 + 0.002333 * σ₀))) := by
        rw [one_mul, Nat.cast_one, div_one, ENNReal.rpow_one]
        refine (Finset.prod_le_prod' fun r _ => pow_le_pow_left' (sh r) 256).trans_eq ?_
        rw [Finset.prod_const, Finset.card_fin, ← pow_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
        congr 2; push_cast; ring
      have Tl : ∏ r, (1 + 2 * (M.spread 0 r ^ 2 / M.pieceVar 0 r) * 49 ^ 2 * (b * σ ^ 2)) ^ (-((256 : ℕ) / (2 * 49)) : ℝ) =
          ((1 + 2 * (20 / 3) * 49 ^ 2 * b) ^ (-(256 / (2 * 49)) : ℝ)) ^ 6 := by
        refine (Finset.prod_congr rfl fun r _ => ?_).trans (Fin.prod_const 6 _)
        rw [var, (hM r).2.2.1, Real.coe_toNNReal _ (by positivity), Nat.cast_ofNat]
        congr 2; field_simp
      rw [Tl] at B
      refine B.trans ((mul_le_mul_right (add_le_add_left W _) _).trans ?_)
      rw [← ENNReal.ofReal_add (exp_pos _).le (by positivity), ← ENNReal.ofReal_mul (by positivity),
        show (1 / 350 : ℝ≥0∞) = ENNReal.ofReal (1 / 350) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      refine ENNReal.ofReal_le_ofReal ?_
      have q : (0.98 : ℝ) ≤ (1 - gain (1 / 2 ^ 64) 8) ^ 2 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show (0.990662 : ℝ) ≤ _ by linarith) 2)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
  have e1 : exp (-6.2) ≤ 1 / 492 := by
    have := exp_low 6 (x := 0.2) (N := 492) (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have e2 : exp (-7.33) ≤ 1 / 1518 := by
    have := exp_low 7 (x := 0.33) (N := 1518) (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have tl : exp (425 ^ 2 / 18000) * ((1 + 2 * (20 / 3) * 49 ^ 2 * (1 / 18000 : ℝ)) ^ (-(256 / (2 * 49)) : ℝ)) ^ 6 ≤
      exp (-5.97) := by
    have a : exp 1.0215 ≤ 1 + 2 * (20 / 3) * 49 ^ 2 * (1 / 18000 : ℝ) := by
      have := exp_bound_div_one_sub_of_interval (x := 0.0215) (by norm_num) (by norm_num)
      rw [show (1.0215 : ℝ) = 1 + 0.0215 by norm_num, exp_add]
      exact (mul_le_mul exp_one_lt_d9.le this (exp_pos _).le (by norm_num)).trans (by norm_num)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (rpow_le_rpow_of_nonpos (exp_pos _) a (by norm_num)) 6) (exp_pos _).le).trans ?_
    rw [← exp_mul, ← exp_nat_mul, ← exp_add]
    exact exp_le_exp.2 (by norm_num)
  have sq : 1 / 18000 * σ ^ 2 * (425 / σ) ^ 2 = 425 ^ 2 / 18000 := by field_simp
  have lin : 1 / 18000 * σ ^ 2 * (425 / σ) = 425 / 18000 * σ := by field_simp
  rcases le_total σ 339 with a | a
  · refine key (t := 425 / 18000 * (338 / 339) * σ) (ρ := 425 / σ) (b := 1 / 18000) (σ₀ := 0) (by positivity) (by linarith)
      (by positivity) (by norm_num) (by rw [lin]; linarith) le_rfl σ0.le (by norm_num) ?_
    rw [sq, show 425 / 18000 * (338 / 339) * σ * (425 / σ) = 425 ^ 2 / 18000 * (338 / 339) by field_simp, mul_add,
      ← exp_add]
    refine add_le_add ((exp_le_exp.2 (by norm_num)).trans e1) ((mul_le_mul_of_nonneg_left tl (exp_pos _).le).trans ?_)
    rw [← exp_add]; exact (exp_le_exp.2 (by norm_num)).trans e2
  rcases le_total σ 2500 with b | b
  · refine key (t := 8) (ρ := 425 / σ) (b := 1 / 18000) (σ₀ := σ) (by norm_num) le_rfl (by positivity) (by norm_num)
      (by rw [lin]; linarith) σ0.le le_rfl b ?_
    have c : 425 / σ * σ = 425 := by field_simp
    have c0 : 0 < 425 / σ := by positivity
    rw [sq, mul_add, ← exp_add]
    refine add_le_add ((exp_le_exp.2 ?_).trans e1) ((mul_le_mul_of_nonneg_left tl (exp_pos _).le).trans ?_)
    · have : 5.626 - 0.002333 * σ ≤ 8 * (425 / σ) := by
        rw [← mul_div_assoc, le_div_iff₀ σ0]; nlinarith [sq_nonneg (σ - 1206)]
      linarith
    · have : 0.17 ≤ 425 / σ := by rw [le_div_iff₀ σ0]; linarith
      rw [← exp_add]; exact (exp_le_exp.2 (by linarith)).trans e2
  · refine key (t := 0) (ρ := 0) (b := 1) (σ₀ := 2500) le_rfl (by norm_num) le_rfl zero_le_one (by simp) (by norm_num) b
      le_rfl ?_
    simp only [mul_zero, neg_zero, exp_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine add_le_add ((exp_le_exp.2 (by norm_num)).trans e1) ?_
    refine (pow_le_pow_left₀ (by positivity) (rpow_le_rpow_of_exponent_le (by norm_num) (show _ ≤ (-1 : ℝ) by norm_num)) 6).trans ?_
    rw [rpow_neg_one]; norm_num

end LowerBounds.Nonce.Offset
