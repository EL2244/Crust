import Ml87.Glaze.Centred.Game.Proof.Figures.RoundingWave
import Glaze.Game.Proof.Figures.RoundingRamp
-- A copy of `Glaze.Centred.Game.Proof.Figures.Rounding` at the constants of ML-DSA-87.
/-! # The errors of rounding a uniform direction -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace Nat Topology
open Filter

/-- A weight for each frequency. -/
def weight (m : ℤ) : ℝ := max 1 |(m : ℝ)| ^ (-(126 / 257) : ℝ)
/-- The constant in the decay of the characteristic function on the lattice of frequencies. -/
def decay : ℝ := dens * (2 * 3 ^ 127 * (127 ! : ℕ)) / 25000 ^ 126

theorem weight_pos (m : ℤ) : 0 < weight m := by unfold weight; positivity
theorem decay_pos : 0 < decay := by
  have := dens_pos
  unfold decay; positivity

set_option exponentiation.threshold 300 in
theorem decay_le : 1 + decay * 11 ^ 257 ≤ 1.05 * (1 - 1 / 10000) ^ 257 := by
  have a : decay * 11 ^ 257 ≤ 1 / 100 := by
    rw [decay, dens, show 255‼ = ∏ i ∈ range 128, (2 * i + 1) by decide +kernel]
    simp only [prod_range_succ, range_zero, prod_empty, Nat.factorial]
    norm_num
  have b := one_add_mul_le_pow (a := (-(1 / 10000) : ℝ)) (by norm_num) 257
  rw [← sub_eq_add_neg] at b
  push_cast at b
  generalize (1 - 1 / 10000 : ℝ) ^ 257 = q at b ⊢
  generalize decay * 11 ^ 257 = r at a ⊢
  norm_num at b ⊢
  linarith

theorem lattice_wave (m : Fin 257 → ℤ) : ‖∫ u, ∏ t, Complex.exp (2 * π * Complex.I * m t * (2 ^ 12 * u t : ℝ)) ∂sphereLaw 257‖ ≤
    (if m = 0 then 1 else 0) + decay * ∏ t, weight (m t) := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  let M : Vec 257 := WithLp.toLp 2 fun t => (m t : ℝ)
  have e (u : Vec 257) : ∏ t, Complex.exp (2 * π * Complex.I * m t * (2 ^ 12 * u t : ℝ)) =
      Complex.exp (Complex.I * (-⟪(-(2 * π * 2 ^ 12) : ℝ) • M, u⟫ : ℝ)) := by
    rw [← Complex.exp_sum, real_inner_smul_left, PiLp.inner_apply]
    congr 1
    simp only [M, RCLike.inner_apply, conj_trivial]
    push_cast
    simp only [← sum_neg_distrib, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  simp only [e]
  have w0 : 0 ≤ decay * ∏ t, weight (m t) := mul_nonneg decay_pos.le (prod_nonneg fun t _ => (weight_pos _).le)
  split_ifs with h
  · have : M = 0 := by ext t; simp [M, h]
    simpa [this] using w0
  have each (t : Fin 257) : |(m t : ℝ)| ≤ ‖M‖ := by simpa [M] using PiLp.norm_apply_le M t
  have one : 1 ≤ ‖M‖ := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 h
    exact le_trans (by exact_mod_cast Int.one_le_abs ht) (each t)
  have big : 25000 * ‖M‖ ≤ ‖(-(2 * π * 2 ^ 12) : ℝ) • M‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr; linarith [pi_gt_d2]
  refine (norm_sphere_wave _ (by linarith)).trans ?_
  have := dens_pos
  calc _ ≤ dens * (2 * 3 ^ 127 * (127 ! : ℕ)) / (25000 * ‖M‖) ^ 126 := by gcongr
    _ = decay * (‖M‖ ^ (-(126 / 257) : ℝ)) ^ 257 := by
      rw [← rpow_natCast _ 257, ← rpow_mul (norm_nonneg _), show (-(126 / 257) * (257 : ℕ) : ℝ) = -(126 : ℕ) by norm_num,
        rpow_neg (norm_nonneg _), rpow_natCast, decay, mul_pow, ← div_div, div_eq_mul_inv _ (‖M‖ ^ 126)]
    _ ≤ _ := by
      rw [zero_add]
      refine mul_le_mul_of_nonneg_left ?_ decay_pos.le
      rw [show (‖M‖ ^ (-(126 / 257) : ℝ)) ^ 257 = ∏ _t : Fin 257, ‖M‖ ^ (-(126 / 257) : ℝ) by simp]
      exact prod_le_prod₀ (fun _ _ => by positivity) fun t _ =>
        rpow_le_rpow_of_nonpos (by positivity) (max_le one (each t)) (by norm_num)

theorem Above.nonneg {y S g c} (h : Above y S g c) : 0 ≤ S := (norm_nonneg _).trans h.zero

theorem Above.weighted {y S g c} (h : Above y S g c) (F : Finset ℤ) : ∑ m ∈ F, ‖c m‖ * weight m ≤ S * (1 + |y|) := by
  have S0 := h.nonneg
  have each (m : ℤ) : ‖c m‖ * weight m ≤ (if m = 0 then S else 0) + S * |y| / (2 * π) * |(m : ℝ)| ^ (-(1 + 126 / 257) : ℝ) := by
    split_ifs with hm
    · have : weight m = 1 := by simp [weight, hm]
      rw [this, mul_one, hm]
      exact h.zero.trans (le_add_of_nonneg_right (by positivity))
    · have a : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      rw [zero_add, neg_add, rpow_add (by linarith), rpow_neg_one, ← mul_assoc, ← div_eq_mul_inv, div_div, weight, max_eq_right a]
      exact mul_le_mul_of_nonneg_right (h.other m hm) (by positivity)
  refine (sum_le_sum fun m _ => each m).trans ?_
  rw [sum_add_distrib, ← mul_sum, mul_add, mul_one, sum_ite_eq']
  refine add_le_add (by split_ifs; exacts [le_rfl, S0]) ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2
    ((sum_int_rpow_le (by norm_num) (by norm_num) F).trans ?_))
  linarith [pi_gt_d2]

/-- The mean of a product of such functions over a uniform direction on the scale `2¹²`. -/
theorem mean_above {y S : Fin 257 → ℝ} {g : Fin 257 → ℝ → ℝ} {c : Fin 257 → ℤ → ℂ} (h : ∀ t, Above (y t) (S t) (g t) (c t)) :
    ∫ u, exp (∑ t, y t * (2 ^ 12 * u t - round (2 ^ 12 * u t))) ∂sphereLaw 257 ≤ (∏ t, S t) * (1 + decay * ∏ t, (1 + |y t|)) := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  let P : Finset ℤ → Vec 257 → ℂ := fun F u => ∏ t, ∑ m ∈ F, c t m * Complex.exp (2 * π * Complex.I * m * (2 ^ 12 * u t : ℝ))
  have unit (m : ℤ) (s : ℝ) : ‖Complex.exp (2 * π * Complex.I * m * s)‖ = 1 := by simp [Complex.norm_exp]
  have bound (F : Finset ℤ) (u : Vec 257) : ‖P F u‖ ≤ ∏ t, ∑' m, ‖c t m‖ := by
    rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => (norm_sum_le _ _).trans ?_
    simp only [norm_mul (c t _), unit, mul_one]
    exact (h t).summable.sum_le_tsum F fun _ _ => norm_nonneg _
  have lim (u : Vec 257) : Tendsto (P · u) atTop (𝓝 ((∏ t, g t (2 ^ 12 * u t) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_prod]
    exact tendsto_finsetProd _ fun t _ => (h t).sum _
  have cg : Continuous fun u : Vec 257 => ∏ t, g t (2 ^ 12 * u t) :=
    continuous_finsetProd _ fun t _ => (h t).cont.comp (by fun_prop)
  have whole := tendsto_integral_filter_of_dominated_convergence (μ := sphereLaw 257) (l := atTop) (F := P) (fun _ => ∏ t, ∑' m, ‖c t m‖)
    (.of_forall fun F => Continuous.aestronglyMeasurable (by unfold P; fun_prop)) (.of_forall fun F => .of_forall (bound F))
    (integrable_const _) (.of_forall lim)
  have part (F : Finset ℤ) : ‖∫ u, P F u ∂sphereLaw 257‖ ≤ (∏ t, S t) * (1 + decay * ∏ t, (1 + |y t|)) := by
    simp only [P, prod_univ_sum, prod_mul_distrib]
    rw [integral_finsetSum _ fun m _ => Integrable.of_bound (C := ‖∏ t, c t (m t)‖) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun u => by rw [norm_mul, norm_prod _ fun t => Complex.exp _]; simp only [unit, prod_const_one, mul_one, le_refl])]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun (m : Fin 257 → ℤ) _ => (?_ : _ ≤ (if m = 0 then ∏ t, S t else 0) +
      decay * ∏ t, ‖c t (m t)‖ * weight (m t))).trans ?_)
    · rw [integral_const_mul, norm_mul, norm_prod]
      refine (mul_le_mul_of_nonneg_left (lattice_wave m) (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
      rw [mul_add, prod_mul_distrib, mul_left_comm]
      refine add_le_add ?_ le_rfl
      split_ifs with hm
      · rw [mul_one, hm]; exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => (h t).zero
      · simp
    · rw [sum_add_distrib, ← mul_sum, ← prod_univ_sum (fun _ => F) fun t m => ‖c t m‖ * weight m, sum_ite_eq', mul_add, mul_one,
        mul_left_comm, ← prod_mul_distrib]
      refine add_le_add (by split_ifs; exacts [le_rfl, prod_nonneg fun t _ => (h t).nonneg])
        (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun t _ => sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (weight_pos _).le)
          fun t _ => (h t).weighted F) decay_pos.le)
  have top := le_of_tendsto' whole.norm part
  rw [integral_complex_ofReal, Complex.norm_real] at top
  refine le_trans (integral_mono_of_nonneg (.of_forall fun u => (exp_pos _).le)
    (Integrable.of_bound (C := ∏ t, ∑' m, ‖c t m‖) cg.aestronglyMeasurable (.of_forall fun u => ?_)) (.of_forall fun u => ?_))
    ((le_abs_self _).trans top)
  · rw [← Complex.norm_real]
    exact le_of_tendsto' (lim u).norm (bound · u)
  · simp only [exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun t _ => (h t).above _ _ (abs_sub_round _)

theorem roundingMgf : RoundingMgf := fun y y0 hy => by
  choose g c h using fun t => above (d := 1 / 10000) (by norm_num) (by norm_num) (y t)
  have n0 : 0 < ‖y‖ := norm_pos_iff.2 y0
  have sq := EuclideanSpace.real_norm_sq_eq y
  have a : ∏ t, shc (y t / 2) ≤ shc (‖y‖ / (2 * √257)) ^ 257 := by
    simpa using prod_shc_le (fun t => y t / 2) (‖y‖ / (2 * √257)) (by
      simp only [div_pow, mul_pow, ← sum_div, ← sq, Fintype.card_fin, sq_sqrt (show (0 : ℝ) ≤ 257 by norm_num)]
      push_cast; linarith)
  have b : ∏ t, (1 + |y t|) ≤ 11 ^ 257 := by
    simpa using prod_le_pow_of_sum (z := fun t => 1 + |y t|) (b := 11) (by norm_num) (fun _ => by positivity) (by
      refine (sum_le_sum fun t _ => (?_ : _ ≤ 6 + y t ^ 2 / 20)).trans ?_
      · nlinarith [sq_abs (y t), sq_nonneg (|y t| - 10)]
      · rw [sum_add_distrib, ← sum_div, ← sq]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; nlinarith)
  refine (mean_above h).trans ?_
  rw [shc, if_neg (by positivity)] at a
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_right_comm, mul_comm]
  have := decay_pos
  exact mul_le_mul (le_trans (by gcongr) decay_le) a (prod_nonneg fun _ _ => shc_nonneg _) (by positivity)

end Glaze.Game.Qty
