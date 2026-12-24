import Ml87.Glaze.Centred.Game.Proof.Figures.Plan
import Ml87.Glaze.Centred.Game.Proof.Premises.Masses
import Ml87.Glaze.Pingo.Squares.Proof.Tail
import Ml87.Glaze.Common.Tools.GaussTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
-- A copy of `Glaze.Centred.Game.Proof.Figures.FailsMgf` at the constants of ML-DSA-87.
/-! # Honest failure: the moments of the four parts of the gap -/
noncomputable section
namespace Glaze.Game.Qty.Gap
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open Pingo.Squares (err err_mgf)
open scoped ENNReal RealInnerProductSpace Nat

/-- A tangent of the concave function `log (sinh √s / √s)`, near `s = 2`. -/
theorem sinh_le {x : ℝ} (hx : 0 < x) : sinh x / x ≤ exp (0.01762 + 0.148 * x ^ 2) := by
  have fac : ∀ k : ℕ, 2 ≤ k → (k ! : ℝ) ≤ 0.148 ^ k * (2 * k + 1)! := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1 + 1), Nat.factorial_succ (2 * k + 1),
        Nat.factorial_succ k, pow_succ]
      push_cast
      have p : (0 : ℝ) ≤ 0.148 ^ k * (2 * k + 1)! := by positivity
      calc ((k : ℝ) + 1) * k ! ≤ (k + 1) * (0.148 ^ k * (2 * k + 1)!) := by gcongr
        _ ≤ (0.148 * ((2 * k + 1 + 1 + 1) * (2 * k + 1 + 1))) * (0.148 ^ k * (2 * k + 1)!) := by gcongr; nlinarith
        _ = _ := by ring
  have h1 := (Real.hasSum_sinh x).div_const x
  have h2 := (NormedSpace.expSeries_div_hasSum_exp (0.148 * x ^ 2)).mul_left (1.017775 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h2
  have h3 := sum_le_hasSum (range 5) (fun k hk => ?_) (h2.sub h1)
  · have a : (1.017775 : ℝ) ≤ exp 0.01762 := le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
    have e (k : ℕ) : x ^ (2 * k + 1) / (2 * k + 1)! / x = (x ^ 2) ^ k / (2 * k + 1)! := by rw [← pow_mul, pow_succ]; field_simp
    simp only [e, sum_range_succ, sum_range_zero] at h3
    norm_num [Nat.factorial] at h3
    have s0 := sq_nonneg x
    rw [exp_add]
    have b := mul_le_mul_of_nonneg_right a (exp_pos (0.148 * x ^ 2)).le
    generalize x ^ 2 = s at *
    norm_num at b ⊢
    nlinarith [sq_nonneg (s - 2), mul_nonneg s0 (sq_nonneg (s - 2)), mul_nonneg (sq_nonneg s) (sq_nonneg (s - 2))]
  · have k2 : 2 ≤ k := by have := mem_range.not.1 hk; omega
    have e : x ^ (2 * k + 1) / (2 * k + 1)! / x = (x ^ 2) ^ k / (2 * k + 1)! := by rw [← pow_mul, pow_succ]; field_simp
    rw [e, sub_nonneg, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have p : (0 : ℝ) ≤ 0.148 ^ k * (2 * k + 1)! := by positivity
    have : 0 ≤ (x ^ 2) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (fac k k2) this, mul_nonneg this p]

/-- The error of the rounding of a direction. -/
def lost (u : Vec 257) (t : Fin 257) : ℝ := 2 ^ 12 * u t - round (2 ^ 12 * u t)
theorem measurable_lost (y : Vec 257) : Measurable fun u => ∑ t, y t * lost u t :=
  Finset.measurable_sum _ fun t _ => (Measurable.sub (by fun_prop)
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Prem.measurable_round.comp (by fun_prop)))).const_mul _

theorem lintegral_sphere (h : SphereMgf) (v : Vec 257) :
    ∫⁻ u, .ofReal (exp ⟪v, u⟫) ∂sphereLaw 257 ≤ .ofReal (exp (‖v‖ ^ 2 / 514)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (exp ‖v‖) ?_)
    (ae_of_all _ fun _ => (exp_pos _).le)]
  · exact ENNReal.ofReal_le_ofReal (h v)
  · filter_upwards [sphereLaw_ae_norm 257] with u hu
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    simpa only [hu, mul_one] using real_inner_le_norm v u

theorem lintegral_lost (h : RoundingMgf) (y : Vec 257) (hy : ‖y‖ ≤ 160) :
    ∫⁻ u, .ofReal (exp (∑ t, y t * lost u t)) ∂sphereLaw 257 ≤ .ofReal (exp (0.049 + 257 * 0.01762 + 0.037 * ‖y‖ ^ 2)) := by
  by_cases y0 : y = 0
  · subst y0
    simp only [PiLp.zero_apply, zero_mul, sum_const_zero, exp_zero, ENNReal.ofReal_one, lintegral_one, measure_univ]
    exact ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (measurable_lost y).exp.aestronglyMeasurable (exp (∑ t, |y t|))
    (ae_of_all _ fun u => ?_)) (ae_of_all _ fun _ => (exp_pos _).le)]
  · refine ENNReal.ofReal_le_ofReal ((h y y0 hy).trans ?_)
    have x0 : 0 < ‖y‖ / (2 * √257) := div_pos (norm_pos_iff.2 y0) (by positivity)
    have a : (1.05 : ℝ) ≤ exp 0.049 := le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
    refine (mul_le_mul a (pow_le_pow_left₀ (div_pos (sinh_pos_iff.2 x0) x0).le (sinh_le x0) 257)
      (pow_pos (div_pos (sinh_pos_iff.2 x0) x0) _).le (exp_pos _).le).trans_eq ?_
    rw [← exp_nat_mul, ← exp_add, div_pow, mul_pow, sq_sqrt (by norm_num)]
    congr 1; push_cast; ring
  · rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    refine sum_le_sum fun t _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))

/-- Hölder's inequality at the exponents 20 and 20/19, for exponentials. -/
theorem lintegral_exp_add {X : Type} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ} (hf : Measurable f) {a b : ℝ} (c : ℝ)
    (ha : ∫⁻ x, .ofReal (exp (20 * f x)) ∂μ ≤ .ofReal (exp a)) (hb : ∫⁻ x, .ofReal (exp (20 / 19 * g x)) ∂μ ≤ .ofReal (exp b)) :
    ∫⁻ x, .ofReal (exp (f x + g x + c)) ∂μ ≤ .ofReal (exp (c + a / 20 + 19 / 20 * b)) := by
  set K := exp (c + a / 20 + 19 / 20 * b) with hK
  have K0 : 0 < K := exp_pos _
  calc _ ≤ ∫⁻ x, .ofReal (K / 20 * exp (-a)) * .ofReal (exp (20 * f x)) + .ofReal (19 / 20 * K * exp (-b)) * .ofReal (exp (20 / 19 * g x)) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := convexOn_exp.2 (Set.mem_univ (-a + 20 * f x)) (Set.mem_univ (-b + 20 / 19 * g x))
          (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (0 : ℝ) ≤ 19 / 20 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at this
        rw [show f x + g x + c = c + a / 20 + 19 / 20 * b + (1 / 20 * (-a + 20 * f x) + 19 / 20 * (-b + 20 / 19 * g x)) by ring, exp_add, ← hK]
        refine (mul_le_mul_of_nonneg_left this K0.le).trans_eq ?_
        rw [exp_add, exp_add]; ring
    _ ≤ .ofReal (K / 20 * exp (-a)) * .ofReal (exp a) + .ofReal (19 / 20 * K * exp (-b)) * .ofReal (exp b) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          mul_assoc, mul_assoc _ (exp (-b)), ← exp_add, ← exp_add, neg_add_cancel, neg_add_cancel, exp_zero]
        congr 1; ring

theorem mean_unif_fun {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (f : ι → β → ℝ≥0∞) :
    mean (Common.unif (ι → β)) (fun x => ∏ i, f i (x i)) = ∏ i, mean (Common.unif β) (f i) := by
  simp only [mean_unif, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]
/-- Hoeffding's lemma for the coins of the last rounding of the matrix. -/
theorem mean_coins {n N : ℕ} [NeZero N] (z : Fin n → Fin n → ℤ) (c : Fin n → Fin n → ℝ) :
    mean (Common.unif (Fin n → Fin n → Fin N)) (fun w => .ofReal (exp (∑ i, ∑ t, c i t * err N (z i t) (w i t)))) ≤
      .ofReal (exp ((∑ i, ∑ t, c i t ^ 2) / 8)) := by
  simp only [Subgaussian.ofReal_exp_sum, sum_div]
  rw [mean_unif_fun fun i (w : Fin n → Fin N) => ∏ t, ENNReal.ofReal (exp (c i t * err N (z i t) (w t)))]
  refine prod_le_prod' fun i _ => ?_
  rw [mean_unif_fun fun t (w : Fin N) => ENNReal.ofReal (exp (c i t * err N (z i t) w))]
  exact prod_le_prod' fun t _ => err_mgf _ _
theorem abs_err_le {N : ℕ} [NeZero N] (z : ℤ) (w : Fin N) : |err N z w| ≤ 1 := by
  have N0 : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have R0 : (0 : ℝ) < N := by exact_mod_cast N0
  have a := Int.mul_ediv_add_emod (z + w.val) N
  have b := Int.emod_nonneg (z + w.val) N0.ne'
  have c := Int.emod_lt_of_pos (z + w.val) N0
  have d : ((w.val : ℤ)) < N := by exact_mod_cast w.2
  have e1 : (N : ℤ) * ((z + w.val) / N) ≤ z + N := by omega
  have e2 : z - N ≤ (N : ℤ) * ((z + w.val) / N) := by omega
  have f1 : (N : ℝ) * ((z + w.val) / N : ℤ) ≤ z + N := by exact_mod_cast e1
  have f2 : (z : ℝ) - N ≤ N * ((z + w.val) / N : ℤ) := by exact_mod_cast e2
  rw [err, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, ← le_sub_iff_add_le', ← sub_le_iff_le_add', div_le_iff₀ R0, le_div_iff₀ R0]
  constructor <;> linarith

theorem unit_mem : 1.681099 / 10 ^ 12 ≤ unit ∧ unit ≤ 1.6812 / 10 ^ 12 := by
  have := log_two_gt_d9; have := log_two_lt_d9
  rw [unit, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  constructor <;> linarith
/-- The moments of the dither. -/
theorem mean_dithered (θ l : ℝ) : mean (dithered θ) (fun n => .ofReal (exp (l * (n * unit - (θ - 2⁻¹ ^ 29))))) ≤
    .ofReal (exp (0.003 + l ^ 2 * (3.7253 / 10 ^ 9) / 2)) := by
  obtain ⟨u1, u2⟩ := unit_mem
  have u0 : 0 < unit := lt_of_lt_of_le (by norm_num) u1
  have s : 2 ≤ √(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit := by
    rw [le_div_iff₀ u0]; exact le_sqrt_of_sq_le (by nlinarith)
  have e (n : ℤ) : l * (n * unit - (θ - 2⁻¹ ^ 29)) = l * unit * (n - (θ - 2⁻¹ ^ 29) / unit) := by field_simp
  simp only [e]
  refine (Gauss.mgf_le_centre one_le_two s _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have d : Gauss.delta 2 ≤ 0.001 := Gauss.delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two (z := -(10 : ℕ)) (by norm_num)).trans (by
    rw [rpow_neg zero_le_two, rpow_natCast]; norm_num))
  rw [exp_add]
  refine mul_le_mul ((div_le_iff₀ (by linarith)).2 ?_) (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le
  · nlinarith [add_one_le_exp (0.003 : ℝ)]
  · rw [div_pow, sq_sqrt (by positivity), mul_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    gcongr; nlinarith

end Glaze.Game.Qty.Gap
