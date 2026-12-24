import Ml87.Glaze.Pingo.Scores.Proof.Shells
-- A copy of `Pingo.Scores.Proof.Ends`, cut to what is used here, with no constant changed.
/-! # Bounds on the tail of the chi distribution in dimension 257 -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Finset Filter Glaze
open scoped ENNReal Topology

/-- `∫_r^∞ x^k e^{-x²/2} dx`. -/
def upperPart (k : ℕ) (r : ℝ) : ℝ := ∫ x in Set.Ioi r, x ^ k * exp (-x ^ 2 / 2)

theorem integrable_part (k : ℕ) : Integrable fun x : ℝ => x ^ k * exp (-x ^ 2 / 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (s := k) (by norm_num) (neg_one_lt_zero.trans_le k.cast_nonneg)
  refine h.congr (.of_forall fun x => ?_)
  simp only [rpow_natCast]; congr 2; ring

theorem upperPart_step (k : ℕ) (r : ℝ) : upperPart (k + 2) r = r ^ (k + 1) * exp (-r ^ 2 / 2) + (k + 1) * upperPart k r := by
  have d : ∀ x ∈ Set.Ici r, HasDerivAt (fun x : ℝ => -(x ^ (k + 1) * exp (-x ^ 2 / 2)))
      (x ^ (k + 2) * exp (-x ^ 2 / 2) - (k + 1) * (x ^ k * exp (-x ^ 2 / 2))) x := fun x _ => by
    refine (((hasDerivAt_pow (k + 1) x).fun_mul (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp)).fun_neg).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have t : Tendsto (fun x : ℝ => -(x ^ (k + 1) * exp (-x ^ 2 / 2))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (squeeze_zero' ?_ ?_ (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1))).neg <;>
      filter_upwards [eventually_ge_atTop 2] with x hx
    · positivity
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
  have := integral_Ioi_of_hasDerivAt_of_tendsto' d
    (((integrable_part _).sub ((integrable_part k).const_mul _)).integrableOn) t
  rw [integral_sub (integrable_part _).integrableOn ((integrable_part k).const_mul _).integrableOn, integral_const_mul] at this
  unfold upperPart; linarith

/-- The polynomial part after `j` steps. -/
def poly (r : ℚ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => r ^ (2 * j + 1) + (2 * j + 1) * poly r j
/-- The product of the odd numbers below `2 j`. -/
def odds : ℕ → ℚ
  | 0 => 1
  | j + 1 => (2 * j + 1) * odds j

theorem upperPart_even (r : ℚ) (j : ℕ) : upperPart (2 * j) r = poly r j * exp (-(r : ℝ) ^ 2 / 2) + odds j * upperPart 0 r := by
  induction j with
  | zero => simp [poly, odds]
  | succ j ih => rw [Nat.mul_succ, upperPart_step, ih, poly, odds]; push_cast; ring

theorem poly_zero : ∀ j, poly 0 j = 0
  | 0 => rfl
  | j + 1 => by simp [poly, poly_zero j]
theorem odds_pos : ∀ j, 0 < odds j
  | 0 => one_pos
  | j + 1 => mul_pos (by positivity) (odds_pos j)

theorem upperPart_zero_zero : upperPart 0 0 = √(π / 2) := by
  have := integral_gaussian_Ioi (1 / 2)
  rw [show π / (1 / 2) = π / 2 * 2 ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq zero_le_two, mul_div_cancel_right₀ _ two_ne_zero] at this
  rw [← this, upperPart]
  congr 1; funext x; rw [pow_zero, one_mul]; congr 1; ring

theorem upperPart_zero_mem {r : ℝ} (h : 2 ≤ r) : 0 ≤ upperPart 0 r ∧ upperPart 0 r ≤ exp (-r ^ 2 / 2) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity, ?_⟩
  have n : -r / 2 < 0 := by linarith
  refine (setIntegral_mono_on (integrable_part 0).integrableOn (integrableOn_exp_mul_Ioi n r) measurableSet_Ioi
    fun x hx => ?_).trans ?_
  · rw [pow_zero, one_mul]; exact exp_le_exp.2 (by have : r < x := hx; nlinarith)
  · rw [integral_exp_mul_Ioi n, show -r / 2 * r = -r ^ 2 / 2 by ring, neg_div (b := r), neg_div_neg_eq, div_le_iff₀ (by linarith)]
    nlinarith [exp_pos (-r ^ 2 / 2)]

theorem lintegral_chi {r : ℝ} (h : 0 ≤ r) : ∫⁻ x in Set.Ioi r, .ofReal (chiDensity 257 x) = .ofReal (upperPart 256 r) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_part 256).integrableOn (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx => mul_nonneg (pow_nonneg (h.trans (le_of_lt hx)) _) (exp_pos _).le)).symm

theorem upperPart_nonneg {r : ℝ} (h : 0 ≤ r) (k : ℕ) : 0 ≤ upperPart k r :=
  setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (pow_nonneg (h.trans (le_of_lt hx)) _) (exp_pos _).le

theorem chiTotal_eq : chiTotal 257 = odds 128 * √(π / 2) := by
  have := upperPart_even 0 128
  rw [poly_zero, Rat.cast_zero, zero_mul, zero_add, upperPart_zero_zero] at this
  rw [chiTotal, lintegral_chi le_rfl, ENNReal.toReal_ofReal (upperPart_nonneg le_rfl _), this]

theorem tail_part {r : ℝ} (h : 0 ≤ r) : tail 257 r = upperPart 256 r / chiTotal 257 := by
  rw [tail, measureReal_def, chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi h), lintegral_chi h, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (upperPart_nonneg h _), chiTotal, div_eq_inv_mul]

theorem root_mem : 1.253314 ≤ √(π / 2) ∧ √(π / 2) ≤ 1.2533143 :=
  ⟨le_sqrt_of_sq_le (by linarith [pi_gt_d6]), sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d6]⟩⟩

/-- The first twelve terms of the exponential series. -/
def series (y : ℚ) : ℚ := ∑ i ∈ range 12, y ^ i / i.factorial
/-- A lower bound on `e^x`. -/
def expLo (x : ℚ) : ℚ := ((⌊series (x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64) ^ 4096
/-- An upper bound on `e^x`. -/
def expHi (x : ℚ) : ℚ := ((⌈(series (x / 4096) + (x / 4096) ^ 12) * 2 ^ 64⌉ : ℚ) / 2 ^ 64) ^ 4096

theorem exp_split (x : ℝ) : exp x = exp (x / 4096) ^ 4096 := by rw [← exp_nat_mul]; congr 1; push_cast; ring

theorem expLo_le {x : ℚ} (h : 0 ≤ x) : (expLo x : ℝ) ≤ exp x := by
  have s : 0 ≤ series (x / 4096) := sum_nonneg fun i _ => by positivity
  have a : ((⌊series (x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64) ≤ series (x / 4096) := by
    rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
  have p : (0 : ℚ) ≤ (⌊series (x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64 :=
    div_nonneg (by exact_mod_cast Int.floor_nonneg.2 (by positivity)) (by positivity)
  have b : ((series (x / 4096) : ℚ) : ℝ) ≤ exp (x / 4096) := by
    rw [series]; push_cast
    exact sum_le_exp_of_nonneg (div_nonneg (Rat.cast_nonneg.2 h) (by norm_num)) 12
  rw [expLo, Rat.cast_pow, exp_split]
  exact pow_le_pow_left₀ (Rat.cast_nonneg.2 p) ((Rat.cast_le.2 a).trans b) _

theorem le_expHi {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 4096) : exp x ≤ (expHi x : ℝ) := by
  have a : series (x / 4096) + (x / 4096) ^ 12 ≤ (⌈(series (x / 4096) + (x / 4096) ^ 12) * 2 ^ 64⌉ : ℚ) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have x0 : (0 : ℝ) ≤ x / 4096 := div_nonneg (Rat.cast_nonneg.2 h) (by norm_num)
  have b : exp (x / 4096) ≤ ((series (x / 4096) + (x / 4096) ^ 12 : ℚ) : ℝ) := by
    rw [series]; push_cast
    refine (exp_bound' x0 (by rw [div_le_one (by norm_num)]; exact_mod_cast h') (n := 12) (by norm_num)).trans
      (add_le_add_right ?_ _)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
  rw [expHi, Rat.cast_pow, exp_split]
  exact pow_le_pow_left₀ (exp_pos _).le (b.trans (Rat.cast_le.2 a)) _

theorem tail_le {r t : ℚ} (h : 2 ≤ r) (t0 : 0 ≤ t) (c : poly r 128 + odds 128 ≤ t * odds 128 * 1.253314 * expLo (r ^ 2 / 2)) :
    tail 257 r ≤ t := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have c' := (Rat.cast_le (K := ℝ)).2 c
  have e := expLo_le (x := r ^ 2 / 2) (by positivity)
  push_cast at c' e
  rw [tail_part (by linarith), div_le_iff₀ (chiTotal_pos (by norm_num)), upperPart_even r 128, chiTotal_eq]
  have u := mul_le_mul_of_nonneg_left (upperPart_zero_mem r2).2 o.le
  have k : poly r 128 + odds 128 ≤ t * (odds 128 * √(π / 2)) * exp ((r : ℝ) ^ 2 / 2) :=
    c'.trans (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root_mem.1 (by positivity)) (exp_pos _).le))
  have := mul_le_mul_of_nonneg_right k (exp_pos (-(r : ℝ) ^ 2 / 2)).le
  rw [mul_assoc, ← exp_add, show (r : ℝ) ^ 2 / 2 + -(r : ℝ) ^ 2 / 2 = 0 by ring, exp_zero, mul_one] at this
  linarith

theorem lt_tail {r t : ℚ} (h : 2 ≤ r) (h' : r ≤ 64) (t0 : 0 ≤ t)
    (c : t * odds 128 * 1.2533143 * expHi (r ^ 2 / 2) < poly r 128) : t < tail 257 r := by
  have r2 : (2 : ℝ) ≤ r := by exact_mod_cast h
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have c' := (Rat.cast_lt (K := ℝ)).2 c
  have e := le_expHi (x := r ^ 2 / 2) (by positivity) (by nlinarith)
  push_cast at c' e
  rw [tail_part (by linarith), lt_div_iff₀ (chiTotal_pos (by norm_num)), upperPart_even r 128, chiTotal_eq]
  have u := mul_nonneg o.le (upperPart_zero_mem r2).1
  have k : t * (odds 128 * √(π / 2)) * exp ((r : ℝ) ^ 2 / 2) < poly r 128 :=
    lt_of_le_of_lt (by rw [← mul_assoc]; gcongr; exacts [root_mem.2]) c'
  have := mul_lt_mul_of_pos_right k (exp_pos (-(r : ℝ) ^ 2 / 2))
  rw [mul_assoc, ← exp_add, show (r : ℝ) ^ 2 / 2 + -(r : ℝ) ^ 2 / 2 = 0 by ring, exp_zero, mul_one] at this
  linarith

end Pingo.Scores.Proof
