import Pingo.Bound.Proof.Size.Sound
/-! # The tail at 7.3 nats, by the moment generating functions of the scores -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Bound.Size
open MeasureTheory ProbabilityTheory Real Set Common Glaze Pingo.Coin Pingo.Scores Pingo.Relation
open scoped ENNReal NNReal

/-- `e^{t x}`. -/
def rise (t : ℝ) (x : ℤ) : ℝ≥0∞ := .ofReal (exp (t * x))

variable {t : ℝ}

lemma rise_mono (h : 0 ≤ t) : Monotone (rise t) := fun _ _ c =>
  ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (Int.cast_le.2 c) h))

lemma rise_add (x y : ℤ) : rise t (x + y) = rise t x * rise t y := by
  rw [rise, rise, rise, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Int.cast_add, mul_add]

lemma rise_floor (h : 0 ≤ t) (y : ℝ) : rise t ⌊y⌋ ≤ .ofReal (exp (t * y)) :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (Int.floor_le y) h))

lemma mean_rise (p : PMF ℤ) (n : ℕ) : mean (sumOf p n) (rise t) = mean p (rise t) ^ n := by
  induction n with
  | zero => simp [sumOf, each, rise]
  | succ n ih => simp only [mean_sumOf, rise_add, mean_mul, mean_mul_const, ih, pow_succ']

lemma rounded_rise (h : 0 ≤ t) (μ : ℝ) (v : ℝ≥0) : rounded μ v (rise t) ≤ .ofReal (exp (μ * t + v * t ^ 2 / 2 + t)) := by
  rw [rounded, ← lintegral_exp]
  refine (setLIntegral_mono' measurableSet_Icc fun u hu => lintegral_mono fun y => (rise_floor h _).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ t * y + t by nlinarith [hu.2])))).trans ?_
  simp

lemma proj_exp (s : ℝ) : ∫⁻ ω, .ofReal (exp (s * ω)) ∂projLaw 256 1 ≤ .ofReal (1.01 * exp (s ^ 2 / 508)) := by
  have v0 : (254⁻¹ : ℝ≥0) ≠ 0 := by simp
  have r : √(2 * π * (254⁻¹ : ℝ≥0)) ≤ 0.1573 := sqrt_le_iff.2 ⟨by norm_num, by push_cast; linarith [pi_lt_d4]⟩
  have r0 : 0 < √(2 * π * (254⁻¹ : ℝ≥0)) := sqrt_pos.2 (by push_cast; positivity)
  have e := lintegral_exp 0 254⁻¹ s 0
  rw [gaussianReal_of_var_ne_zero _ v0, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at e
  refine (lintegral_proj 127 (by fun_prop)).trans_le ((mul_le_mul' (ENNReal.ofReal_le_ofReal wallis_le)
    ((setLIntegral_mono' measurableSet_Ioo (g := fun x => .ofReal 0.1573 * (gaussianPDF 0 254⁻¹ x * .ofReal (exp (s * x + 0))))
      fun x hx => ?_).trans (setLIntegral_le_lintegral _ _))).trans ?_)
  · rw [add_zero, ← mul_assoc, gaussianPDF, ← ENNReal.ofReal_mul (p := 0.1573) (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have a : (1 - x ^ 2) ^ 127 ≤ exp (-(x - 0) ^ 2 / (2 * (254⁻¹ : ℝ≥0))) := by
      rw [show -(x - 0) ^ 2 / (2 * ((254⁻¹ : ℝ≥0) : ℝ)) = (127 : ℕ) * -x ^ 2 by push_cast; ring, exp_nat_mul]
      exact pow_le_pow_left₀ (by nlinarith [hx.1, hx.2]) (by linarith [add_one_le_exp (-x ^ 2)]) _
    rw [gaussianPDFReal, ← mul_assoc]
    exact a.trans (le_mul_of_one_le_left (exp_pos _).le (by rwa [← div_eq_mul_inv, one_le_div r0]))
  · rw [lintegral_const_mul _ (by fun_prop)]
    erw [e]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      show 0 * s + ((254⁻¹ : ℝ≥0) : ℝ) * s ^ 2 / 2 + 0 = s ^ 2 / 508 by push_cast; ring]
    exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (s ^ 2 / 508)])

/-- The sum over the shells of their chances times a power of two over `e^{s²/508}`, at the scale `2³²`. -/
def weight (b : ℕ) : ℕ := ∑ l ∈ Finset.range 16, (start l - start (l + 1)) *
  2 ^ ((33 * (1025 * b * fine l)) ^ 2 * 10 ^ 10 / (200 ^ 2 * 2 ^ 88 * 508 * 6931471803) + 1)

lemma under_rise {p : PMF ℤ} {b : ℕ} {A : ℤ} (h : Under p b A) :
    mean p (rise 0.165) ≤ .ofReal (exp (0.165 * (A / 2 ^ 20) + 0.7) * (weight b / 2 ^ 32)) := by
  refine (h _ (rise_mono (by norm_num))).trans ?_
  rw [weight, Nat.cast_sum, Finset.sum_div, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_le_sum fun l _ => ?_
  generalize 1025 * b * fine l = E
  have := projLaw_prob 256 1
  set s : ℝ := 0.165 * (E / 2 ^ 44) with hs
  have a := le_div_succ (x := s ^ 2 / 508 / 0.6931471803) (n := (33 * E) ^ 2 * 10 ^ 10) (d := 200 ^ 2 * 2 ^ 88 * 508 * 6931471803)
    (by norm_num) (le_of_eq (by rw [hs]; push_cast; ring))
  generalize (33 * E) ^ 2 * 10 ^ 10 / (200 ^ 2 * 2 ^ 88 * 508 * 6931471803) + 1 = n at a
  have c : exp (s ^ 2 / 508) ≤ 2 ^ n := by
    rw [← exp_log two_pos, ← exp_nat_mul, exp_le_exp]
    rw [div_le_iff₀ (by norm_num)] at a
    exact a.trans (mul_le_mul_of_nonneg_left log_two_gt_d9.le n.cast_nonneg)
  have d : 1 + 1.01 * exp (s ^ 2 / 508) ≤ exp 0.7 * 2 ^ n := by
    have : (2.01 : ℝ) ≤ exp 0.7 := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 6)
    nlinarith [one_le_pow₀ (n := n) (one_le_two (α := ℝ))]
  have pt (ω : ℝ) : rise 0.165 ⌊(A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * max ω 0⌋ ≤
      .ofReal (exp (0.165 * (A / 2 ^ 20))) * (1 + .ofReal (exp (s * ω))) := by
    refine (rise_floor (by norm_num) _).trans ?_
    rw [mul_add 0.165, exp_add, ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← hs]
    refine mul_le_mul_right ?_ _
    rcases le_total ω 0 with c | c
    · simp [c]
    · simp [c]
  refine (mul_le_mul_right ((lintegral_mono pt).trans ?_) _).trans
    (le_of_eq (a := ENNReal.ofReal _ * ENNReal.ofReal (exp (0.165 * (A / 2 ^ 20)) * (exp 0.7 * 2 ^ n))) ?_)
  · rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_mul (exp_pos _).le]
    refine mul_le_mul_right ((add_le_add_right (proj_exp s) 1).trans ?_) _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal d
  · rw [← ENNReal.ofReal_mul (by positivity), exp_add]; congr 1; push_cast; ring

/-- The room in the exponent, for `k` cheaters. -/
def spare (r : Row) (k : ℕ) : ℚ := 0.165 * 2696 -
  (r.active - k : ℕ) * (meanMinus r.Bt / 2 ^ 30 * 0.165 + (r.Bt / 2 ^ 14) ^ 2 * 0.165 ^ 2 / 2 + 0.165) -
  k * (0.165 * (offMinus r.Bt / 2 ^ 20) + 0.7)

lemma tail_checked : ∀ r ∈ rows, ∀ k < min r.f (r.active - 1) + 1, meanPlus r.Bt ≤ meanMinus r.Bt ∧ offPlus r.Bt ≤ offMinus r.Bt ∧
    0 ≤ spare r k ∧ weight r.Bt ^ k * 2 ^ 354 ≤ 2 ^ (32 * k) * 2 ^ ⌊spare r k / 0.6931471808⌋₊ := by decide +kernel

lemma tail_side {r : Row} (hr : r ∈ rows) {k : ℕ} (hk : k < min r.f (r.active - 1) + 1) {p q : PMF ℤ} {M A : ℤ}
    (hM : M ≤ meanMinus r.Bt) (hA : A ≤ offMinus r.Bt) (hp : mean p (rise 0.165) ≤ rounded (M / 2 ^ 30) (var r.Bt) (rise 0.165))
    (hq : Under q r.Bt A) :
    mean (sumOf q k) (fun m => mean (sumOf p (r.active - k)) fun n => ind (7.3 < (n + m : ℤ) * delta)) ≤ 2⁻¹ ^ 354 := by
  obtain ⟨-, -, s0, c⟩ := tail_checked r hr k hk
  have pt (m n : ℤ) : ind (7.3 < (n + m : ℤ) * delta) ≤ .ofReal (exp (-(0.165 * 2696))) * rise 0.165 m * rise 0.165 n := by
    by_cases h : 7.3 < (n + m : ℤ) * delta
    swap; · rw [ind_neg h]; exact zero_le
    rw [ind_pos h]
    rw [mul_assoc, ← rise_add, rise, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_comm m]
    refine ENNReal.one_le_ofReal.2 (one_le_exp ?_)
    have : (2696 : ℝ) ≤ (n + m : ℤ) := by
      by_contra c
      nlinarith [Scores.Proof.delta_mem.2, Scores.Proof.delta_pos, not_le.1 c]
    linarith
  refine (mean_mono _ fun m _ => mean_mono _ fun n _ => pt m n).trans ?_
  simp only [mean_mul, mean_mul_const, mean_rise]
  have u := under_rise hq
  generalize weight r.Bt = w at c u
  refine (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' u k) _) (pow_le_pow_left' (hp.trans (rounded_rise (by norm_num) _ _)) _)).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have f := (Rat.cast_le (K := ℝ)).2 (Nat.floor_le (div_nonneg s0 (show (0 : ℚ) ≤ 0.6931471808 by norm_num)))
  have c' := (Nat.cast_le (α := ℝ)).2 c
  generalize ⌊spare r k / 0.6931471808⌋₊ = N at f c'
  have e : exp (-(0.165 * 2696)) * exp (0.165 * (A / 2 ^ 20) + 0.7) ^ k *
      exp (M / 2 ^ 30 * 0.165 + var r.Bt * 0.165 ^ 2 / 2 + 0.165) ^ (r.active - k) * 2 ^ N ≤ 1 := by
    rw [show (2 : ℝ) ^ N = exp (N * log 2) by rw [exp_nat_mul, exp_log two_pos], ← exp_nat_mul, ← exp_nat_mul, ← exp_add,
      ← exp_add, ← exp_add, exp_le_one_iff]
    have a1 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 hM) (r.active - k).cast_nonneg
    have a2 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 hA) k.cast_nonneg
    have a3 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (N.cast_nonneg (α := ℝ))
    rw [spare] at f
    simp only [var]
    push_cast at f ⊢
    rw [le_div_iff₀ (by norm_num)] at f
    linarith
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c'
  rw [mul_pow, div_pow, ← pow_mul, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ e
  have g : (w : ℝ) ^ k / 2 ^ (32 * k) * 2 ^ 354 ≤ 2 ^ N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (2 ^ N : ℝ)]; exact c'
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left g (by positivity))

theorem tail_le {r : Row} (hr : r ∈ rows) : worst r tailMean ≤ 2⁻¹ ^ 354 + 2⁻¹ ^ 354 := by
  refine Finset.sup_le fun k hk => ?_
  obtain ⟨a, b, -⟩ := tail_checked r hr k (Finset.mem_range.1 hk)
  rw [tailMean, tops, bottoms, honestTotal, indep_sum, indep_sum, indep_sum]
  refine add_le_add (tail_side hr (Finset.mem_range.1 hk) a b (plus_le rfl (rise_mono (by norm_num))) (under_top r)) (le_trans (le_of_eq ?_)
    (tail_side hr (Finset.mem_range.1 hk) le_rfl le_rfl (minus_le (B := dev r) rfl (rise_mono (by norm_num))) (under_bottom r le_rfl)))
  rw [← mean_sumOf_neg]
  refine congrArg _ (funext fun m => ?_)
  rw [← mean_sumOf_neg]
  refine congrArg _ (funext fun n => congrArg _ (propext ?_))
  push_cast
  constructor <;> intro h <;> linarith

end Pingo.Bound.Size
