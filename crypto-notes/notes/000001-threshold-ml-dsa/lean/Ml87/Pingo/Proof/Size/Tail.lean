import Ml87.Pingo.Proof.Base.Size.Tail
import Ml87.Pingo.Proof.Base.Size.Sound
import Ml87.Pingo.Statement.Rows
/-! # The tail at 7.3 nats on the 28 rows, by Chernoff's bound at the slope 0.105 -/
set_option exponentiation.threshold 400
noncomputable section
namespace Ml87.Pingo.Size
open MeasureTheory ProbabilityTheory Real Set Common _root_.Glaze _root_.Pingo.Coin _root_.Pingo.Scores _root_.Pingo.Relation
open _root_.Pingo _root_.Pingo.Bound.Size
open scoped ENNReal NNReal

/-- Steps of 1/32 that cover `s²/508` in shell `l`. -/
def steps (b l : ℕ) : ℕ := (21 * (1025 * b * fine l)) ^ 2 * 32 / (200 ^ 2 * 2 ^ 88 * 508) + 1
/-- The sum over the shells of their chances times `1 + 1.01 e^{s²/508}`, at the scale `2³²`. -/
def weight (b : ℕ) : ℕ := ∑ l ∈ Finset.range 16,
  ((start l - start (l + 1)) * (100 * (10 ^ 7) ^ steps b l + 101 * 10317435 ^ steps b l) / (100 * (10 ^ 7) ^ steps b l) + 1)

lemma under_rise {p : PMF ℤ} {b : ℕ} {A : ℤ} (h : Under p b A) :
    mean p (rise 0.105) ≤ .ofReal (exp (0.105 * (A / 2 ^ 20)) * (weight b / 2 ^ 32)) := by
  refine (h _ (rise_mono (by norm_num))).trans ?_
  rw [weight, Nat.cast_sum, Finset.sum_div, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold steps
  generalize 1025 * b * fine l = E
  generalize start l - start (l + 1) = c₀
  have := projLaw_prob 256 1
  set s : ℝ := 0.105 * (E / 2 ^ 44) with hs
  have a := le_div_succ (x := s ^ 2 / 508 * 32) (n := (21 * E) ^ 2 * 32) (d := 200 ^ 2 * 2 ^ 88 * 508)
    (by norm_num) (le_of_eq (by rw [hs]; push_cast; ring))
  generalize (21 * E) ^ 2 * 32 / (200 ^ 2 * 2 ^ 88 * 508) + 1 = n at a
  have c : exp (s ^ 2 / 508) ≤ 1.0317435 ^ n := by
    have one : exp (1 / 32) ≤ 1.0317435 := (exp_bound' (n := 5) (by norm_num) (by norm_num) (by norm_num)).trans (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le one n)
    rw [← exp_nat_mul, exp_le_exp]; linarith
  have w := le_div_succ (x := c₀ * (1 + 1.01 * 1.0317435 ^ n)) (n := c₀ * (100 * (10 ^ 7) ^ n + 101 * 10317435 ^ n)) (d := 100 * (10 ^ 7) ^ n)
    (by positivity) (le_of_eq (by
      rw [show (1.0317435 : ℝ) = 10317435 / 10 ^ 7 by norm_num, div_pow]; push_cast; field_simp; norm_num; ring))
  generalize c₀ * (100 * (10 ^ 7) ^ n + 101 * 10317435 ^ n) / (100 * (10 ^ 7) ^ n) + 1 = u at w
  have pt (ω : ℝ) : rise 0.105 ⌊(A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * max ω 0⌋ ≤
      .ofReal (exp (0.105 * (A / 2 ^ 20))) * (1 + .ofReal (exp (s * ω))) := by
    refine (rise_floor (by norm_num) _).trans ?_
    rw [mul_add 0.105, exp_add, ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← hs]
    refine mul_le_mul_right ?_ _
    rcases le_total ω 0 with c | c
    · simp [c]
    · simp [c]
  refine (mul_le_mul_right ((lintegral_mono pt).trans ?_) _).trans
    (show ENNReal.ofReal _ * ENNReal.ofReal (exp (0.105 * (A / 2 ^ 20)) * (1 + 1.01 * 1.0317435 ^ n)) ≤ _ from ?_)
  · rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_mul (exp_pos _).le]
    refine mul_le_mul_right ((add_le_add_right (proj_exp s) 1).trans ?_) _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right w (by positivity)

/-- The room in the exponent, for `k` cheaters. -/
def spare (r : Row) (k : ℕ) : ℚ := 0.105 * 2696 -
  (r.active - k : ℕ) * (meanMinus r.Bt / 2 ^ 30 * 0.105 + (r.Bt / 2 ^ 14) ^ 2 * 0.105 ^ 2 / 2 + 0.105) - k * (0.105 * (offMinus r.Bt / 2 ^ 20))
/-- The test on a row for `k` cheaters and `n` bits. -/
def Spare (r : Row) (n k : ℕ) : Prop := meanPlus r.Bt ≤ meanMinus r.Bt ∧ offPlus r.Bt ≤ offMinus r.Bt ∧
  0 ≤ spare r k ∧ weight r.Bt ^ k * 2 ^ n ≤ 2 ^ (32 * k) * 2 ^ ⌊spare r k / 0.6931471808⌋₊
instance (r n k) : Decidable (Spare r n k) := by unfold Spare; infer_instance

lemma tail_rows : ∀ x ∈ rows, ∀ k < min x.1.f (x.1.active - 1) + 1, Spare x.1 (if x.1.B4 = 1011 then 205 else 217) k := by decide +kernel

lemma tail_side {r : Row} {N₀ k : ℕ} (hr : Spare r N₀ k) {p q : PMF ℤ} {M A : ℤ}
    (hM : M ≤ meanMinus r.Bt) (hA : A ≤ offMinus r.Bt) (hp : mean p (rise 0.105) ≤ rounded (M / 2 ^ 30) (var r.Bt) (rise 0.105))
    (hq : Under q r.Bt A) :
    mean (sumOf q k) (fun m => mean (sumOf p (r.active - k)) fun n => ind (7.3 < (n + m : ℤ) * delta)) ≤ 2⁻¹ ^ N₀ := by
  obtain ⟨-, -, s0, c⟩ := hr
  have pt (m n : ℤ) : ind (7.3 < (n + m : ℤ) * delta) ≤ .ofReal (exp (-(0.105 * 2696))) * rise 0.105 m * rise 0.105 n := by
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
  have e : exp (-(0.105 * 2696)) * exp (0.105 * (A / 2 ^ 20)) ^ k *
      exp (M / 2 ^ 30 * 0.105 + var r.Bt * 0.105 ^ 2 / 2 + 0.105) ^ (r.active - k) * 2 ^ N ≤ 1 := by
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
  have g : (w : ℝ) ^ k / 2 ^ (32 * k) * 2 ^ N₀ ≤ 2 ^ N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (2 ^ N : ℝ)]; exact c'
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left g (by positivity))

theorem tail_le {r : Row} {N : ℕ} (hr : ∀ k < min r.f (r.active - 1) + 1, Spare r N k) : worst r tailMean ≤ 2⁻¹ ^ N + 2⁻¹ ^ N := by
  refine Finset.sup_le fun k hk => ?_
  have s := hr k (Finset.mem_range.1 hk)
  rw [tailMean, tops, bottoms, honestTotal, indep_sum, indep_sum, indep_sum]
  refine add_le_add (tail_side s s.1 s.2.1 (plus_le rfl (rise_mono (by norm_num))) (under_top r)) (le_trans (le_of_eq ?_)
    (tail_side s le_rfl le_rfl (minus_le (B := dev r) rfl (rise_mono (by norm_num))) (under_bottom r le_rfl)))
  rw [← mean_sumOf_neg]
  refine congrArg _ (funext fun m => ?_)
  rw [← mean_sumOf_neg]
  refine congrArg _ (funext fun n => congrArg _ (propext ?_))
  push_cast
  constructor <;> intro h <;> linarith

end Ml87.Pingo.Size
