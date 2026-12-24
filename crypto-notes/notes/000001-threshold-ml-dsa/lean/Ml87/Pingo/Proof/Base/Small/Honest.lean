import Ml87.Pingo.Proof.Base.Size.Honest
import Ml87.Pingo.Proof.Base.Small.Program
/-! # The masses of an honest score, for small deviations -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Room.Size
open MeasureTheory ProbabilityTheory Real Set Polynomial Common Pingo.Coin Pingo.Bound.Size
open Pingo.Scores.Proof
open scoped ENNReal NNReal

/-- A cell far from the mean has at most the density one unit nearer. -/
lemma far_cell {μ n : ℝ} {v : ℝ≥0} (v0 : 0 < (v : ℝ)) (h : 1 ≤ |n - μ|) :
    ∫⁻ u in Icc 0 1, gaussianReal μ v (Icc (n - u) (n + 1 - u)) ≤ .ofReal (gaussianPDFReal μ v (μ + (|n - μ| - 1))) := by
  refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => .ofReal (gaussianPDFReal μ v (μ + (|n - μ| - 1)))) fun u hu => ?_).trans
    (by simp)
  rw [gaussianReal_apply _ (by exact_mod_cast v0.ne')]
  refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => .ofReal (gaussianPDFReal μ v (μ + (|n - μ| - 1))))
    fun y hy => ENNReal.ofReal_le_ofReal ?_).trans (by rw [setLIntegral_const, volume_Icc]; simp)
  have a : |n - μ| - 1 ≤ |y - μ| := by
    have := abs_sub_abs_le_abs_sub (n - μ) (y - μ)
    have b : |n - μ - (y - μ)| ≤ 1 := abs_le.2 ⟨by linarith [hy.2, hu.1], by linarith [hy.1, hu.2]⟩
    linarith
  have b : (|n - μ| - 1) ^ 2 ≤ (y - μ) ^ 2 := by rw [← sq_abs (y - μ)]; exact pow_le_pow_left₀ (by linarith) a 2
  rw [gaussianPDFReal, gaussianPDFReal, add_sub_cancel_left]
  gcongr

lemma honest_le {b : ℕ} (b1 : 108200 ≤ b) (M : ℤ) (j : ℕ) :
    2 ^ 128 * ∫⁻ u in Icc 0 1, gaussianReal (M / 2 ^ 30) (var b) (Icc ((least b M + j : ℤ) - u) ((least b M + j : ℤ) + 1 - u)) ≤
      honest b M j := by
  set μ : ℝ := M / 2 ^ 30 with hμ
  set n : ℝ := ((least b M + j : ℤ) : ℝ) with hn
  have B : (108200 : ℝ) ≤ b := by exact_mod_cast b1
  have v : (var b : ℝ) = (b : ℝ) ^ 2 / 2 ^ 28 := by simp [var]; ring
  have v1 : 43 ≤ (var b : ℝ) := by rw [v, le_div_iff₀ (by positivity)]; nlinarith
  rw [honest, force_eq]
  set z := ((least b M + j) * 2 ^ 30 - M).natAbs with hz
  have e : (z : ℝ) = |n - μ| * 2 ^ 30 := by
    rw [hz, Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos (show (0 : ℝ) < 2 ^ 30 by positivity), ← abs_mul, hn, hμ]
    congr 1; push_cast; ring
  split_ifs with c
  · have c' : (z : ℝ) ≤ 4 * b ^ 2 := by exact_mod_cast c
    refine (mul_le_mul_right (normal_cell (by linarith) ?_) _).trans ?_
    · rw [div_pow, div_le_one (by positivity), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [v, le_div_iff₀ (by positivity)]; linarith) 2
    · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), mul_comm,
        ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (normal_le (by omega) ?_)
      rw [e, mul_pow, sq_abs]; ring
  · have c' : 4 * (b : ℝ) ^ 2 ≤ z := by exact_mod_cast (not_le.1 c).le
    have w : (var b : ℝ) ≤ |n - μ| := by rw [v, div_le_iff₀ (by positivity)]; linarith
    have z1 : 2 ^ 30 ≤ z := by
      have : (2 : ℝ) ^ 30 ≤ z := by rw [e]; nlinarith
      exact_mod_cast this
    refine (mul_le_mul_right (far_cell (by linarith) (by linarith)) _).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), mul_comm,
      ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (normal_le (μ := μ) (n := μ + (|n - μ| - 1)) (z := z - 2 ^ 30) (by omega) ?_))
    · refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (gaussianPDFReal_nonneg ..) ?_) (by positivity)
      rw [add_sub_cancel_left]
      generalize |n - μ| = d at w
      generalize (var b : ℝ) = u at w v1
      have u0 : 0 < u := by linarith
      have : 1 / (2 * u) / 6 ≤ ((d - 1) / u) ^ 2 / 12 := by
        rw [div_pow, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (show u ≤ (d - 1) ^ 2 by nlinarith) u0.le]
      have p1 : 0 ≤ ((d - 1) / u) ^ 4 / 288 := by positivity
      have p2 : 0 ≤ (1 / (2 * u)) ^ 2 / 18 := by positivity
      linarith
    · rw [add_sub_cancel_left, Nat.cast_sub z1, e]; push_cast; ring

/-- What `honestPack` passes on. -/
lemma honestPack_spec {p : PMF ℤ} {b K : ℕ} {M : ℤ} {next : ℕ → ℕ → Bool} (b1 : 108200 ≤ b) (b2 : b ≤ 45 * 2 ^ 14)
    (hp : ∀ g, Monotone g → mean p g ≤ rounded (M / 2 ^ 30) (var b) g) (h : honestPack b K M next = true) :
    ∃ P P', Covers p P (least b M) (2 ^ 128) (3 * 2 ^ 128) (2⁻¹ ^ 136) ∧ Tilts 0 P P' ∧ P.eval 1 < 2 ^ 129 ∧
      P'.eval 1 < 2 ^ 129 ∧ next (P.eval (2 ^ K)) (P'.eval (2 ^ K)) = true := by
  simp only [honestPack, feed_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨m1, m2⟩, go⟩ := h
  set n := 21 * b / 2 ^ 14 + 1 with hn
  obtain ⟨P', t, s, s', go⟩ := spread_spec (P := monomial 0 (2 ^ 108) + poly (honest b M) n) (by simpa using go)
  refine ⟨_, P', covers_of (by omega) t s' (pow_le_of_le_one zero_le (by simp) (by norm_num)) fun g K hg hK => ?_, t, s, s', go⟩
  have cell := honest_le b1 M
  set σ : ℝ := b / 2 ^ 14 with hσ
  set μ : ℝ := M / 2 ^ 30 with hμ
  have v : (var b : ℝ) = σ ^ 2 := by simp [var, hσ]
  have σ1 : 6 ≤ σ := by rw [hσ, le_div_iff₀ (by positivity)]; exact_mod_cast le_trans (by norm_num) b1
  have σ2 : σ ≤ 45 := by rw [hσ, div_le_iff₀ (by positivity)]; exact_mod_cast b2
  have μ1 : μ ≤ 10 := by rw [hμ, div_le_iff₀ (by positivity)]; exact_mod_cast m1
  have s1 (k : ℕ) : ((k * b / 2 ^ 14 : ℕ) : ℝ) ≤ k * σ ∧ k * σ ≤ (k * b / 2 ^ 14 : ℕ) + 1 :=
    ⟨Nat.cast_div_le.trans_eq (by rw [hσ]; push_cast; ring),
      (le_div_succ (x := k * σ) (n := k * b) (d := 2 ^ 14) (by norm_num) (by rw [hσ]; push_cast; linarith)).trans_eq (Nat.cast_succ _)⟩
  have s6 := s1 6
  have s21 := s1 21
  have l1 : ((M / 2 ^ 30 : ℤ) : ℝ) ≤ μ ∧ μ ≤ (M / 2 ^ 30 : ℤ) + 1 := by
    have a := Int.ediv_mul_le M (show (2 : ℤ) ^ 30 ≠ 0 by norm_num)
    have c := (Int.lt_ediv_add_one_mul_self M (show (0 : ℤ) < 2 ^ 30 by norm_num)).le
    rw [hμ, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by exact_mod_cast a, by exact_mod_cast c⟩
  have lo : (least b M : ℝ) = (M / 2 ^ 30 : ℤ) - (6 * b / 2 ^ 14 : ℕ) := by rw [least, Int.cast_sub, Int.cast_natCast]
  have nn : (n : ℝ) = (21 * b / 2 ^ 14 : ℕ) + 1 := by rw [hn, Nat.cast_add]; simp
  generalize ((6 * b / 2 ^ 14 : ℕ) : ℝ) = s₀ at s6 lo
  generalize ((21 * b / 2 ^ 14 : ℕ) : ℝ) = s₁ at s21 nn
  generalize ((M / 2 ^ 30 : ℤ) : ℝ) = m₀ at l1 lo
  simp only [Nat.cast_ofNat] at s6 s21
  have σ0 : 0 < σ := by linarith
  have t0 : 0 ≤ 13.9 / σ - delta := by rw [sub_nonneg, le_div_iff₀ σ0]; nlinarith [delta_mem.2, delta_pos]
  refine (mul_le_mul_right ((hp g hg).trans (rounded_le μ (var b) (least b M) n (s := 5.6 / σ) (by positivity) t0 hg hK)) _).trans ?_
  rw [mul_add, mul_add, act_add, act_monomial, act_poly, Finset.mul_sum, mul_left_comm _ K, mul_comm (2⁻¹ ^ 136)]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)) (mul_le_mul_right (mul_le_mul_right (ofReal_exp_le ?_) _) _)
  · rw [← mul_assoc, Nat.cast_zero, add_zero]
    refine mul_le_mul_left ((mul_le_mul_right (ofReal_exp_le (k := 20) ?_) _).trans (le_of_eq ?_)) _
    · have : 5.6 / σ * (5.6 * σ) ≤ 5.6 / σ * (μ - least b M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [show 5.6 / σ * (5.6 * σ) = 5.6 ^ 2 by field_simp] at this
      rw [v, show σ ^ 2 * (-(5.6 / σ)) ^ 2 = 5.6 ^ 2 by field_simp]
      push_cast; linarith
    · rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 108 * 2 ^ 20 by norm_num, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp)]
      norm_num
  · rw [← mul_assoc]
    exact mul_le_mul_left (cell j) _
  · have : 13.9 / σ * (13.9 * σ) ≤ 13.9 / σ * (least b M + n - 1 - μ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 13.9 / σ * (13.9 * σ) = 13.9 ^ 2 by field_simp] at this
    rw [v, add_sub_cancel, show σ ^ 2 * (13.9 / σ) ^ 2 = 13.9 ^ 2 by field_simp]
    have : delta * (least b M + n) ≤ 0.0027077 * 687 := by nlinarith [delta_mem.2, delta_pos]
    push_cast; linarith

end Pingo.Room.Size
