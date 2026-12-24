import MoulinMajority.Sealed.Identify.Progress
import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Live.Hints.Proof.ReachOf
/-! # The bound on misses in numbers -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Moulin.Proof
set_option exponentiation.threshold 1100

theorem miss_upto (G : Setup) (b : G.maxRuns ≤ 2 ^ 64) (c : G.maxKeys ≤ 2 ^ 23) (d : G.maxBatches ≤ 2 ^ 64) {n k j N R : ℕ} {ρ ε x : ℝ} (hN : N ≤ 2 ^ 129)
    (hR : R ≤ 2 ^ 55 + 2 ^ 20) (h0 : 0 ≤ ρ) (e0 : 0 ≤ ε) (h : n.choose j * (ρ + 1 / 2 ^ 238) ^ j / k.choose j ≤ x) :
    missBound G n k j N R 256 ρ ε ≤ 1.001 * (x + 1.001 / 2 ^ 27 + 256 * ε) + 1 / 2 ^ 120 := by
  have r := ratio_le c d
  have b' : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
  have c' : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c
  have N' : (N : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hN
  have R' : (R : ℝ) ≤ 2 ^ 55 + 2 ^ 20 := by exact_mod_cast hR
  have e : blameError G ≤ 2 * (2 ^ 64 / 2 ^ 329) + 2 ^ 23 / 2 ^ 146 := by unfold blameError checkError; gcongr
  have u : ((N : ℝ) + 1) / 2 ^ 368 ≤ 1 / 2 ^ 238 := le_trans (b := (2 ^ 129 + 1) / 2 ^ 368) (by gcongr) (by norm_num)
  have p : (n.choose j : ℝ) * (ρ + ((N : ℝ) + 1) / 2 ^ 368) ^ j / k.choose j ≤ x := le_trans (by gcongr) h
  have v : (N : ℝ) / 2 ^ 241 ≤ 2 ^ 129 / 2 ^ 241 := by gcongr
  have w : (R : ℝ) / 2 ^ 82 ≤ (2 ^ 55 + 2 ^ 20) / 2 ^ 82 := by gcongr
  have top := mul_le_mul r (show (n.choose j : ℝ) * (ρ + ((N : ℝ) + 1) / 2 ^ 368) ^ j / k.choose j + (R : ℝ) / 2 ^ 82 + (256 : ℕ) * (ε + 1 / 2 ^ 198 + (N : ℝ) / 2 ^ 241) ≤
      x + 1.001 / 2 ^ 27 + 256 * ε by generalize (n.choose j : ℝ) * _ / _ = y at p; norm_num at v w ⊢; linarith) (by positivity) (by norm_num)
  rw [missBound]
  norm_num at e
  linarith
theorem miss_least (G : Setup) {n k j N R r : ℕ} {ρ ε : ℝ} (h0 : 0 ≤ ρ) (e0 : 0 ≤ ε) : n.choose j * ρ ^ j / k.choose j ≤ missBound G n k j N R r ρ ε := by
  have one : 1 ≤ samplerFactor G := Real.one_le_exp (by positivity)
  have z : 0 ≤ blameError G := by unfold blameError checkError; positivity
  have p : (n.choose j : ℝ) * ρ ^ j / k.choose j ≤ n.choose j * (ρ + ((N : ℝ) + 1) / 2 ^ 368) ^ j / k.choose j := by gcongr; exact le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_of_le z (le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg p (by positivity)) (by positivity)) (le_mul_of_one_le_left (by positivity) one))
theorem rest_nonneg (G : Setup) (q c M : ℕ) : 0 ≤ addedTerm (.counted q) G c M ∧ 0 ≤ (Gains.counted q).collide 1 c (1 / 2 ^ 384) + (Gains.counted q).collide 1 c (1 / 2 ^ 512) := by
  exact ⟨added_nonneg .., add_nonneg ((gainsGrow.1 q).2.2 _ _ _ le_rfl (by positivity)).2 ((gainsGrow.1 q).2.2 _ _ _ le_rfl (by positivity)).2⟩
theorem error_upto (G : Setup) (a : G.n = 128) (b : G.maxRuns ≤ 2 ^ 64) (c : G.maxKeys ≤ 2 ^ 23) (d : G.maxBatches ≤ 2 ^ 64) {n k j : ℕ} {ρ ε x : ℝ} (hn : n ≤ 2 ^ 28)
    (h0 : 0 ≤ ρ) (e0 : 0 ≤ ε) (h : (n - 1).choose j * (ρ + 1 / 2 ^ 238) ^ j / k.choose j ≤ x) :
    progressError G n k j (2 ^ 128) (2 ^ 40) (2 ^ 40) (2 ^ 20) 256 (2 ^ 48) ρ ε ≤ 1.001 * (x + 1.001 / 2 ^ 27 + 256 * ε) + 1 / 2 ^ 100 := by
  have b' : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
  have n' : (n : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hn
  have g : (n : ℝ) * G.maxRuns / 2 ^ 512 ≤ 2 ^ 28 * 2 ^ 64 / 2 ^ 512 := by gcongr
  have top := miss_upto G b c d (N := 2 ^ 128 + (2 ^ 40 + own G (2 ^ 48)) + moves (2 ^ 40) (2 ^ 48)) (R := 2 ^ 20 + min G.n 128 * 2 ^ 48)
    (by simp only [own, moves, a]; norm_num) (by simp only [a]; norm_num) h0 e0 h
  have ad : addedTerm (.counted (2 ^ 128)) G (2 ^ 40 + own G (2 ^ 48)) (2 ^ 48) + ((Gains.counted (2 ^ 128)).collide 1 (2 ^ 40 + own G (2 ^ 48)) (1 / 2 ^ 384) +
      (Gains.counted (2 ^ 128)).collide 1 (2 ^ 40 + own G (2 ^ 48)) (1 / 2 ^ 512)) ≤ 1 / 2 ^ 120 := by
    simp only [addedTerm, Gains.counted, own, secrets, a]; norm_num
  rw [progressError]
  generalize missBound .. = y at top
  have t : (2 ^ 28 * 2 ^ 64 / 2 ^ 512 + 1 / 2 ^ 120 + 1 / 2 ^ 120 : ℝ) ≤ 1 / 2 ^ 100 := by norm_num
  linarith
theorem error_least (G : Setup) {n k j q n₀ M₀ S₀ r M : ℕ} {ρ ε : ℝ} (h0 : 0 ≤ ρ) (e0 : 0 ≤ ε) :
    (n - 1).choose j * ρ ^ j / k.choose j ≤ progressError G n k j q n₀ M₀ S₀ r M ρ ε :=
  le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (miss_least G h0 e0) (rest_nonneg ..).1)
    (rest_nonneg G _ _ 0).2) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _))
theorem fall (k : ℕ) (x : ℝ) (h : x ≤ k * (1 / 2 ^ 16 - 1 / 2 ^ 238)) : (1 - 1 / 2 ^ 16 + 1 / 2 ^ 238 : ℝ) ^ k ≤ Real.exp (-x) :=
  calc _ ≤ Real.exp (-(1 / 2 ^ 16 - 1 / 2 ^ 238)) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 2 ^ 16 - 1 / 2 ^ 238 : ℝ))]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
theorem exp_half (n : ℕ) : Real.exp (-n) ≤ 1 / 2 ^ n := by
  rw [Real.exp_neg, ← one_div, ← mul_one (n : ℝ), Real.exp_nat_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _)
/-- The ratio of binomials from falling products. -/
theorem ratio_eq {N k j : ℕ} (u : ℝ) : (N.choose j : ℝ) * u ^ j / k.choose j = N.descFactorial j * u ^ j / k.descFactorial j := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul, mul_assoc,
    mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos j).ne')]
theorem ratio_upto {N k j a b s t : ℕ} {u : ℝ} (jk : j ≤ k) (u0 : 0 ≤ u) (hu : u ≤ a / b) (hb : 0 < b) (ht : 0 < t)
    (h : N.descFactorial j * a ^ j * t ≤ s * (k.descFactorial j * b ^ j)) : (N.choose j : ℝ) * u ^ j / k.choose j ≤ s / t := by
  have kp : (0 : ℝ) < k.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.2 jk
  have bp : (0 : ℝ) < (b : ℝ) ^ j := by positivity
  have h' : (N.descFactorial j : ℝ) * a ^ j * t ≤ s * (k.descFactorial j * b ^ j) := by exact_mod_cast h
  rw [ratio_eq]
  refine le_trans (b := N.descFactorial j * (a / b : ℝ) ^ j / k.descFactorial j) (by gcongr) ?_
  rw [div_pow, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast ht), mul_comm ((b : ℝ) ^ j)]
  exact h'
theorem ratio_least {N k j a b : ℕ} (jk : j ≤ k) (hb : 0 < b) (h : k.descFactorial j * b ^ j ≤ N.descFactorial j * a ^ j) : 1 ≤ (N.choose j : ℝ) * (a / b : ℝ) ^ j / k.choose j := by
  have kp : (0 : ℝ) < k.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.2 jk
  have h' : (k.descFactorial j : ℝ) * b ^ j ≤ N.descFactorial j * a ^ j := by exact_mod_cast h
  rw [ratio_eq, div_pow, mul_div_assoc', div_div, one_le_div (by positivity), mul_comm ((b : ℝ) ^ j)]
  exact h'
/-- The same ratio from the number F of other batches. -/
theorem ratio_other {N F j c : ℕ} {x y : ℝ} (h₁ : j + F ≤ N) (x0 : 0 ≤ x) (hx : x ≤ y) (h : N.descFactorial F ≤ c * (N - j).descFactorial F) :
    (N.choose j : ℝ) * x / (N - F).choose j ≤ c * y := by
  have e := Nat.choose_mul (n := N) (k := N - F) (s := j) (by omega)
  rw [Nat.choose_symm (by omega), show N - F - j = N - j - F by omega, Nat.choose_symm (by omega)] at e
  have p : 0 < (N - j).choose F := Nat.choose_pos (by omega)
  have le : N.choose j ≤ c * (N - F).choose j := by
    refine Nat.le_of_mul_le_mul_right ?_ p
    rw [← e, mul_right_comm]
    refine Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos F))
    rwa [← Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have le' : (N.choose j : ℝ) ≤ c * (N - F).choose j := by exact_mod_cast le
  rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega)), mul_right_comm]
  exact mul_le_mul le' hx x0 (by positivity)
attribute [local irreducible] Nat.choose Nat.descFactorial progressError
theorem progressFigures : ProgressFigures := fun G a b c d => by
  have one := fall (2 ^ 20) (15 : ℕ) (by norm_num)
  have two := fall (2 ^ 22) (63 : ℕ) (by norm_num)
  have three := fall (2 ^ 26) (1023 : ℕ) (by norm_num)
  have u0 : (0 : ℝ) ≤ 0.672 + 1 / 2 ^ 238 := by norm_num
  have u1 : (0.672 + 1 / 2 ^ 238 : ℝ) ≤ (67201 : ℕ) / (100000 : ℕ) := by norm_num
  have p0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ 16 + 1 / 2 ^ 238 := by norm_num
  have f₁ := error_upto G a b c d (n := 33) (k := 32) (j := 32) (ε := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
    (ratio_upto (N := 33 - 1) (s := 8) (t := 10 * 2 ^ 18) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₂ := error_upto G a b c d (n := 129) (k := 120) (j := 104) (ε := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
    (ratio_upto (N := 129 - 1) (s := 1) (t := 2 ^ 38) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₃ := error_upto G a b c d (n := 129) (k := 112) (j := 80) (ε := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
    (ratio_upto (N := 129 - 1) (s := 8) (t := 10 * 2 ^ 20) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₄ := error_upto G a b c d (n := 268) (k := 218) (j := 118) (ε := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
    (ratio_upto (N := 268 - 1) (s := 9) (t := 10 * 2 ^ 20) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₅ := error_upto G a b c d (n := 3385) (k := 2417) (j := 436) (ε := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
    (ratio_upto (N := 3385 - 1) (s := 9) (t := 10 * 2 ^ 20) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₆ := error_upto G a b c d (n := 2 ^ 20 + 1) (k := 2 ^ 20) (j := 2 ^ 20) (ρ := 1 - 1 / 2 ^ 16) (ε := 1.001 / 2 ^ 20) (x := 1 / 2 ^ 15) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul, div_one]; exact one.trans (exp_half 15))
  have r₇ := ratio_other (N := 2 ^ 23) (F := 49) (j := 2 ^ 22) (c := 2 ^ 50) (by norm_num) (pow_nonneg p0 _) (two.trans (exp_half 63)) (by decide +kernel)
  have f₇ := error_upto G a b c d (n := 2 ^ 23 + 1) (k := 2 ^ 23 - 49) (j := 2 ^ 22) (ρ := 1 - 1 / 2 ^ 16) (ε := 1.001 / 2 ^ 20) (x := 1 / 2 ^ 13) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Nat.add_sub_cancel]; exact r₇.trans (by norm_num))
  have r₈ := ratio_other (N := 2 ^ 27) (F := 967) (j := 2 ^ 26) (c := 2 ^ 968) (by norm_num) (pow_nonneg p0 _) (three.trans (exp_half 1023)) (by decide +kernel)
  have f₈ := error_upto G a b c d (n := 2 ^ 27 + 1) (k := 2 ^ 27 - 967) (j := 2 ^ 26) (ρ := 1 - 1 / 2 ^ 16) (ε := 1.001 / 2 ^ 20) (x := 1 / 2 ^ 55) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Nat.add_sub_cancel]; exact r₈.trans (by norm_num))
  refine ⟨f₁.trans (by norm_num), f₂.trans (by norm_num), f₃.trans (by norm_num), fun j hj => ?_, f₄.trans (by norm_num), f₅.trans (by norm_num), f₆.trans (by norm_num),
    f₇.trans (by norm_num), f₈.trans (by norm_num)⟩
  have low := ratio_least (N := 129 - 1) (a := 672) (b := 1000) hj (by decide) ((by decide +kernel : ∀ j ≤ 86, Nat.descFactorial 86 j * 1000 ^ j ≤ Nat.descFactorial (129 - 1) j * 672 ^ j) j hj)
  rw [show ((672 : ℕ) / (1000 : ℕ) : ℝ) = 0.672 by norm_num] at low
  exact low.trans (error_least G (by norm_num) (by norm_num))
end MoulinMajority.Sealed.Identify
