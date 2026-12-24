import MoulinMajority.Sealed.Identify.Refusals
import MoulinMajority.Sealed.Identify.Proof.ProgressFigures
/-! # The bound on refusals in numbers -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Spurn
open Classical Finset Common Moulin.Proof
set_option exponentiation.threshold 1100

theorem bound_upto (G : Setup) (b : G.maxRuns ≤ 2 ^ 64) (c : G.maxKeys ≤ 2 ^ 23) (d : G.maxBatches ≤ 2 ^ 64) {n k j N : ℕ} {x : ℝ} (hN : N ≤ 2 ^ 129)
    (h : n.choose j * (0.6178 + 1 / 2 ^ 238 : ℝ) ^ j / k.choose j ≤ x) : refuseBound G n k j N 256 ≤ 1.001 * (x + 1 / 2 ^ 103) + 1 / 2 ^ 120 := by
  have r := ratio_le c d
  have b' : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
  have c' : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c
  have N' : (N : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hN
  have e : blameError G ≤ 2 * (2 ^ 64 / 2 ^ 329) + 2 ^ 23 / 2 ^ 146 := by unfold blameError checkError; gcongr
  have u : ((N : ℝ) + 1) / 2 ^ 368 ≤ 1 / 2 ^ 238 := le_trans (b := (2 ^ 129 + 1) / 2 ^ 368) (by gcongr) (by norm_num)
  have p : (n.choose j : ℝ) * (0.6178 + ((N : ℝ) + 1) / 2 ^ 368) ^ j / k.choose j ≤ x := le_trans (by gcongr) h
  have v : (N : ℝ) / 2 ^ 241 ≤ 2 ^ 129 / 2 ^ 241 := by gcongr
  have top := mul_le_mul r (show (n.choose j : ℝ) * (0.6178 + ((N : ℝ) + 1) / 2 ^ 368) ^ j / k.choose j + (256 : ℕ) * (1 / 2 ^ 198 + (N : ℝ) / 2 ^ 241) ≤ x + 1 / 2 ^ 103 by
    generalize (n.choose j : ℝ) * _ / _ = y at p; norm_num at v ⊢; linarith) (by positivity) (by norm_num)
  rw [refuseBound]
  norm_num at e
  linarith
theorem bound_least (G : Setup) {n k j N r : ℕ} : n.choose j * (0.6178 : ℝ) ^ j / k.choose j ≤ refuseBound G n k j N r := by
  have one : 1 ≤ samplerFactor G := Real.one_le_exp (by positivity)
  have z : 0 ≤ blameError G := by unfold blameError checkError; positivity
  have p : (n.choose j : ℝ) * 0.6178 ^ j / k.choose j ≤ n.choose j * (0.6178 + ((N : ℝ) + 1) / 2 ^ 368) ^ j / k.choose j := by gcongr; exact le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_of_le z (le_trans (le_add_of_le_of_nonneg p (by positivity)) (le_mul_of_one_le_left (by positivity) one))
theorem error_upto (G : Setup) (a : G.n = 128) (b : G.maxRuns ≤ 2 ^ 64) (c : G.maxKeys ≤ 2 ^ 23) (d : G.maxBatches ≤ 2 ^ 64) {n k j : ℕ} {x : ℝ} (hn : n ≤ 2 ^ 24)
    (h : (n - 1).choose j * (0.6178 + 1 / 2 ^ 238 : ℝ) ^ j / k.choose j ≤ x) : refusalError G n k j (2 ^ 128) (2 ^ 40) (2 ^ 40) 256 (2 ^ 48) ≤ 1.001 * x + 1 / 2 ^ 100 := by
  have b' : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
  have n' : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  have g : (n : ℝ) * G.maxRuns / 2 ^ 512 ≤ 2 ^ 24 * 2 ^ 64 / 2 ^ 512 := by gcongr
  have top := bound_upto G b c d (N := 2 ^ 128 + (2 ^ 40 + own G (2 ^ 48)) + moves (2 ^ 40) (2 ^ 48)) (by simp only [own, moves, a]; norm_num) h
  have ad : addedTerm (.counted (2 ^ 128)) G (2 ^ 40 + own G (2 ^ 48)) (2 ^ 48) + ((Gains.counted (2 ^ 128)).collide 1 (2 ^ 40 + own G (2 ^ 48)) (1 / 2 ^ 384) +
      (Gains.counted (2 ^ 128)).collide 1 (2 ^ 40 + own G (2 ^ 48)) (1 / 2 ^ 512)) ≤ 1 / 2 ^ 120 := by
    simp only [addedTerm, Gains.counted, own, secrets, a]; norm_num
  rw [refusalError]
  generalize refuseBound .. = y at top
  have t : (2 ^ 24 * 2 ^ 64 / 2 ^ 512 + 1 / 2 ^ 120 + 1 / 2 ^ 120 + 1.001 * (1 / 2 ^ 103) : ℝ) ≤ 1 / 2 ^ 100 := by norm_num
  linarith
theorem error_least (G : Setup) {n k j q n₀ M₀ r M : ℕ} : (n - 1).choose j * (0.6178 : ℝ) ^ j / k.choose j ≤ refusalError G n k j q n₀ M₀ r M :=
  le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (bound_least G) (rest_nonneg ..).1)
    (rest_nonneg G _ _ 0).2) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _))
attribute [local irreducible] Nat.choose Nat.descFactorial refusalError
theorem refusalFigures : RefusalFigures := fun G a b c d => by
  have u0 : (0 : ℝ) ≤ 0.6178 + 1 / 2 ^ 238 := by norm_num
  have u1 : (0.6178 + 1 / 2 ^ 238 : ℝ) ≤ (61781 : ℕ) / (100000 : ℕ) := by norm_num
  have f₁ := error_upto G a b c d (n := 33) (k := 32) (j := 32) (by norm_num)
    (ratio_upto (N := 33 - 1) (s := 9) (t := 10 * 2 ^ 22) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₂ := error_upto G a b c d (n := 129) (k := 128) (j := 128) (by norm_num)
    (ratio_upto (N := 129 - 1) (s := 9) (t := 10 * 2 ^ 88) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₃ := error_upto G a b c d (n := 129) (k := 120) (j := 108) (by norm_num)
    (ratio_upto (N := 129 - 1) (s := 9) (t := 10 * 2 ^ 51) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₄ := error_upto G a b c d (n := 129) (k := 112) (j := 87) (by norm_num)
    (ratio_upto (N := 129 - 1) (s := 9) (t := 10 * 2 ^ 30) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₅ := error_upto G a b c d (n := 129) (k := 104) (j := 66) (by norm_num)
    (ratio_upto (N := 129 - 1) (s := 9) (t := 10 * 2 ^ 16) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₆ := error_upto G a b c d (n := 226) (k := 176) (j := 97) (by norm_num)
    (ratio_upto (N := 226 - 1) (s := 9) (t := 10 * 2 ^ 20) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  have f₇ := error_upto G a b c d (n := 2890) (k := 1922) (j := 359) (by norm_num)
    (ratio_upto (N := 2890 - 1) (s := 9) (t := 10 * 2 ^ 20) (by decide) u0 u1 (by decide) (by decide) (by decide +kernel))
  refine ⟨f₁.trans (by norm_num), f₂.trans (by norm_num), f₃.trans (by norm_num), f₄.trans (by norm_num), f₅.trans (by norm_num), fun j hj => ?_, f₆.trans (by norm_num),
    f₇.trans (by norm_num)⟩
  have low := ratio_least (N := 129 - 1) (a := 6178) (b := 10000) hj (by decide)
    ((by decide +kernel : ∀ j ≤ 79, Nat.descFactorial 79 j * 10000 ^ j ≤ Nat.descFactorial (129 - 1) j * 6178 ^ j) j hj)
  rw [show ((6178 : ℕ) / (10000 : ℕ) : ℝ) = 0.6178 by norm_num] at low
  exact low.trans (error_least G)
end MoulinMajority.Sealed.Identify.Spurn
