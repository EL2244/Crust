import Mathlib.Analysis.Complex.ExponentialBounds
/-! # The numbers behind the rate of a pass

The chance that a simulated view passes is at least the chance `P` that every coefficient lands in its window, less two
tails: one for a band above its cap of 190, and one for more than 55 hints. With the windows of sizes `a_z = q - 3516` and
`a_r = q - 6780`, `P = (a_z/q)^1280 (a_r/q)^1536` is about `0.1686`. Each tail is bounded by a product over independent
coordinates, which gives `P (9/8)^-191 e^(μ_b/8)` and `P (4/3)^-56 e^(μ_h/3)`, with `μ_b ≤ 169.3` and `μ_h ≤ 41.1` at the
calm bound. The two tails are then under `0.2657 P` and `0.0902 P`, and what is left is above `1/10`. -/
noncomputable section
namespace Nunatak.Band.RateProof

/-- `e^(1/100) ≤ 100/99`, from `1 - x ≤ e^-x`. -/
theorem exp_hundredth : Real.exp (1 / 100) ≤ 100 / 99 := by
  have h := Real.add_one_le_exp (-(1 / 100))
  have e : Real.exp (1 / 100) * Real.exp (-(1 / 100)) = 1 := by rw [← Real.exp_add]; simp
  have p : 0 < Real.exp (1 / 100) := Real.exp_pos _
  nlinarith

/-- `e^(a + b/100) ≤ 2.7182818286^a (100/99)^b`. -/
theorem exp_le_split (a b : ℕ) : Real.exp (a + b / 100) ≤ 2.7182818286 ^ a * (100 / 99) ^ b := by
  have e : Real.exp 1 ^ a * Real.exp (1 / 100) ^ b = Real.exp (a + b / 100) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [← e]
  gcongr
  · exact Real.exp_one_lt_d9.le
  · exact exp_hundredth

/-- The chance that every coefficient of `ψ` and of `ψ'` lands in its window. -/
def inWindows : ℝ := ((8376901 : ℝ) / 8380417) ^ 1280 * ((8373637 : ℝ) / 8380417) ^ 1536

theorem count_windows : 16858 * (8380417 ^ 1280 * 8380417 ^ 1536) ≤ (8376901 ^ 1280 * 8373637 ^ 1536) * 100000 := by
  set_option exponentiation.threshold 4096 in decide

theorem inWindows_ge : 16858 / 100000 ≤ inWindows := by
  unfold inWindows
  rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast count_windows

/-- The tail of the band. -/
theorem band_tail : (8 / 9 : ℝ) ^ 191 * Real.exp (2117 / 100) ≤ 2657 / 10000 := by
  have h := exp_le_split 21 17
  have e : ((21 : ℕ) : ℝ) + ((17 : ℕ) : ℝ) / 100 = 2117 / 100 := by norm_num
  rw [e] at h
  calc (8 / 9 : ℝ) ^ 191 * Real.exp (2117 / 100) ≤ (8 / 9) ^ 191 * (2.7182818286 ^ 21 * (100 / 99) ^ 17) := by gcongr
    _ ≤ 2657 / 10000 := by norm_num

/-- The tail of the hints. -/
theorem hint_tail : (3 / 4 : ℝ) ^ 56 * Real.exp (1370 / 100) ≤ 902 / 10000 := by
  have h := exp_le_split 13 70
  have e : ((13 : ℕ) : ℝ) + ((70 : ℕ) : ℝ) / 100 = 1370 / 100 := by norm_num
  rw [e] at h
  calc (3 / 4 : ℝ) ^ 56 * Real.exp (1370 / 100) ≤ (3 / 4) ^ 56 * (2.7182818286 ^ 13 * (100 / 99) ^ 70) := by gcongr
    _ ≤ 902 / 10000 := by norm_num

/-- **The numbers.** If the counts of `ψ` and of `ψ'` that may join the band sum to at most `X` and `Y` over the coordinates,
and those that may take a hint to at most `W`, then the window chance less the two tails is at least `1/10`. -/
theorem rate_numbers {X Y W : ℝ} (hX : X ≤ 1280 * 2 ^ 19) (hY : Y ≤ 1536 * 2 ^ 18 + 16 * 21504000)
    (hW : W ≤ 16 * 21504000) :
    1 / 10 ≤ (8376901 / 8380417 : ℝ) ^ 1280 * (8373637 / 8380417 : ℝ) ^ 1536 -
      (8 / 9) ^ 191 * ((8376901 / 8380417 : ℝ) ^ 1280 * Real.exp (1 / 8 * X / 8376901)) *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 8 * Y / 8373637)) -
      (3 / 4) ^ 56 * (8376901 / 8380417 : ℝ) ^ 1280 *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 3 * W / 8373637)) := by
  have hP := inWindows_ge
  unfold inWindows at hP
  set P := (8376901 / 8380417 : ℝ) ^ 1280 * (8373637 / 8380417 : ℝ) ^ 1536 with hPdef
  have eb : Real.exp (1 / 8 * X / 8376901) * Real.exp (1 / 8 * Y / 8373637) ≤ Real.exp (2117 / 100) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a : 1 / 8 * X / 8376901 ≤ 1 / 8 * (1280 * 2 ^ 19) / 8376901 := by gcongr
    have b : 1 / 8 * Y / 8373637 ≤ 1 / 8 * (1536 * 2 ^ 18 + 16 * 21504000) / 8373637 := by gcongr
    have c : (1 / 8 * (1280 * 2 ^ 19) / 8376901 : ℝ) + 1 / 8 * (1536 * 2 ^ 18 + 16 * 21504000) / 8373637 ≤ 2117 / 100 := by
      norm_num
    linarith
  have eh : Real.exp (1 / 3 * W / 8373637) ≤ Real.exp (1370 / 100) := by
    refine Real.exp_le_exp.2 ?_
    have a : 1 / 3 * W / 8373637 ≤ 1 / 3 * (16 * 21504000) / 8373637 := by gcongr
    have c : (1 / 3 * (16 * 21504000) / 8373637 : ℝ) ≤ 1370 / 100 := by norm_num
    linarith
  have t1 : (8 / 9 : ℝ) ^ 191 * (Real.exp (1 / 8 * X / 8376901) * Real.exp (1 / 8 * Y / 8373637)) ≤ 2657 / 10000 :=
    le_trans (by gcongr) band_tail
  have t2 : (3 / 4 : ℝ) ^ 56 * Real.exp (1 / 3 * W / 8373637) ≤ 902 / 10000 := le_trans (by gcongr) hint_tail
  have e : P - (8 / 9) ^ 191 * ((8376901 / 8380417 : ℝ) ^ 1280 * Real.exp (1 / 8 * X / 8376901)) *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 8 * Y / 8373637)) -
      (3 / 4) ^ 56 * (8376901 / 8380417 : ℝ) ^ 1280 * ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 3 * W / 8373637)) =
      P * (1 - (8 / 9 : ℝ) ^ 191 * (Real.exp (1 / 8 * X / 8376901) * Real.exp (1 / 8 * Y / 8373637)) -
        (3 / 4 : ℝ) ^ 56 * Real.exp (1 / 3 * W / 8373637)) := by
    rw [hPdef]; ring
  rw [e]
  have hl : (6441 / 10000 : ℝ) ≤ 1 - (8 / 9 : ℝ) ^ 191 * (Real.exp (1 / 8 * X / 8376901) * Real.exp (1 / 8 * Y / 8373637)) -
      (3 / 4 : ℝ) ^ 56 * Real.exp (1 / 3 * W / 8373637) := by linarith
  calc (1 / 10 : ℝ) ≤ 16858 / 100000 * (6441 / 10000) := by norm_num
    _ ≤ _ := mul_le_mul hP hl (by norm_num) (le_trans (by norm_num) hP)

end Nunatak.Band.RateProof
