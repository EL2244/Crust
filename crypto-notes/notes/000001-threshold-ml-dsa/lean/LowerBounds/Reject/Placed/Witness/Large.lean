import LowerBounds.Reject.Placed.Witness.Basic
import LowerBounds.Reject.Discrete.Main
/-! # Rime's test at 9, 13 and 17 signers

No suite of Rime has these sizes. The claims take the form of its test, with all parties signing, at constants `m` chosen here. Pieces
have the variances `32 V` and `V`, so a second width of 24,500 goes with a first width of about 138,600.

* `stockLarge`: on stock key parts, at each variance `V` of a piece that keeps the second width within 24,500, no test with a
  key-free proof passes more often than once in 40, 580 and 12,000 attempts. No estimate of hardness enters.
* `testLarge`: at the second width 24,500, on fresh challenges that pass the filter, Rime's test lies in the class. It passes at least once in 2,400, 830,000 and
  790,000,000 attempts on stock key parts, and once in 206, 11,200 and 1,210,000 on the Gaussian key parts of its row for 5 of 5.
* `gaussianLarge`: on these Gaussian key parts and widths, no test with a key-free proof passes more often than once in 61, 1,300
  and 46,000 attempts.

The limits are those of `LowerBounds.Reject.Placed`. -/
noncomputable section
namespace LowerBounds.Reject.Placed
open MeasureTheory Real Finset Common LowerBounds.Reject.Discrete
open Gauss (level)
open scoped ENNReal

/-- A row whose second width is within 24,500 lies in the setting of `AttemptsStockKeys`. -/
theorem row_stock {T : ℕ} {V : ℝ} {D : Type} (hV : V * T ≤ 24500 ^ 2) (M : Model T 11 256 D) (hrow : Row V stock M)
    (ht : M.TestOk) (hP : M.PiecesOk) :
    Mldsa65 (2 ^ 19) { M with width := fun r => if r.val < 5 then 2 ^ 19 else 24500 } ∧
      StockKeys { M with width := fun r => if r.val < 5 then 2 ^ 19 else 24500 } := by
  refine ⟨⟨ht, ⟨fun r => by dsimp only; split_ifs <;> norm_num, hP.2.1, fun r => (hP.2.2 r).trans ?_⟩, rfl, hrow.2.2⟩,
    fun j r => by rw [show _ = M.key j r from rfl, hrow.2.1 j]; rfl⟩
  rw [hrow.1]; dsimp only
  split_ifs
  · exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩) 2
  · exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.2 ⟨by norm_num, hV⟩) 2

theorem ofReal_one_div (N : ℕ) (hN : 0 < N) : ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/-- On stock key parts, with the second width within 24,500, a pass takes 40, 580 and 12,000 attempts. -/
theorem stockLarge (V : ℝ) : (V * 9 ≤ 24500 ^ 2 → AtLeast 9 V stock 40) ∧ (V * 13 ≤ 24500 ^ 2 → AtLeast 13 V stock 580) ∧
    (V * 17 ≤ 24500 ^ 2 → AtLeast 17 V stock 12000) := by
  refine ⟨fun hV D M hrow ht hP hk => ?_, fun hV D M hrow ht hP hk => ?_, fun hV D M hrow ht hP hk => ?_⟩
  · obtain ⟨h1, h2⟩ := row_stock (by exact_mod_cast hV) M hrow ht hP
    exact ((attemptsStockKeys D).1 _ h1 h2 hk).trans_eq (by simpa using (ofReal_one_div 40 (by norm_num)).symm)
  · obtain ⟨h1, h2⟩ := row_stock (by exact_mod_cast hV) M hrow ht hP
    exact ((attemptsStockKeys D).2.1 _ h1 h2 hk).trans_eq (by simpa using (ofReal_one_div 580 (by norm_num)).symm)
  · obtain ⟨h1, h2⟩ := row_stock (by exact_mod_cast hV) M hrow ht hP
    exact ((attemptsStockKeys D).2.2 _ h1 h2 hk).trans_eq (by simpa using (ofReal_one_div 12000 (by norm_num)).symm)

/-- At the second width 24,500, rounded down, and on challenges that pass the filter, Rime's test lies in the class at 9, 13 and 17
signers. -/
theorem testLarge :
    (InClass 9 66600000 stock 2.3742 2400 ∧ InClass 13 46100000 stock 2.8513 830000 ∧
      InClass 17 35300000 stock 3.3362 790000000) ∧
    InClass 9 66600000 (gaussian (14306 / 256) (581 / 256)) 1.8075 206 ∧
      InClass 13 46100000 (gaussian (14306 / 256) (581 / 256)) 2.0477 11200 ∧
      InClass 17 35300000 (gaussian (14306 / 256) (581 / 256)) 2.2786 1210000 := by
  refine ⟨⟨inClass light_stock' ?_ ?_ ?_ ?_ ?_ 64 ?_ (y₁ := 0.986) (y₂ := 0.5531) (X₁ := 1.087) (X₂ := 32.44)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass light_stock' ?_ ?_ ?_ ?_ ?_ 53 ?_ (y₁ := 0.9861) (y₂ := 0.5559) (X₁ := 1.086) (X₂ := 31.49)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass light_stock' ?_ ?_ ?_ ?_ ?_ 47 ?_ (y₁ := 0.9857) (y₂ := 0.5428) (X₁ := 1.089) (X₂ := 36.23)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ ?_ 97 ?_ (y₁ := 0.7325) (y₂ := 0.6524) (X₁ := 6.227) (X₂ := 12.3)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ ?_ 81 ?_ (y₁ := 0.73) (y₂ := 0.6491) (X₁ := 6.354) (X₂ := 12.67)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ ?_ 71 ?_ (y₁ := 0.7286) (y₂ := 0.6473) (X₁ := 6.426) (X₂ := 12.88)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num

/-- At these widths and Gaussian key parts, a pass takes 61, 1,300 and 46,000 attempts. -/
theorem gaussianLarge : AtLeast 9 66600000 (gaussian (14306 / 256) (581 / 256)) 61 ∧
    AtLeast 13 46100000 (gaussian (14306 / 256) (581 / 256)) 1300 ∧
    AtLeast 17 35300000 (gaussian (14306 / 256) (581 / 256)) 46000 := by
  refine ⟨atLeast_gaussian ?_ ?_ ?_ ?_ (ν := 0.060157) (κ := 0.47296) (k := 0.47199) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast_gaussian ?_ ?_ ?_ ?_ (ν := 0.072306) (κ := 0.56848) (k := 0.56708) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast_gaussian ?_ ?_ ?_ ?_ (ν := 0.08263) (κ := 0.64964) (k := 0.64781) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num [sum_range_succ, Nat.factorial, level]

/-- So at 17 of 17 Rime's test on Gaussian key parts passes between once in 1,210,000 and once in 46,000 attempts. -/
theorem seventeen_between : ∃ M : Model 17 11 256 Unit,
    Row 35300000 (gaussian (14306 / 256) (581 / 256)) M ∧ RimeTest 35300000 2.2786 M ∧ M.KeyFree (1 / 2 ^ 64) ∧
      ENNReal.ofReal (1 / 1210000) ≤ M.passHonest ∧ M.passHonest ≤ ENNReal.ofReal (1 / 46000) := by
  obtain ⟨M, h1, h2, h3⟩ := premises_met 17 35300000 2.2786 (gaussian (14306 / 256) (581 / 256))
  obtain ⟨t1, t2, t3, t4⟩ := testLarge.2.2.2 Unit M h1 h2 h3
  exact ⟨M, h1, h3, t3, t4, gaussianLarge.2.2 Unit M h1 t1 t2 t3⟩

end LowerBounds.Reject.Placed
