import Nunatak.Band.Proof.Mean.FewMean
import Nunatak.Band.Proof.Mean.FewStepsZ
import Nunatak.Band.Proof.Mean.FewStepsR
import Nunatak.Band.Proof.Mean.Defs
/-! # The frequencies of the opened views that live in at most 68 slots

One slot takes the bound for one slot, two to seven slots take the lower bounds on the number of large coefficients of an
ideal, and more slots take blocks of whole exponents, or runs of two neighbouring exponents from 65 slots on. Each slot
count adds at most `2^-221` to the mean. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- A quotient of whole numbers, as a rational number. -/
theorem over_cast (N D : ℕ) : (N : ℝ) / (D : ℝ) = (((N : ℚ) / (D : ℚ) : ℚ) : ℝ) := by push_cast; rfl

theorem fewOpen1 : 𝔼 A, part 1 1 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR one_pos (by norm_num) (by positivity)
    (fun J hJ => total_one_le shape_modZ (δ := (100253 / 1000000 : ℚ)) (fun x hx => (beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx).trans (by exact_mod_cast (show modZB 2047 4190208 ≤ (100253 / 1000000 : ℚ) by decide +kernel))) J hJ)
    (fun J hJ => total_one_le shape_modR (δ := (106247 / 500000 : ℚ)) (fun x hx => (beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx).trans (by exact_mod_cast (show modRB 2047 4190208 ≤ (106247 / 500000 : ℚ) by decide +kernel))) J hJ)
    221 (by decide +kernel)

theorem fewOpen2 : 𝔼 A, part 2 2 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZ fewSlots.1 (by norm_num) (m := 128) (by norm_num) (by norm_num) (c := (224977 / 250000 : ℚ)) (δ := (134823 / 1000000 : ℚ)) (P := ((32356799354164 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZ_p128.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modR fewSlots.1 (by norm_num) (m := 128) (by norm_num) (by norm_num) (c := (907387 / 1000000 : ℚ)) (δ := (40881 / 125000 : ℚ)) (P := ((129471798819138 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modR_p128.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewOpen3 : 𝔼 A, part 3 3 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZ fewSlots.2.1 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (49591 / 62500 : ℚ)) (δ := (48199 / 500000 : ℚ)) (P := ((45703847761466 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZ_p64.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modR fewSlots.2.1 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (403611 / 500000 : ℚ)) (δ := (36381 / 250000 : ℚ)) (P := ((182919543677718 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modR_p64.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewOpen4 : 𝔼 A, part 4 4 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZ fewSlots.2.2 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (157873 / 200000 : ℚ)) (δ := (3209 / 15625 : ℚ)) (P := ((45703847761466 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZ_p64.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modR fewSlots.2.2 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (798283 / 1000000 : ℚ)) (δ := (14401 / 25000 : ℚ)) (P := ((182919543677718 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modR_p64.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewOpen5 : 𝔼 A, part 5 5 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZ largeFive (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (77841 / 125000 : ℚ)) (δ := (28897 / 250000 : ℚ)) (P := ((64508716145966 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZ_p32.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modR largeFive (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (40311 / 62500 : ℚ)) (δ := (15419 / 100000 : ℚ)) (P := ((258135584378408 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modR_p32.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewOpen6 : 𝔼 A, part 6 6 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZ largeSix (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (614191 / 1000000 : ℚ)) (δ := (142303 / 1000000 : ℚ)) (P := ((64508716145966 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZ_p32.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modR largeSix (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (633547 / 1000000 : ℚ)) (δ := (127147 / 500000 : ℚ)) (P := ((258135584378408 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modR_p32.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewOpen7 : 𝔼 A, part 7 7 Env.modZ Env.modR A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZ shape_modR (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZ largeSeven (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (599509 / 1000000 : ℚ)) (δ := (21547 / 100000 : ℚ)) (P := ((64508716145966 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZ_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZ_p32.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modR largeSeven (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (633261 / 1000000 : ℚ)) (δ := (51817 / 100000 : ℚ)) (P := ((258135584378408 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modR_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modR_p32.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewOpenB8 : 𝔼 A, part 8 8 Env.modZ Env.modR A ≤ (1 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZ shape_modR (m := 32) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZ_p32 modR_p32 (by decide +kernel)

theorem fewOpenB9 : 𝔼 A, part 9 9 Env.modZ Env.modR A ≤ (1 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZ shape_modR (m := 28) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZ_p28 modR_p28 (by decide +kernel)

theorem fewOpenB10 : 𝔼 A, part 10 16 Env.modZ Env.modR A ≤ (7 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZ shape_modR (m := 16) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZ_p16 modR_p16 (by decide +kernel)

theorem fewOpenB17 : 𝔼 A, part 17 28 Env.modZ Env.modR A ≤ (12 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZ shape_modR (m := 9) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZ_p9 modR_p9 (by decide +kernel)

theorem fewOpenB29 : 𝔼 A, part 29 51 Env.modZ Env.modR A ≤ (23 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZ shape_modR (m := 5) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZ_p5 modR_p5 (by decide +kernel)

theorem fewOpenB52 : 𝔼 A, part 52 64 Env.modZ Env.modR A ≤ (13 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZ shape_modR (m := 4) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZ_p4 modR_p4 (by decide +kernel)

theorem fewOpenG65 : 𝔼 A, part 65 68 Env.modZ Env.modR A ≤ (4 : ℕ) / 2 ^ 221 := by
  have bY : ∀ j, gridJ 1 68 ≤ j → j ≤ gridJ 1 65 + 1 → powerR Env.modZ (j / (1 : ℕ)) ≤
      ((if j = 3 then 2316839407370402 else 311498707199148 : ℕ) : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
    intro j h1 h2
    simp only [gridJ] at h1 h2
    norm_num at h1 h2
    rw [Nat.cast_one, div_one, powerR_natCast]
    obtain rfl | rfl : j = 3 ∨ j = 4 := by omega
    · exact modZ_p3
    · exact modZ_p4
  have bW : ∀ j, gridJ 1 68 ≤ j → j ≤ gridJ 1 65 + 1 → powerR Env.modR (j / (1 : ℕ)) ≤
      ((if j = 3 then 3031988661216934 else 853063318344164 : ℕ) : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
    intro j h1 h2
    simp only [gridJ] at h1 h2
    norm_num at h1 h2
    rw [Nat.cast_one, div_one, powerR_natCast]
    obtain rfl | rfl : j = 3 ∨ j = 4 := by omega
    · exact modR_p3
    · exact modR_p4
  exact mean_grid partMean shape_modZ shape_modR (d := 1) (E := 221) _ _ (by norm_num) (by norm_num) (by norm_num) bY bW
    (by decide +kernel)

/-- The mean of the few-slot part of the bound on the opened views. -/
theorem fewOpen : 𝔼 A, part 1 68 Env.modZ Env.modR A ≤ 1 / 2 ^ 214 := by
  refine (mean_split (b := 1) (by norm_num) (by norm_num) fewOpen1 (mean_split (b := 2) (by norm_num) (by norm_num) fewOpen2 (mean_split (b := 3) (by norm_num) (by norm_num) fewOpen3 (mean_split (b := 4) (by norm_num) (by norm_num) fewOpen4 (mean_split (b := 5) (by norm_num) (by norm_num) fewOpen5 (mean_split (b := 6) (by norm_num) (by norm_num) fewOpen6 (mean_split (b := 7) (by norm_num) (by norm_num) fewOpen7 (mean_split (b := 8) (by norm_num) (by norm_num) fewOpenB8 (mean_split (b := 9) (by norm_num) (by norm_num) fewOpenB9 (mean_split (b := 16) (by norm_num) (by norm_num) fewOpenB10 (mean_split (b := 28) (by norm_num) (by norm_num) fewOpenB17 (mean_split (b := 51) (by norm_num) (by norm_num) fewOpenB29 (mean_split (b := 64) (by norm_num) (by norm_num) fewOpenB52 (fewOpenG65)))))))))))))).trans ?_
  norm_num

end Nunatak.Band.Mean
