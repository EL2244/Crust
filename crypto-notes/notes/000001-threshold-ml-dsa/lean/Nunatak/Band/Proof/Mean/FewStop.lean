import Nunatak.Band.Proof.Mean.FewMean
import Nunatak.Band.Proof.Mean.FewStepsZs
import Nunatak.Band.Proof.Mean.FewStepsRs
import Nunatak.Band.Proof.Mean.Defs
import Nunatak.Band.Proof.Mean.FewOpen
/-! # The frequencies of the stopped views that live in at most 48 slots

One slot takes the bound for one slot, two to seven slots take the lower bounds on the number of large coefficients of an
ideal, and more slots take blocks of whole exponents. Each slot
count adds at most `2^-221` to the mean. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

theorem fewStop1 : 𝔼 A, part 1 1 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs one_pos (by norm_num) (by positivity)
    (fun J hJ => total_one_le shape_modZs (δ := (42377 / 1000000 : ℚ)) (fun x hx => (beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx).trans (by exact_mod_cast (show modZsB 2047 4190208 ≤ (42377 / 1000000 : ℚ) by decide +kernel))) J hJ)
    (fun J hJ => total_one_le shape_modRs (δ := (172383 / 1000000 : ℚ)) (fun x hx => (beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx).trans (by exact_mod_cast (show modRsB 2047 4190208 ≤ (172383 / 1000000 : ℚ) by decide +kernel))) J hJ)
    221 (by decide +kernel)

theorem fewStop2 : 𝔼 A, part 2 2 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZs fewSlots.1 (by norm_num) (m := 128) (by norm_num) (by norm_num) (c := (897151 / 1000000 : ℚ)) (δ := (36961 / 500000 : ℚ)) (P := ((79179169546820 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZs_p128.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modRs fewSlots.1 (by norm_num) (m := 128) (by norm_num) (by norm_num) (c := (898097 / 1000000 : ℚ)) (δ := (72637 / 250000 : ℚ)) (P := ((126288050806094 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modRs_p128.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewStop3 : 𝔼 A, part 3 3 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZs fewSlots.2.1 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (162321 / 200000 : ℚ)) (δ := (4737 / 250000 : ℚ)) (P := ((86148218637186 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZs_p64.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modRs fewSlots.2.1 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (162131 / 200000 : ℚ)) (δ := (89457 / 1000000 : ℚ)) (P := ((178402004795772 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modRs_p64.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewStop4 : 𝔼 A, part 4 4 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZs fewSlots.2.2 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (78649 / 100000 : ℚ)) (δ := (143239 / 1000000 : ℚ)) (P := ((86148218637186 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZs_p64.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modRs fewSlots.2.2 (by norm_num) (m := 64) (by norm_num) (by norm_num) (c := (100513 / 125000 : ℚ)) (δ := (107531 / 200000 : ℚ)) (P := ((178402004795772 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modRs_p64.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewStop5 : 𝔼 A, part 5 5 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZs largeFive (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (316281 / 500000 : ℚ)) (δ := (2027 / 125000 : ℚ)) (P := ((98041206104616 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZs_p32.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modRs largeFive (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (644689 / 1000000 : ℚ)) (δ := (83109 / 1000000 : ℚ)) (P := ((251708741880906 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modRs_p32.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewStop6 : 𝔼 A, part 6 6 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZs largeSix (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (1211 / 2000 : ℚ)) (δ := (45873 / 1000000 : ℚ)) (P := ((98041206104616 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZs_p32.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modRs largeSix (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (638833 / 1000000 : ℚ)) (δ := (37061 / 200000 : ℚ)) (P := ((251708741880906 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modRs_p32.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewStop7 : 𝔼 A, part 7 7 Env.modZs Env.modRs A ≤ 1 / 2 ^ 221 :=
  mean_one partMean shape_modZs shape_modRs (by norm_num) (by norm_num) (by positivity)
    (fun J hJ => total_large_le shape_modZs largeSeven (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (76459 / 125000 : ℚ)) (δ := (122997 / 1000000 : ℚ)) (P := ((98041206104616 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modZs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modZs_p32.trans_eq (over_cast _ _)) J hJ)
    (fun J hJ => total_large_le shape_modRs largeSeven (by norm_num) (m := 32) (by norm_num) (by norm_num) (c := (12559 / 20000 : ℚ)) (δ := (58507 / 125000 : ℚ)) (P := ((251708741880906 : ℕ) : ℚ) / ((1000000000000 : ℕ) : ℚ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x hx => beyond_le (fun x a b a0 ha hb => modRs_le a0 ha hb) (by norm_num) hx) (by decide +kernel) (modRs_p32.trans_eq (over_cast _ _)) J hJ)
    221 (by decide +kernel)

theorem fewStopB8 : 𝔼 A, part 8 8 Env.modZs Env.modRs A ≤ (1 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZs shape_modRs (m := 32) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZs_p32 modRs_p32 (by decide +kernel)

theorem fewStopB9 : 𝔼 A, part 9 9 Env.modZs Env.modRs A ≤ (1 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZs shape_modRs (m := 28) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZs_p28 modRs_p28 (by decide +kernel)

theorem fewStopB10 : 𝔼 A, part 10 16 Env.modZs Env.modRs A ≤ (7 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZs shape_modRs (m := 16) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZs_p16 modRs_p16 (by decide +kernel)

theorem fewStopB17 : 𝔼 A, part 17 28 Env.modZs Env.modRs A ≤ (12 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZs shape_modRs (m := 9) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZs_p9 modRs_p9 (by decide +kernel)

theorem fewStopB29 : 𝔼 A, part 29 48 Env.modZs Env.modRs A ≤ (20 : ℕ) / 2 ^ 221 :=
  mean_blocks partMean shape_modZs shape_modRs (m := 5) (D := 1000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    modZs_p5 modRs_p5 (by decide +kernel)

/-- The mean of the few-slot part of the bound on the stopped views. -/
theorem fewStop : 𝔼 A, part 1 stopFew Env.modZs Env.modRs A ≤ 1 / 2 ^ 214 := by
  show 𝔼 A, part 1 48 Env.modZs Env.modRs A ≤ 1 / 2 ^ 214
  refine (mean_split (b := 1) (by norm_num) (by norm_num) fewStop1 (mean_split (b := 2) (by norm_num) (by norm_num) fewStop2 (mean_split (b := 3) (by norm_num) (by norm_num) fewStop3 (mean_split (b := 4) (by norm_num) (by norm_num) fewStop4 (mean_split (b := 5) (by norm_num) (by norm_num) fewStop5 (mean_split (b := 6) (by norm_num) (by norm_num) fewStop6 (mean_split (b := 7) (by norm_num) (by norm_num) fewStop7 (mean_split (b := 8) (by norm_num) (by norm_num) fewStopB8 (mean_split (b := 9) (by norm_num) (by norm_num) fewStopB9 (mean_split (b := 16) (by norm_num) (by norm_num) fewStopB10 (mean_split (b := 28) (by norm_num) (by norm_num) fewStopB17 (fewStopB29)))))))))))).trans ?_
  norm_num

end Nunatak.Band.Mean
