import Nunatak.Band.Proof.Mean.StopZ
import Nunatak.Band.Proof.Mean.StopR3
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 129 to 192 in the stopped views

The exponents are quarters. The power sums at the points `j/4` of the grid, for `j` from 5 to 8, come from the
step functions. One check for each slot count then bounds the mean of the part by `2^-2396` times the number of slot
counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Stop3
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 5 then 236942452047690 else if j = 6 then 212641495913296 else if j = 7 then 196744060805116 else if j = 8 then 184951181500898 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 5 then 1175037634333794 else if j = 6 then 848359737663368 else if j = 7 then 754755838899696 else if j = 8 then 703021030788754 else 0

theorem bY : ∀ j, gridJ 4 192 ≤ j → j ≤ gridJ 4 129 + 1 →
    powerR Env.sqZs ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 192 = 5 from rfl] at h1
  rw [show gridJ 4 129 = 7 from rfl] at h2
  interval_cases j
  · exact StopZ.pow5_4.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow6_4.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow7_4.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow8_4.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 192 ≤ j → j ≤ gridJ 4 129 + 1 →
    powerR (Env.sqRs (stopTh 3)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 192 = 5 from rfl] at h1
  rw [show gridJ 4 129 = 7 from rfl] at h2
  interval_cases j
  · exact StopR3.pow5_4.trans (le_of_eq (by norm_num [TW]))
  · exact StopR3.pow6_4.trans (le_of_eq (by norm_num [TW]))
  · exact StopR3.pow7_4.trans (le_of_eq (by norm_num [TW]))
  · exact StopR3.pow8_4.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 129 192 Env.sqZs (Env.sqRs (stopTh 3)) A ≤ (192 + 1 - 129 : ℕ) / 2 ^ 2396 :=
  mean_grid partMean shape_sqZs (shape_sqRs (stopW_ok 3).1.le (stopW_ok 3).2.1.le) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capS (stopTh 3) (stopTau 3) * part 129 192 Env.sqZs (Env.sqRs (stopTh 3)) A) ≤
    1 / 2 ^ 214 :=
  stopRoot (stopW_ok 3).1 (stopW_ok 3).2.1 (stopW_ok 3).2.2.1 (capS_le 3) part_le (by decide +kernel)

end Nunatak.Band.Mean.Stop3
