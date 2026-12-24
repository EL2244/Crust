import Nunatak.Band.Proof.Mean.StopZ
import Nunatak.Band.Proof.Mean.StopR2
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 86 to 128 in the stopped views

The exponents are whole numbers. The power sums at the points `j/1` of the grid, for `j` from 2 to 3, come from the
step functions. One check for each slot count then bounds the mean of the part by `2^-1748` times the number of slot
counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Stop2
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/1`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 2 then 184951181500898 else if j = 3 then 155369956229388 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/1`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 2 then 1241067694031672 else if j = 3 then 598191792051500 else 0

theorem bY : ∀ j, gridJ 1 128 ≤ j → j ≤ gridJ 1 86 + 1 →
    powerR Env.sqZs ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 1 128 = 2 from rfl] at h1
  rw [show gridJ 1 86 = 2 from rfl] at h2
  interval_cases j
  · exact StopZ.pow2_1.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow3_1.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 1 128 ≤ j → j ≤ gridJ 1 86 + 1 →
    powerR (Env.sqRs (stopTh 2)) ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 1 128 = 2 from rfl] at h1
  rw [show gridJ 1 86 = 2 from rfl] at h2
  interval_cases j
  · exact StopR2.pow2_1.trans (le_of_eq (by norm_num [TW]))
  · exact StopR2.pow3_1.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 86 128 Env.sqZs (Env.sqRs (stopTh 2)) A ≤ (128 + 1 - 86 : ℕ) / 2 ^ 1748 :=
  mean_grid partMean shape_sqZs (shape_sqRs (stopW_ok 2).1.le (stopW_ok 2).2.1.le) TY TW (d := 1) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capS (stopTh 2) (stopTau 2) * part 86 128 Env.sqZs (Env.sqRs (stopTh 2)) A) ≤
    1 / 2 ^ 214 :=
  stopRoot (stopW_ok 2).1 (stopW_ok 2).2.1 (stopW_ok 2).2.2.1 (capS_le 2) part_le (by decide +kernel)

end Nunatak.Band.Mean.Stop2
