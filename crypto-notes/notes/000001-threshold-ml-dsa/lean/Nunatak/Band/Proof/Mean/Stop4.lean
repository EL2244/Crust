import Nunatak.Band.Proof.Mean.StopZ
import Nunatak.Band.Proof.Mean.StopR4
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 193 to 256 in the stopped views

The exponents are whole numbers. The power sums at the points `j/1` of the grid, for `j` from 1 to 2, come from the
step functions. One check for each slot count then bounds the mean of the part by `2^-2671` times the number of slot
counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Stop4
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/1`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 1 then 284240882920490 else if j = 2 then 184951181500898 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/1`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 1 then 1317956743915674 else if j = 2 then 691302225617516 else 0

theorem bY : ∀ j, gridJ 1 256 ≤ j → j ≤ gridJ 1 193 + 1 →
    powerR Env.sqZs ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 1 256 = 1 from rfl] at h1
  rw [show gridJ 1 193 = 1 from rfl] at h2
  interval_cases j
  · exact StopZ.pow1_1.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow2_1.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 1 256 ≤ j → j ≤ gridJ 1 193 + 1 →
    powerR (Env.sqRs (stopTh 4)) ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 1 256 = 1 from rfl] at h1
  rw [show gridJ 1 193 = 1 from rfl] at h2
  interval_cases j
  · exact StopR4.pow1_1.trans (le_of_eq (by norm_num [TW]))
  · exact StopR4.pow2_1.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 193 256 Env.sqZs (Env.sqRs (stopTh 4)) A ≤ (256 + 1 - 193 : ℕ) / 2 ^ 2671 :=
  mean_grid partMean shape_sqZs (shape_sqRs (stopW_ok 4).1.le (stopW_ok 4).2.1.le) TY TW (d := 1) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capS (stopTh 4) (stopTau 4) * part 193 256 Env.sqZs (Env.sqRs (stopTh 4)) A) ≤
    1 / 2 ^ 214 :=
  stopRoot (stopW_ok 4).1 (stopW_ok 4).2.1 (stopW_ok 4).2.2.1 (capS_le 4) part_le (by decide +kernel)

end Nunatak.Band.Mean.Stop4
