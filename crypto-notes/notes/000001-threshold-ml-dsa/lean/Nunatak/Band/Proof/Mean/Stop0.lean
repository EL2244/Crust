import Nunatak.Band.Proof.Mean.StopZ
import Nunatak.Band.Proof.Mean.StopR0
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 49 to 64 in the stopped views

The exponents are whole numbers. The power sums at the points `j/1` of the grid, for `j` from 4 to 6, come from the
step functions. One check for each slot count then bounds the mean of the part by `2^-1122` times the number of slot
counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Stop0
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/1`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 4 then 138072268681820 else if j = 5 then 126340839698528 else if j = 6 then 117750614298338 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/1`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 4 then 854744211968296 else if j = 5 then 509176422157088 else if j = 6 then 445023647775570 else 0

theorem bY : ∀ j, gridJ 1 64 ≤ j → j ≤ gridJ 1 49 + 1 →
    powerR Env.sqZs ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 1 64 = 4 from rfl] at h1
  rw [show gridJ 1 49 = 5 from rfl] at h2
  interval_cases j
  · exact StopZ.pow4_1.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow5_1.trans (le_of_eq (by norm_num [TY]))
  · exact StopZ.pow6_1.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 1 64 ≤ j → j ≤ gridJ 1 49 + 1 →
    powerR (Env.sqRs (stopTh 0)) ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 1 64 = 4 from rfl] at h1
  rw [show gridJ 1 49 = 5 from rfl] at h2
  interval_cases j
  · exact StopR0.pow4_1.trans (le_of_eq (by norm_num [TW]))
  · exact StopR0.pow5_1.trans (le_of_eq (by norm_num [TW]))
  · exact StopR0.pow6_1.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 49 64 Env.sqZs (Env.sqRs (stopTh 0)) A ≤ (64 + 1 - 49 : ℕ) / 2 ^ 1122 :=
  mean_grid partMean shape_sqZs (shape_sqRs (stopW_ok 0).1.le (stopW_ok 0).2.1.le) TY TW (d := 1) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capS (stopTh 0) (stopTau 0) * part 49 64 Env.sqZs (Env.sqRs (stopTh 0)) A) ≤
    1 / 2 ^ 214 :=
  stopRoot (stopW_ok 0).1 (stopW_ok 0).2.1 (stopW_ok 0).2.2.1 (capS_le 0) part_le (by decide +kernel)

end Nunatak.Band.Mean.Stop0
