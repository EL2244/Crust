import Nunatak.Band.Proof.Mean.OpenZ3
import Nunatak.Band.Proof.Mean.OpenR3
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 129 to 160 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 6 to 8, come from the step functions.
One check for each slot count then bounds the mean of the part by `2^-2424` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open3
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 6 then 276732778629172 else if j = 7 then 200040102965740 else if j = 8 then 176351605043860 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 6 then 963788611401388 else if j = 7 then 773975146546578 else if j = 8 then 701565594446778 else 0

theorem bY : ∀ j, gridJ 4 160 ≤ j → j ≤ gridJ 4 129 + 1 →
    powerR (nsqZ (openW 3)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 160 = 6 from rfl] at h1
  rw [show gridJ 4 129 = 7 from rfl] at h2
  interval_cases j
  · exact OpenZ3.pow6.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ3.pow7.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ3.pow8.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 160 ≤ j → j ≤ gridJ 4 129 + 1 →
    powerR (nsqR (openW 3)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 160 = 6 from rfl] at h1
  rw [show gridJ 4 129 = 7 from rfl] at h2
  interval_cases j
  · exact OpenR3.pow6.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR3.pow7.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR3.pow8.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 129 160 (nsqZ (openW 3)) (nsqR (openW 3)) A ≤ (160 + 1 - 129 : ℕ) / 2 ^ 2424 :=
  mean_grid partMean (shape_nsqZ (openW_ok 3)) (shape_nsqR (openW_ok 3)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 3) * part 129 160 (Env.sqZ (openW 3)) (Env.sqR (openW 3)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 3) (capC_le 3) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open3
