import Nunatak.Band.Proof.Mean.OpenZ2
import Nunatak.Band.Proof.Mean.OpenR2
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 97 to 128 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 8 to 11, come from the step functions.
One check for each slot count then bounds the mean of the part by `2^-1980` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open2
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 8 then 233699930400710 else if j = 9 then 182189494318078 else if j = 10 then 162016880149782 else if j = 11 then 151532530213888 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 8 then 824371709022222 else if j = 9 then 697932436002254 else if j = 10 then 639941609108112 else if j = 11 then 604563488462308 else 0

theorem bY : ∀ j, gridJ 4 128 ≤ j → j ≤ gridJ 4 97 + 1 →
    powerR (nsqZ (openW 2)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 128 = 8 from rfl] at h1
  rw [show gridJ 4 97 = 10 from rfl] at h2
  interval_cases j
  · exact OpenZ2.pow8.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ2.pow9.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ2.pow10.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ2.pow11.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 128 ≤ j → j ≤ gridJ 4 97 + 1 →
    powerR (nsqR (openW 2)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 128 = 8 from rfl] at h1
  rw [show gridJ 4 97 = 10 from rfl] at h2
  interval_cases j
  · exact OpenR2.pow8.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR2.pow9.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR2.pow10.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR2.pow11.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 97 128 (nsqZ (openW 2)) (nsqR (openW 2)) A ≤ (128 + 1 - 97 : ℕ) / 2 ^ 1980 :=
  mean_grid partMean (shape_nsqZ (openW_ok 2)) (shape_nsqR (openW_ok 2)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 2) * part 97 128 (Env.sqZ (openW 2)) (Env.sqR (openW 2)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 2) (capC_le 2) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open2
