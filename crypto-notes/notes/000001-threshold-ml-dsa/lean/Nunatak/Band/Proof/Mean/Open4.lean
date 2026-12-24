import Nunatak.Band.Proof.Mean.OpenZ4
import Nunatak.Band.Proof.Mean.OpenR4
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 161 to 192 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 5 to 7, come from the step functions.
One check for each slot count then bounds the mean of the part by `2^-2836` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open4
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 5 then 273177247027990 else if j = 6 then 206088500769696 else if j = 7 then 185112101024128 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 5 then 998087660786236 else if j = 6 then 815390218350264 else if j = 7 then 741693268052662 else 0

theorem bY : ∀ j, gridJ 4 192 ≤ j → j ≤ gridJ 4 161 + 1 →
    powerR (nsqZ (openW 4)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 192 = 5 from rfl] at h1
  rw [show gridJ 4 161 = 6 from rfl] at h2
  interval_cases j
  · exact OpenZ4.pow5.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ4.pow6.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ4.pow7.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 192 ≤ j → j ≤ gridJ 4 161 + 1 →
    powerR (nsqR (openW 4)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 192 = 5 from rfl] at h1
  rw [show gridJ 4 161 = 6 from rfl] at h2
  interval_cases j
  · exact OpenR4.pow5.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR4.pow6.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR4.pow7.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 161 192 (nsqZ (openW 4)) (nsqR (openW 4)) A ≤ (192 + 1 - 161 : ℕ) / 2 ^ 2836 :=
  mean_grid partMean (shape_nsqZ (openW_ok 4)) (shape_nsqR (openW_ok 4)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 4) * part 161 192 (Env.sqZ (openW 4)) (Env.sqR (openW 4)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 4) (capC_le 4) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open4
