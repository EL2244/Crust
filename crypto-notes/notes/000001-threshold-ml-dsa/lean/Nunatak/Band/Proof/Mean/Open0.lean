import Nunatak.Band.Proof.Mean.OpenZ0
import Nunatak.Band.Proof.Mean.OpenR0
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 69 to 80 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 12 to 15, come from the step functions.
One check for each slot count then bounds the mean of the part by `2^-1530` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open0
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 12 then 181974581275064 else if j = 13 then 155728592947870 else if j = 14 then 141938501465848 else if j = 15 then 133698641284012 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 12 then 658872821225932 else if j = 13 then 593780990382664 else if j = 14 then 555647475570824 else if j = 15 then 529975090740418 else 0

theorem bY : ∀ j, gridJ 4 80 ≤ j → j ≤ gridJ 4 69 + 1 →
    powerR (nsqZ (openW 0)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 80 = 12 from rfl] at h1
  rw [show gridJ 4 69 = 14 from rfl] at h2
  interval_cases j
  · exact OpenZ0.pow12.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ0.pow13.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ0.pow14.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ0.pow15.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 80 ≤ j → j ≤ gridJ 4 69 + 1 →
    powerR (nsqR (openW 0)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 80 = 12 from rfl] at h1
  rw [show gridJ 4 69 = 14 from rfl] at h2
  interval_cases j
  · exact OpenR0.pow12.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR0.pow13.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR0.pow14.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR0.pow15.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 69 80 (nsqZ (openW 0)) (nsqR (openW 0)) A ≤ (80 + 1 - 69 : ℕ) / 2 ^ 1530 :=
  mean_grid partMean (shape_nsqZ (openW_ok 0)) (shape_nsqR (openW_ok 0)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 0) * part 69 80 (Env.sqZ (openW 0)) (Env.sqR (openW 0)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 0) (capC_le 0) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open0
