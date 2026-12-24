import Nunatak.Band.Proof.Mean.OpenZ1
import Nunatak.Band.Proof.Mean.OpenR1
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 81 to 96 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 10 to 13, come from the step functions.
One check for each slot count then bounds the mean of the part by `2^-1703` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open1
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 10 then 228408420840474 else if j = 11 then 178471685293260 else if j = 12 then 155958824691224 else if j = 13 then 144219056641386 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 10 then 782018782932670 else if j = 11 then 663679108838498 else if j = 12 then 604512760695592 else if j = 13 then 569355081511130 else 0

theorem bY : ∀ j, gridJ 4 96 ≤ j → j ≤ gridJ 4 81 + 1 →
    powerR (nsqZ (openW 1)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 96 = 10 from rfl] at h1
  rw [show gridJ 4 81 = 12 from rfl] at h2
  interval_cases j
  · exact OpenZ1.pow10.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ1.pow11.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ1.pow12.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ1.pow13.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 96 ≤ j → j ≤ gridJ 4 81 + 1 →
    powerR (nsqR (openW 1)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 96 = 10 from rfl] at h1
  rw [show gridJ 4 81 = 12 from rfl] at h2
  interval_cases j
  · exact OpenR1.pow10.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR1.pow11.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR1.pow12.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR1.pow13.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 81 96 (nsqZ (openW 1)) (nsqR (openW 1)) A ≤ (96 + 1 - 81 : ℕ) / 2 ^ 1703 :=
  mean_grid partMean (shape_nsqZ (openW_ok 1)) (shape_nsqR (openW_ok 1)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 1) * part 81 96 (Env.sqZ (openW 1)) (Env.sqR (openW 1)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 1) (capC_le 1) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open1
