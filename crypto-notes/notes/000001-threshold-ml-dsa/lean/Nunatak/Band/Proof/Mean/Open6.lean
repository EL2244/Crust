import Nunatak.Band.Proof.Mean.OpenZ6
import Nunatak.Band.Proof.Mean.OpenR6
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 225 to 256 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 4 to 5, come from the step functions (and from
Parseval's identity at 1). One check for each slot count then bounds the mean of the part by `2^-3259` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open6
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 4 then 309365918938993 else if j = 5 then 224922714585558 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 4 then 1129138315904608 else if j = 5 then 892029683557738 else 0

theorem bY : ∀ j, gridJ 4 256 ≤ j → j ≤ gridJ 4 225 + 1 →
    powerR (nsqZ (openW 6)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 256 = 4 from rfl] at h1
  rw [show gridJ 4 225 = 4 from rfl] at h2
  interval_cases j
  · rw [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, powerR_natCast]
    refine (power_nsqZ_one (openW_ok 6)).trans ?_
    rw [show openW 6 = (⟨13 / 262144, 1 / 256, 13 / 262144, 1 / 256, 27 / 524288⟩ : Env.Weights) from rfl]
    norm_num [sumZ2, Env.lastZ, TY, q]
  · exact OpenZ6.pow5.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 256 ≤ j → j ≤ gridJ 4 225 + 1 →
    powerR (nsqR (openW 6)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 256 = 4 from rfl] at h1
  rw [show gridJ 4 225 = 4 from rfl] at h2
  interval_cases j
  · rw [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, powerR_natCast]
    refine (power_nsqR_one (openW_ok 6)).trans ?_
    rw [show openW 6 = (⟨13 / 262144, 1 / 256, 13 / 262144, 1 / 256, 27 / 524288⟩ : Env.Weights) from rfl]
    norm_num [sumR2, Env.lastR, TW, q]
  · exact OpenR6.pow5.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 225 256 (nsqZ (openW 6)) (nsqR (openW 6)) A ≤ (256 + 1 - 225 : ℕ) / 2 ^ 3259 :=
  mean_grid partMean (shape_nsqZ (openW_ok 6)) (shape_nsqR (openW_ok 6)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 6) * part 225 256 (Env.sqZ (openW 6)) (Env.sqR (openW 6)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 6) (capC_le 6) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open6
