import Nunatak.Band.Proof.Mean.OpenZ5
import Nunatak.Band.Proof.Mean.OpenR5
import Nunatak.Band.Proof.Mean.Many
import Common.Regularity.Proof.WindowsPart
/-! # The term of slot counts 193 to 224 in the opened views

The power sums at the points `j/4` of the grid, for `j` from 4 to 6, come from the step functions (and from
Parseval's identity at 1). One check for each slot count then bounds the mean of the part by `2^-3162` times the number
of slot counts, and the root of the constant times the part by `2^-214`. -/
noncomputable section
namespace Nunatak.Band.Mean.Open5
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-- Bounds on the power sums of the nonce's envelope at `j/4`, over `10^12`. -/
def TY (j : ℕ) : ℕ := if j = 4 then 338096646362111 else if j = 5 then 227706387337358 else if j = 6 then 198858318616290 else 0
/-- Bounds on the power sums of the commitment's envelope at `j/4`, over `10^12`. -/
def TW (j : ℕ) : ℕ := if j = 4 then 1185711925187572 else if j = 5 then 897732180424196 else if j = 6 then 794714076867510 else 0

theorem bY : ∀ j, gridJ 4 224 ≤ j → j ≤ gridJ 4 193 + 1 →
    powerR (nsqZ (openW 5)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TY j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 224 = 4 from rfl] at h1
  rw [show gridJ 4 193 = 5 from rfl] at h2
  interval_cases j
  · rw [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, powerR_natCast]
    refine (power_nsqZ_one (openW_ok 5)).trans ?_
    rw [show openW 5 = (⟨5 / 65536, 1 / 256, 5 / 65536, 1 / 256, 21 / 262144⟩ : Env.Weights) from rfl]
    norm_num [sumZ2, Env.lastZ, TY, q]
  · exact OpenZ5.pow5.trans (le_of_eq (by norm_num [TY]))
  · exact OpenZ5.pow6.trans (le_of_eq (by norm_num [TY]))

theorem bW : ∀ j, gridJ 4 224 ≤ j → j ≤ gridJ 4 193 + 1 →
    powerR (nsqR (openW 5)) ((j : ℝ) / ((4 : ℕ) : ℝ)) ≤ (TW j : ℝ) / ((1000000000000 : ℕ) : ℝ) := by
  intro j h1 h2
  rw [show gridJ 4 224 = 4 from rfl] at h1
  rw [show gridJ 4 193 = 5 from rfl] at h2
  interval_cases j
  · rw [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, powerR_natCast]
    refine (power_nsqR_one (openW_ok 5)).trans ?_
    rw [show openW 5 = (⟨5 / 65536, 1 / 256, 5 / 65536, 1 / 256, 21 / 262144⟩ : Env.Weights) from rfl]
    norm_num [sumR2, Env.lastR, TW, q]
  · exact OpenR5.pow5.trans (le_of_eq (by norm_num [TW]))
  · exact OpenR5.pow6.trans (le_of_eq (by norm_num [TW]))

theorem part_le : 𝔼 A, part 193 224 (nsqZ (openW 5)) (nsqR (openW 5)) A ≤ (224 + 1 - 193 : ℕ) / 2 ^ 3162 :=
  mean_grid partMean (shape_nsqZ (openW_ok 5)) (shape_nsqR (openW_ok 5)) TY TW (d := 4) (D := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) bY bW (by decide +kernel)

theorem term : 𝔼 A, √(Env.capC (openW 5) * part 193 224 (Env.sqZ (openW 5)) (Env.sqR (openW 5)) A) ≤
    1 / 2 ^ 214 :=
  openRoot (openW_ok 5) (capC_le 5) part_le (by decide +kernel)

end Nunatak.Band.Mean.Open5
