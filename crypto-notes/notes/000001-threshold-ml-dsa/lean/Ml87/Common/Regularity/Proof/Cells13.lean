import Ml87.Common.Regularity.Proof.WindowsMean
import Ml87.Common.Regularity.Proof.WindowsRuns
import Ml87.Common.Regularity.Proof.WindowsPart
import Ml87.Common.Regularity.Proof.WindowsDirichlet
-- A copy of `Common.Regularity.Proof.Cells13` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The high part of t + A g for a wide shift g -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset
open scoped BigOperators

/-- The squared modulus for a shift on 8,179 consecutive values. -/
def shiftSq (x : Fq) : ℝ := dir 8179 x ^ 2
/-- The sum over the cells C of Power2Round of the squared character sum, against q times the size of C. -/
def cellSq (x : Fq) : ℝ := (1022 * 8192 * dir 8192 x ^ 2 + 4097 * dir 4097 x ^ 2 + 4096 * dir 4096 x ^ 2) / q
/-- The mean of the divergence over a uniform matrix. -/
def MeanPlant : Prop := (∀ A, 0 ≤ bound shiftSq cellSq A) ∧ 𝔼 A, bound shiftSq cellSq A ≤ 1 / 2 ^ 378

end Common.Regularity.Windows
