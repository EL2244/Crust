import Common.Tools.ChallengeRoots
import Ml87.Glaze.Common.Hardness
import Ml87.Glaze.Common.Tools.Mean
import Common.Tools.ChallengeSet
-- A copy of `Common.Tools.ChallengeSpectrum`, cut to what is used here, with no constant changed.
/-! # The chance of an event under a uniform draw, as a count -/

open Finset
open scoped ENNReal ComplexConjugate

namespace Common
open Finset Challenge
open scoped ENNReal ComplexConjugate Classical

theorem mean_unif_ind {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    mean (unif α) (fun a => ind (E a)) = (#{a | E a} : ℝ≥0∞) / Fintype.card α := by
  classical
  simp only [mean, unif, PMF.uniformOfFintype_apply, tsum_fintype, ind]
  rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

end Common
