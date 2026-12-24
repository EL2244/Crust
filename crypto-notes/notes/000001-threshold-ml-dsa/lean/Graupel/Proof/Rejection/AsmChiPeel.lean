import Graupel.Proof.Rejection.ChaosTay
import Graupel.Proof.Rejection.NumSpec

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.Chi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma n2_wick (hW : WickS ι) (q : MP ι) : Num.n2 (wick q) = nn q := by
  unfold Num.n2 nn; congr 1; rw [← hW.inner]; congr 1; funext x; ring

lemma two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by simp

omit [DecidableEq ι] in
lemma nrm2_eq (g : (ι → ℝ) → ℝ) : nrm (Graupel.Rejection.Abstract.gaussian ι) 2 g = Num.n2 g := by
  unfold nrm Num.n2
  rw [Real.sqrt_eq_rpow]
  congr 2
  funext x
  rw [Real.rpow_two, sq_abs]

end Mldsa.LawG.Chi
