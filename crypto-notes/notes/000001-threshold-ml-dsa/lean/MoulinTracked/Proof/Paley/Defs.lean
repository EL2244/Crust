import Mathlib

open MeasureTheory ProbabilityTheory MvPolynomial Set
open scoped ENNReal BigOperators RealInnerProductSpace Matrix Classical

noncomputable section

namespace MoulinTracked.Proof.Paley

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def IsOrth (U : Matrix ι ι ℝ) : Prop := Uᵀ * U = 1

end MoulinTracked.Proof.Paley
