import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def merge (T : Finset ι) (y z : ι → ℝ) : ι → ℝ := fun a => if a ∈ T then z a else y a

noncomputable def mg (T : Finset ι) (G : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ z, G (merge T y z) ∂(gaussian ι)

noncomputable def wl (u y : ι → ℝ) : ℝ := Real.exp (-(y ⬝ᵥ u) - normSq u / 2)

end Mldsa.LawG
