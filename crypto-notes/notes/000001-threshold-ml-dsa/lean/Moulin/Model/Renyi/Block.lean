import Moulin.Model.Renyi.Tilt
/-! # A vector kept on a set of coordinates -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vector `y` on `S`, and zero elsewhere. -/
def mask (S : Finset ι) (y : ι → ℝ) : ι → ℝ := fun a => if a ∈ S then y a else 0

def merge (T : Finset ι) (y z : ι → ℝ) : ι → ℝ := fun a => if a ∈ T then z a else y a

noncomputable def mg (T : Finset ι) (G : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ z, G (merge T y z) ∂(γ ι)

noncomputable def wl (u y : ι → ℝ) : ℝ := Real.exp (-(y ⬝ᵥ u) - sq u / 2)

end Moulin.Proof.Renyi
