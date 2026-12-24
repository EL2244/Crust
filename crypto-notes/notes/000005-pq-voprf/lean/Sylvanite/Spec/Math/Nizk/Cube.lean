import Sylvanite.Spec.Lemmas.Math.Nizk.Cube
/-! `cubeSum`: the true sumcheck claim of tail A after the challenges, a sum over the rest of the cube. -/
open Polynomial Finset
namespace Sylvanite.Nizk

namespace TailA
variable {K : Type} [Field K] {k μ : ℕ}
/-- The true claim after the challenges `rs`: the sum over the rest of the cube. -/
noncomputable def cubeSum (μ : ℕ) (a : ℕ → Fin k → K) (w : ℕ → K[X]) (rs : List K) : K :=
  ∑ i ∈ range (2 ^ (μ - rs.length)), dot (foldAll μ rs a i) (foldAll μ rs w i)

end TailA
end Sylvanite.Nizk
