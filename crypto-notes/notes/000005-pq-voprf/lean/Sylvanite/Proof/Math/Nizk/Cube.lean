import Sylvanite.Spec.Lemmas.Math.Nizk.CubeMore
import Sylvanite.Spec.Nizk.TailA
/-! A simp lemma for tail A: `dot` of the zero vector with any polynomial is zero. -/
open Polynomial Finset
namespace Sylvanite.Nizk

namespace TailA
variable {F K : Type} [Field F] [Field K] [Algebra F K] {m k μ : ℕ}

@[simp] theorem dot_zero_left (p : K[X]) : dot (0 : Fin k → K) p = 0 := by simp [dot]
end TailA
end Sylvanite.Nizk
