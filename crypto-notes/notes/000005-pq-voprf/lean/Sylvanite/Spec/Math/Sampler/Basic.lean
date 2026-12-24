import Sylvanite.Spec.Lemmas.Math.Sampler.Basic
/-! Finite strings continued with zeros, for running samplers on uniform words. -/
open PMF ENNReal
namespace Sylvanite

namespace Sampler
/-! ## Running on uniform words -/

/-- A finite string continued with zeros. -/
def extend {M : ℕ} {X : Type} [Zero X] (w : Fin M → X) (n : ℕ) : X :=
  if h : n < M then w ⟨n, h⟩ else 0

end Sampler
end Sylvanite
