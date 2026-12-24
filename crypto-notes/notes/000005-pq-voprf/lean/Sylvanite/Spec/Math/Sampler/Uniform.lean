import Sylvanite.Spec.Lemmas.Math.Sampler.Uniform
/-! A list of numbers as a vector over `ZMod q`, and the sampler of `n` elements of `ZMod q`. -/
open PMF ENNReal
namespace Sylvanite

namespace Sampler
/-- A list of numbers as a vector over `ZMod q`. -/
def toVec (q n : ℕ) (l : List ℕ) : Fin n → ZMod q := fun i => (l.getD i 0 : ℕ)

/-- `n` elements of `ZMod q`. -/
def vec (q bits n : ℕ) : Sampler (Option (Fin n → ZMod q)) :=
  (many (uniform q bits) n).bind fun o => pure (o.map (toVec q n))

end Sampler
end Sylvanite
