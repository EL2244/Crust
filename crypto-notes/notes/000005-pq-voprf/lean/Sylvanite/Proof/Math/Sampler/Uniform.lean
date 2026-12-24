import Sylvanite.Proof.Math.Sampler.Basic
import Sylvanite.Spec.Lemmas.Math.Sampler.UniformMore
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Sampler.Uniform
/-! Running `vec` gives the result of `many uniform` mapped by `toVec`. -/
open PMF ENNReal
namespace Sylvanite

namespace Sampler

theorem run_vec (q bits n s) :
    ((vec q bits n).run s).1 = ((many (uniform q bits) n).run s).1.map (toVec q n) := by
  rw [vec, run_bind]; rfl

end Sampler
end Sylvanite
