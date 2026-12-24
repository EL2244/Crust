import Refine.GlazeLasting.Proof.Matrix.Short
import Refine.GlazeLasting.Proof.Matrix.Read
import Refine.GlazeLasting.Proof.Matrix.Bounds
import Refine.GlazeLasting.Proof.Matrix.Table
/-! # The claims on the matrix -/
namespace Refine.GlazeLasting.Matrix
theorem claim : Claim := fun {_} => ⟨short_spec, times_spec, back_spec⟩
theorem reads : Reads := fun {_} => ⟨read_runs⟩
end Refine.GlazeLasting.Matrix
