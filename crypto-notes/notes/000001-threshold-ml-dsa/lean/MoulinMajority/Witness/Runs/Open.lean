import MoulinMajority.Witness.Runs.RestQuad
noncomputable section
namespace MoulinMajority.Witness

theorem quad_algebra3 : QuadAlgebra3 := quad_algebra3'

theorem misfit : Misfit := misfit_of_quad pins planned (quadAlgebra_of (quadAlgebra2_of quad_algebra3))
theorem paired : Paired := paired_of_quad pins planned (quadAlgebra_of (quadAlgebra2_of quad_algebra3))
end MoulinMajority.Witness
