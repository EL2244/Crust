import Model.PF.Prod
/-! Uniform laws have mass one. -/
namespace Threshold.Target
theorem mass_one {α : Type} [MM.FinT α] [Nonempty α] : (E2E.unifT α).mass = 1 := Skel.Dist.mass_unif E2E.PF.univ_ne
end Threshold.Target
