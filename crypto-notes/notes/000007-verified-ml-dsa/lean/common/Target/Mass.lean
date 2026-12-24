import Problems.Filter.Prod
/-! Uniform laws have mass one. -/
namespace MlDsa.Target
theorem mass_one {α : Type} [FinSum.FinT α] [Nonempty α] : (Problems.unifT α).mass = 1 := Skel.Dist.mass_unif Problems.PF.univ_ne
end MlDsa.Target
