import NistP.Models.Link.Rules
import NistP.Models.Link.Lemmas
import NistP.Models.Specs.Rep.Jac
import NistP.Models.Specs.Rep.JacN
/-! # Jacobian coordinates are odd in the second coordinate -/
namespace NistP.Link

theorem jac_odd (C : Curve) : (E.jac C).Odd := fun _ _ _ _ h => Lemmas.jac_neg (by rwa [neg_neg])

theorem jacN_odd (C : Curve) : (E.jacN C).Odd := fun _ _ _ _ h => Lemmas.jacN_neg (by rwa [neg_neg])

end NistP.Link
