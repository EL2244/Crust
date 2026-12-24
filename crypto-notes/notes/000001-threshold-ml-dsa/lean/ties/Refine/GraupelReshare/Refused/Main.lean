import Refine.GraupelReshare.Refused.Proof.Remains
import Graupel.Reshare.Refused.Proof.Foretold
/-! # The crates across resharing when a refused request counts for nothing: the theorems -/
namespace Refine.GraupelReshare.Refused.Main
theorem refuses : Refuses := Refused.refuses
theorem remains : Remains := Left.remains
theorem unforgeable : Unforgeable :=
  unforgeable_of Graupel.Reshare.Refused.foretold Refine.Graupel.Main.parties GraupelReshare.Main.participants
end Refine.GraupelReshare.Refused.Main
