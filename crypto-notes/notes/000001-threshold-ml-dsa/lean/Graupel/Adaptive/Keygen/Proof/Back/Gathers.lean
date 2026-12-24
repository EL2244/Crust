import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Sum
/-! # The cells of all uploaders lie inside the run that makes no guess -/
namespace Graupel.Adaptive.Keygen.Back
theorem gathers : Gathers := Gather.gathers_of Gather.carries
end Graupel.Adaptive.Keygen.Back
