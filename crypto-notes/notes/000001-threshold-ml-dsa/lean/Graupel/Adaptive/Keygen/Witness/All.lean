import Graupel.Adaptive.Keygen.Witness.Claims
import Graupel.Adaptive.Keygen.Proof.Splits
/-! # Key generation under adaptive corruption: all witnesses -/
namespace Graupel.Adaptive.Keygen.Control
theorem witnesses : Witnesses := witnesses_of splits
end Graupel.Adaptive.Keygen.Control
