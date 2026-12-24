import Moulin.IdealSigner.Broken.Proof
/-! # The control on a signer that answers any challenge -/
namespace Moulin.IdealSigner.Broken.Main
theorem same : Same := Broken.same
theorem meets : Meets := Broken.meets
theorem falls : Falls := Broken.falls
end Moulin.IdealSigner.Broken.Main
