import Rime.Mldsa87.ReadsOn.Proof
import Rime.Mldsa87.Proof.Numbers
namespace Rime.Mldsa87.MaskedForm.Model.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Numbers.claims.1.1 Numbers.claims.2.1.1
theorem quantum : Quantum := quantum_of Identity.all.1.2.2.2.2.2.1
theorem marks : Marks := fun _ _ _ _ _ _ _ => and_iff_right rfl
theorem challenge : Challenge := ReadsOn.challenge
theorem pins : Pins := ReadsOn.pins
end Rime.Mldsa87.MaskedForm.Model.ReadsOn.Main
