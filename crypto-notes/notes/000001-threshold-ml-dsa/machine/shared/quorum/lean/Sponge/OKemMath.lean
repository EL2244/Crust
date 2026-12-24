import Kem.Math
import Sponge.OKemFacts
/-! Both samplers give polynomials. -/
namespace Threshold.Kem.Ora
open Threshold.Lang

variable {O : Oracle}
theorem noise_poly (s : Bytes) (b : Nat) : ∃ h, noise O s b = poly h := ⟨_, by rw [noise]⟩
theorem sample_poly (s : Bytes) : ∃ h, sampleNTT O s = poly h := ⟨_, by rw [sampleNTT]⟩

end Threshold.Kem.Ora
