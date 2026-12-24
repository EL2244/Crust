import Rime.Mldsa87.Standard.Proof
/-! # Rime at ML-DSA-87: the verifier and Combine beside FIPS 204 -/
namespace Rime.Mldsa87.Standard
open Fips204.Mldsa87 in
theorem claim : Claim :=
  ⟨⟨agrees, covers⟩, ⟨matrix, full, back, verifies, sound⟩, ⟨combines, complete, accepted⟩, met, light, apart⟩
end Rime.Mldsa87.Standard
