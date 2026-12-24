import Graupel.Generator.Blocks.Proof.Join
import Graupel.Generator.Blocks.Proof.Cap
namespace Graupel.Generator.Blocks
theorem from_lwe : Claim := fun D => ⟨within_cap, advantage_eq D, advantage_le D, fun _ h => ⟨toSamples_calls h, toLwe_calls h⟩⟩
end Graupel.Generator.Blocks
