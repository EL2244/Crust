import Graupel.Generator.Proof.Hybrid
namespace Graupel.Generator
theorem from_lwe : Claim := fun _ _ _ _ _ _ _ _ D => ⟨advantage D, fun h m => calls h D m⟩
end Graupel.Generator
