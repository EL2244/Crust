import Adaptive.Records.Proof.Static
import Adaptive.Records.Witness.Static
/-! # Lasting links under static corruption: the claims of Statement/Static hold -/
namespace Adaptive.Records
theorem linkFixed : FixedClaim := ⟨lastsFixed, thriftyFixed⟩
theorem linkFixedWitnesses : Witness.Fixed := Witness.fixed
end Adaptive.Records
