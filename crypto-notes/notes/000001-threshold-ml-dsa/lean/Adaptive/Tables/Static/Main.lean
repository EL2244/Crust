import Adaptive.Tables.Witness.Static
/-! # Tables for a set that is named ahead: the claims of Statement/Static hold -/
namespace Adaptive.Tables
theorem namedAhead : StaticClaim := ⟨static, staticCounts⟩
theorem namedAheadWitnesses : Witness.StaticClaim := Witness.statics
end Adaptive.Tables
