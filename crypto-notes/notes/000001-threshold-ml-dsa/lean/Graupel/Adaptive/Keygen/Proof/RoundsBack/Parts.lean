import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Agrees
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Join
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Lies
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Went
/-! # Part (b) on real messages: the split by the party that never falls -/
namespace Graupel.Adaptive.Keygen.RoundsBack
theorem parts : Parts := Part.parts_of Part.wary_le Part.went_le Part.agrees Part.lies
end Graupel.Adaptive.Keygen.RoundsBack
