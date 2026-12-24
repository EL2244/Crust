import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Exact
import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Refactors
import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Sum
/-! # Part (b) for many key generations: the split by the party that never falls and by its run -/
namespace Graupel.Adaptive.Keygen.ManyBack
theorem parts : Parts := Part.parts_of Part.refactors Part.exact
end Graupel.Adaptive.Keygen.ManyBack
