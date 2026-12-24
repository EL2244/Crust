import MoulinUnaided.Proof.Whole.Flat.OneAll
import MoulinUnaided.Proof.Whole.Flat.QuTop
import MoulinUnaided.Proof.Whole.Flat.QuWit
open MoulinUnaided.Whole.Real.BothHops
namespace MoulinUnaided.Whole.Parts
theorem quantum_flat : Sourced ∧ Met ∧ Roomy ∧ Numbers :=
  ⟨sourced_of Real.claims, met_of Lines.passing, roomy, numbers⟩
end MoulinUnaided.Whole.Parts
