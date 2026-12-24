import Sylvanite.Spec.Math.Quantum.PrfDefs
/-! The id at the index found for a key id, and the inputs of the tag hash and of H1 under the keys' ids. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite
namespace Suite.QPrf
open Quantum
variable {S : Suite} {u : ℕ} {QR : Type} (K : Keys S u)
theorem Keys.kid_idx {kid i} (h : K.idx kid = some i) : K.kid i = kid := by
  simpa using List.find?_some h

def inT (g : Grp S u) : Q S QR := .inl (.ht (K.kid g.1) g.2)
def in1 (p : Tri S u) : Q S QR := .inl (.h1 (K.kid p.1) p.2.1 p.2.2)

end Suite.QPrf
end Sylvanite
