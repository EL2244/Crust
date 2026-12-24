import Rime.Mldsa87.Masked.Proof.Bound.Join
import Rime.Mldsa87.Masked.Proof.HashBytes.Top
import Rime.Mldsa87.Proof.Game.Cut
import Rime.Mldsa87.Proof.Game.TopOf
namespace Rime.Mldsa87.MaskedForm.Model
theorem bound (T : Ties) : Bound := bound_of T Bound.claims.1 Joined.claims.1
theorem tops (T : Ties) : Bound ∧ Counted ∧ Quantum ∧ Printed :=
  ⟨bound T, counted_of tools (bound T), quantum_of meetsLooks (bound T), printed_of (counted_of tools (bound T))⟩
end Rime.Mldsa87.MaskedForm.Model
