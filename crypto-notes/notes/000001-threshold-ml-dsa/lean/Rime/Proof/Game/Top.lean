import Rime.Proof.Bound.Base
import Rime.Proof.ExpandA.Top
import Rime.Proof.Game.Cut
import Rime.Proof.Game.TopOf
import Rime.Proof.HashBytes.Top
namespace Rime.Model
theorem bound (T : Ties) : Bound := bound_of T Bound.claims.1 Whole.claims.1 Wide.claims.2.1
theorem tops (T : Ties) : Bound ∧ Counted ∧ Quantum ∧ Printed :=
  ⟨bound T, counted_of tools (bound T), quantum_of tools (bound T), printed_of (counted_of tools (bound T))⟩
end Rime.Model
