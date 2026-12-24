import Rime.BoundSessions.Proof.Game.Cut
import Rime.BoundSessions.Proof.Game.TopOf
import Rime.Proof.Tools.All
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
namespace Rime.BoundSessions.Model
structure Bounds : Prop where (top : Bound.Bound) (whole : Whole.Bound) (wide : Wide.Bound)
theorem bound (T : Ties) (H : Bounds) : Bound := bound_of T H.top H.whole H.wide
theorem tops (T : Ties) (H : Bounds) : Bound ∧ Counted ∧ Quantum ∧ Printed :=
  ⟨bound T H, counted_of tools (bound T H), quantum_of tools (bound T H), printed_of (counted_of tools (bound T H))⟩
end Rime.BoundSessions.Model
