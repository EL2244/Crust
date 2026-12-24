import Refine.RimeOpen.Proof.Top
import Refine.RimeOpen.Witness.Framed
/-! # The tops on the game with the public calls of the signer -/
namespace Rime.Tie.OpenTie
/-- Heads add no term to the game, and three calls of a hash at most to a message. -/
theorem unframed : Code.Unframed := Code.Frames.unframed_of refines_calls identifies
theorem boundedFramed : Code.BoundedFramed :=
  Code.Frames.boundedFramed_of unframed (Code.bounded_of (Code.carries_of refines_calls identifies) Outer.claims)
theorem numbersFramed : Code.NumbersFramed :=
  Code.Frames.numbersFramed_of unframed (Code.numbers_of (Code.carries_of refines_calls identifies) Outer.numbers)
/-- At toy functions a control wins this game, and honest parties run in it from key generation to a point with a valid signature. -/
theorem controlFramed : Code.Frames.Wins ∧ ∀ ℓ ∈ lines, Code.Frames.Reaches ℓ :=
  ⟨Code.Frames.wins refines_calls identifies, Code.Frames.reaches refines_calls identifies⟩
end Rime.Tie.OpenTie
