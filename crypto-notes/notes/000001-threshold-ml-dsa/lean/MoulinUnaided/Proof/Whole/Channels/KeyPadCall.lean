import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Channels.VaultPlan
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.Pads
open Classical Finset Function
open scoped ENNReal
variable {H : Bytes → Out}

theorem lawM_lazily {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (F : (x : X) → Option (V x)) :
    distM H (lazily x F) = (F x).elim ((unif (V x)).map fun v => (v, update F x (some v))) fun v => .pure (v, F) := by
  unfold lazily; cases F x with
  | some v => rfl
  | none => simp only [Option.elim, lawM_map, lawM_unif]

end MoulinUnaided.Whole.Pairwise.Pads
