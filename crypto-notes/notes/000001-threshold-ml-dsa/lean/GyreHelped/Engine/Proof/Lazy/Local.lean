import GyreHelped.Engine.Proof.Lazy.Keys
import GyreHelped.Engine.Proof.Lazy.Keeps
import GyreHelped.Engine.Proof.Lazy.Joined
import GyreHelped.Engine.Proof.Lazy.Started
/-! # The simulator reads two cells for a move -/
noncomputable section
namespace GyreHelped.Engine.Lazy
theorem isLocal : Local := fun _ _ sl _ expandA g n pk _ _ mv _ hp hs ht hb hk =>
  answer_eq hp (batchFacts expandA sl hp) ht g n pk mv hb fun r e => keyFacts hp hs (hk r e)
theorem same : Same := same_of isLocal keeps
end GyreHelped.Engine.Lazy
