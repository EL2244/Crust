import Refine.GyreHelpedBatch.Proof.CheckJoin
import Refine.GyreHelpedBatch.Proof.Copies
/-! # The top theorem on the batch check -/
namespace Refine.GyreHelpedBatch

theorem checks : Checks := fun _ => ⟨counts, logs, folds, joins⟩
theorem copies : Copies := copies_hold
end Refine.GyreHelpedBatch
