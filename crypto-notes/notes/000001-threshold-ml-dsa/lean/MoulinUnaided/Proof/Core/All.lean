import MoulinUnaided.Proof.Core.Top
import MoulinUnaided.Proof.Core.Keying
import MoulinUnaided.Proof.Core.Batch
import MoulinUnaided.Proof.Core.Loaded
import MoulinUnaided.Proof.Core.Commit
import MoulinUnaided.Proof.Core.Tested
import MoulinUnaided.Proof.Core.Mask
import MoulinUnaided.Proof.Core.Respond
/-! # The core shows no more than the ideal signer -/
namespace MoulinUnaided.Core

theorem steps (x : Call) : Step x := by
  cases x
  exacts [step_oracle _, step_keying, step_seed, step_opened, step_batch _ _ _ _ _, step_loaded _ _ _ _, step_commit _ _ _,
    step_test _ _ _, step_mask _ _ _, step_respond _ _ _ _]
theorem simulated : Simulated := simulated_of steps
end MoulinUnaided.Core
