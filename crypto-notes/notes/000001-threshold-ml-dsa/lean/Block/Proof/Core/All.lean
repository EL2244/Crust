import Block.Proof.Core.Top
import Block.Proof.Core.Keying
import Block.Proof.Core.Coin
import Block.Proof.Core.Batch
import Block.Proof.Core.Loaded
import Block.Proof.Core.Commit
import Block.Proof.Core.Tested
import Block.Proof.Core.Mask
import Block.Proof.Core.Respond
/-! # The core shows no more than the ideal signer -/
namespace Block.Core
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem steps (x : Call) : Step x := by
  cases x
  exacts [step_oracle _, step_keying, step_seed, step_opened, step_coin, step_batch _ _ _ _ _, step_loaded _ _ _ _, step_commit _ _ _,
    step_test _ _ _, step_mask _ _ _, step_respond _ _ _ _]
omit kit in
theorem simulated : Simulated := fun Q A => simulated_of steps Q A
end Block.Core
