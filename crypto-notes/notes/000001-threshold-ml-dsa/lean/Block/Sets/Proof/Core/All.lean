import Block.Proof.Core.All
import Block.Sets.Statement
import Block.Sets.Proof.Core.Top
import Block.Sets.Proof.Core.Keying
import Block.Sets.Proof.Core.Coin
import Block.Sets.Proof.Core.Batch
import Block.Sets.Proof.Core.Loaded
import Block.Sets.Proof.Core.Commit
import Block.Sets.Proof.Core.Tested
import Block.Sets.Proof.Core.Mask
import Block.Sets.Proof.Core.Respond
/-! # The core shows no more than the ideal signer -/
namespace Block.Sets.Core
open Block.Core
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

theorem steps (x : Call) : Step x := by
  cases x
  exacts [step_oracle _, step_keying, step_seed, step_opened, step_coin, step_batch _ _ _ _ _, step_loaded _ _ _ _, step_commit _ _ _,
    step_test _ _ _, step_mask _ _ _, step_respond _ _ _ _]
omit U in
theorem simulated : Sets.Simulated := fun Q A h => simulated_of steps Q A h
end Block.Sets.Core
