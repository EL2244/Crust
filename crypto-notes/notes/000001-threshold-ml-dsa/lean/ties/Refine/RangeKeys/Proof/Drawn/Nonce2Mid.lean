import Refine.RangeKeys.Proof.Drawn.States
/-! # Draws, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

theorem nonce2_run3 : chunk nonce2State2 150 48 [1, 7, 49, 346, 949] 1 131072 18 nonce2 4 nonce2State3 = true := by
  decide +kernel
theorem nonce2_run4 : chunk nonce2State3 362 128 [1, 7, 49, 277] 3 131072 18 nonce2 5 nonce2State4 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
