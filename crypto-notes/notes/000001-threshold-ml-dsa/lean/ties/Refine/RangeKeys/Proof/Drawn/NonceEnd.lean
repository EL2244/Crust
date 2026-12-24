import Refine.RangeKeys.Proof.Drawn.States
/-! # Draws, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

theorem nonce2_run5 : chunk nonce2State4 361 48 [1, 7, 49, 277] 3 131072 18 nonce2 8 nonce2State5 = true := by
  decide +kernel
theorem nonce3_run5 : chunk nonce3State4 361 48 [1, 7, 49, 277] 3 131072 18 nonce3 8 nonce3State5 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
