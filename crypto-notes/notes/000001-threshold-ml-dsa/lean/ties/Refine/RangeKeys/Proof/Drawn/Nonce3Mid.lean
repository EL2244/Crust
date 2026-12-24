import Refine.RangeKeys.Proof.Drawn.States
/-! # Draws, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

theorem nonce3_run3 : chunk nonce3State2 150 48 [1, 7, 49, 346, 949] 1 131072 18 nonce3 4 nonce3State3 = true := by
  decide +kernel
theorem nonce3_run4 : chunk nonce3State3 362 128 [1, 7, 49, 277] 3 131072 18 nonce3 5 nonce3State4 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
