import Refine.RangeKeys.Proof.Drawn.States
/-! # Draws, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

theorem nonce2_run1 : chunk (opening (input (stem sid 2 1 (seedOf 2 1)))) 301 0 [1, 7, 49, 346, 949] 2 131072 18 nonce2 0 nonce2State1 = true := by
  rewrite [input, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem nonce2_run2 : chunk nonce2State1 301 24 [1, 7, 49, 346, 949] 2 131072 18 nonce2 2 nonce2State2 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
