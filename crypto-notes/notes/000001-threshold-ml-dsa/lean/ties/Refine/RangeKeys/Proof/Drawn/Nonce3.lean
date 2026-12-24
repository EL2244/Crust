import Refine.RangeKeys.Proof.Drawn.States
/-! # Draws, run in the kernel -/
namespace Refine.RangeKeys.Drawn
open Spec
set_option maxRecDepth 100000

theorem nonce3_run1 : chunk (opening (input (stem sid 3 1 (seedOf 3 1)))) 301 0 [1, 7, 49, 346, 949] 2 131072 18 nonce3 0 nonce3State1 = true := by
  rewrite [input, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem nonce3_run2 : chunk nonce3State1 301 24 [1, 7, 49, 346, 949] 2 131072 18 nonce3 2 nonce3State2 = true := by
  decide +kernel

end Refine.RangeKeys.Drawn
