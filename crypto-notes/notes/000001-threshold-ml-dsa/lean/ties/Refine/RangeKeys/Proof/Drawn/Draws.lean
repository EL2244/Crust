import Refine.RangeKeys.Proof.Drawn.Key2
import Refine.RangeKeys.Proof.Drawn.Key3
import Refine.RangeKeys.Proof.Drawn.Nonce2
import Refine.RangeKeys.Proof.Drawn.Nonce3
import Refine.RangeKeys.Proof.Drawn.Nonce2Mid
import Refine.RangeKeys.Proof.Drawn.Nonce3Mid
import Refine.RangeKeys.Proof.Drawn.NonceEnd
/-! # The four draws -/
namespace Refine.RangeKeys.Drawn

theorem draws : Draws := ⟨key_of key2_run1 key2_run2, key_of key3_run1 key3_run2,
  nonce_of nonce2_run1 nonce2_run2 nonce2_run3 nonce2_run4 nonce2_run5,
  nonce_of nonce3_run1 nonce3_run2 nonce3_run3 nonce3_run4 nonce3_run5⟩

end Refine.RangeKeys.Drawn
