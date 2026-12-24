import Moulin.Proof.Nonce.Spec
import Moulin.Proof.Nonce.TabLowDefs

namespace Moulin.Proof.Nonce.Htab

theorem low_ok : lowChk 2590 6 1292 40 ub = true := by
  decide +kernel

end Moulin.Proof.Nonce.Htab
