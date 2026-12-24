import Moulin.Proof.Nonce.NormDefs

open Finset
open scoped Nat

namespace Moulin.Proof.Renyi.K21.Hl4

set_option maxRecDepth 100000

theorem aOK : AOK := by unfold AOK; decide +kernel

end Moulin.Proof.Renyi.K21.Hl4
